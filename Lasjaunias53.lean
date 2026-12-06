import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The midpoint factor in Lasjaunias's Conjecture 5.3

Lean 4 / mathlib v4.19.0. Variables in the coefficient field are named T
in the paper. The outer polynomial variable is X. The published
continued-fraction identities and irrationality-measure formula are
used in the accompanying written proof.
-/

open Polynomial
namespace Lasjaunias53

section Matrices
variable {R : Type*} [CommRing R]

/-- Appending a continuant letter negates the determinant. -/
theorem append_det (a b c d x : R) :
    (a*x+b)*c - a*(c*x+d) = -(a*d-b*c) := by ring

/-- The two eigencoordinates multiply under composition. -/
theorem compose_eigen (a b c d s : R) (hs : s^2 = 1) :
    (a*c+b*d) + s*(a*d+b*c) = (a+s*b)*(c+s*d) := by
  linear_combination -(b*d)*hs

/-- Evaluate the half-word determinant and the signed remainder at T=1. -/
theorem orient_at_one {F : Type*} [Field F] (a b c d s : F)
    (hN : a^2-b^2 = 0)
    (hdet : a*d-b*c = s) (hr : a*c-b*d = 1) : b = -s*a := by
  have h : b + s*a = 0 := by
    linear_combination -b*hr - a*hdet + d*hN
  linear_combination h

/-- Cross-multiplied value of the defining tail for epsilon_A. -/
theorem epsilon_at_one {F : Type*} [Field F] (a b c d s w : F)
    (hs : s^2=1) (hb : b = -s*a) (hd : a*d-b*c=s)
    (hw : c^2-d^2=2*w) : a*w-c=s*(b*w-d) := by
  subst b
  have h1 : a*(c+s*d)=1 := by
    linear_combination s*hd + (1-a*c)*hs
  have h2 : c-s*d=2*a*w := calc
    c-s*d = (c-s*d)*(a*(c+s*d)) := by rw [h1,mul_one]
    _ = a*(c^2-d^2) := by linear_combination -(a*d^2)*hs
    _ = 2*a*w := by rw [hw]; ring
  linear_combination -h2 + a*w*hs

/-- The residue map selects a unique power root with residue one.
    This applies to the valuation ring at infinity, with u = Y^m and v = r. -/
theorem residue_selects_root {O E : Type*} [CommRing O] [IsDomain O] [Field E]
    (res : O →+* E) (u v : O) (k : ℕ) (hk : (k:E) ≠ 0)
    (hu : res u = 1) (hv : res v = 1) (hpow : u^k=v^k) : u=v := by
  have geom (n : ℕ) : ∃ d : O, u^n-v^n=(u-v)*d ∧ res d=(n:E) := by
    induction n with
    | zero => exact ⟨0, by ring, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd, hres⟩ := ih
      refine ⟨u*d+v^n, ?_, ?_⟩
      · rw [pow_succ, pow_succ]; linear_combination u*hd
      · simp [hu,hv,hres]
  obtain ⟨d,hd,hres⟩ := geom k
  have hdn : d ≠ 0 := fun h => hk (by simpa [h] using hres.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hd.symm.trans (sub_eq_zero.mpr hpow))).resolve_right hdn)

/-- Pure algebra of the signed Frobenius relation. -/
theorem diagonalize (a b x y s : R) (hs : s^2 = 1) :
    (a-s*b)*(y+s)*(x-s) - (a+s*b)*(y-s)*(x+s) =
      2*s*((a*x+b)-(b*x+a)*y) := by
  linear_combination 2*s*b*hs

/-- The displayed factor divides the complete cross-multiplied equation. -/
theorem power_difference_factor (u v l r : R) (m k : ℕ) :
    r*u^m-l*v^m ∣ (u*v)*((r*u^m)^k-(l*v^m)^k) :=
  dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _

/-- Exact identity for the polynomial H after inserting its two eigenvalues. -/
theorem midpoint_factorization (p : ℕ) [Fact p.Prime] [CharP R p]
    (k m : ℕ) (hp : m*k+1=p) (a b x t c s : R)
    (hs : s^2=1) (hsp : s^p=s)
    (hplus : a+s*b=c*(t-1)^k) (hminus : a-s*b=c*(t+1)^k) :
    2*s*((a*x+b)-(b*x+a)*x^p) =
      c*((x+s)*(x-s))*(((t+1)*(x+s)^m)^k-((t-1)*(x-s)^m)^k) := by
  have hmul (v : R) : (v^m)^k*v = v^p := by
    rw [← pow_mul, ← pow_succ, hp]
  calc
    _ = (a-s*b)*(x^p+s)*(x-s) - (a+s*b)*(x^p-s)*(x+s) :=
      (diagonalize a b x (x^p) s hs).symm
    _ = (c*(t+1)^k)*(x+s)^p*(x-s) - (c*(t-1)^k)*(x-s)^p*(x+s) := by
      rw [add_pow_char x s p, sub_pow_char (p := p) x s, hsp, hplus, hminus]
    _ = _ := by
      rw [← hmul (x+s), ← hmul (x-s), mul_pow, mul_pow]; ring

/-- Divisibility by the normalized factor, without any trial values of p. -/
theorem midpoint_dvd (p : ℕ) [Fact p.Prime] [CharP R p]
    (k m : ℕ) (hp : m*k+1=p) (a b x t c s h : R)
    (hs : s^2=1) (hsp : s^p=s) (half : h*2=1)
    (hplus : a+s*b=c*(t-1)^k) (hminus : a-s*b=c*(t+1)^k) :
    h*((t+1)*(x+s)^m-(t-1)*(x-s)^m) ∣ s*((a*x+b)-(b*x+a)*x^p) := by
  obtain ⟨q,hq⟩ := sub_dvd_pow_sub_pow ((t+1)*(x+s)^m) ((t-1)*(x-s)^m) k
  refine ⟨c*(x+s)*(x-s)*q, ?_⟩
  have hid := midpoint_factorization p k m hp a b x t c s hs hsp hplus hminus
  rw [hq] at hid
  calc
    _ = h*(2*s*((a*x+b)-(b*x+a)*x^p)) := by rw [← mul_assoc, ← mul_assoc, half, one_mul]
    _ = _ := by rw [hid]; ring
end Matrices

section Polynomial
variable {R : Type*} [CommRing R]

/-- Weighted combination of two translated monic powers. -/
noncomputable def pencil (w u v : R) (m : ℕ) : R[X] :=
  C w * (X+C u)^m + C (1-w) * (X+C v)^m

theorem pencil_coeff (w u v : R) (m i : ℕ) :
    (pencil w u v m).coeff i =
      (w*u^(m-i)+(1-w)*v^(m-i))*(m.choose i : R) := by
  simp only [pencil, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
  ring

theorem pencil_monic_degree [IsDomain R] (w u v : R) (m : ℕ) :
    (pencil w u v m).Monic ∧ (pencil w u v m).degree = m := by
  have hc : (pencil w u v m).coeff m = 1 := by simp [pencil_coeff]
  have hd : (pencil w u v m).degree ≤ m := by
    apply (degree_le_iff_coeff_zero _ _).2
    intro n hn
    have hmn : m < n := WithBot.coe_lt_coe.mp hn
    simp [pencil_coeff, Nat.choose_eq_zero_of_lt hmn]
  exact ⟨monic_of_degree_le_of_coeff_eq_one m hd hc,
    degree_eq_of_le_of_coeff_ne_zero hd (hc.trans_ne one_ne_zero)⟩

end Polynomial

section Irreducibility
variable {F : Type*} [Field F]

/-- If the other eigenvalue is nonzero at a, f contains the entire
    multiplicity at a. The degree bound leaves just its leading coefficient. -/
theorem single_place_factor (f g q : F[X]) (a : F) (k : ℕ)
    (hfg : f*g = (X-C a)^k*q) (hf : f ≠ 0)
    (hd : f.natDegree ≤ k) (hg : g.eval a ≠ 0) :
    f = C f.leadingCoeff * (X-C a)^k := by
  have hco : IsCoprime (X-C a) g :=
    ((irreducible_X_sub_C a).isCoprime_or_dvd g).resolve_right
      (fun h => hg (dvd_iff_isRoot.mp h))
  obtain ⟨v,hv⟩ := (hco.pow_left (m:=k)).dvd_of_dvd_mul_right
    (show (X-C a)^k ∣ f*g from ⟨q,hfg⟩)
  have hn : (X-C a : F[X]) ≠ 0 := X_sub_C_ne_zero a
  have hvn : v ≠ 0 := fun h => hf (by simp [hv,h])
  have hdv : v.natDegree = 0 := by
    rw [hv,natDegree_mul (pow_ne_zero _ hn) hvn,natDegree_pow,natDegree_X_sub_C] at hd
    omega
  have hvc := eq_C_of_natDegree_eq_zero hdv
  have hl : f.leadingCoeff = v.leadingCoeff := by
    rw [hv,leadingCoeff_mul, ((monic_X_sub_C a).pow k).leadingCoeff,one_mul]
  calc
    f = (X-C a)^k*v := hv
    _ = C f.leadingCoeff * (X-C a)^k := by
      rw [hl,mul_comm]; congr 1
      simpa [leadingCoeff,hdv] using hvc

/-- Extraction of both eigenvalues from the norm and the orientation
    at T=1. The first-half continuants give f=A+sB and g=A-sB. -/
theorem split_norm_pair (f g : F[X]) (k : ℕ)
    (hnorm : f*g=(X-1)^k*(X+1)^k)
    (hf : f ≠ 0) (hdeg : f.natDegree ≤ k) (hg : g.eval 1 ≠ 0) :
    f = C f.leadingCoeff * (X-1)^k ∧
    g = C g.leadingCoeff * (X+1)^k := by
  have hfirst : f = C f.leadingCoeff * (X-1)^k := by
    simpa using single_place_factor f g ((X+1)^k) 1 k (by simpa using hnorm) hf hdeg hg
  have hpol : C f.leadingCoeff*g=(X+1)^k := by
    apply mul_left_cancel₀ (pow_ne_zero k (show (X-1:F[X]) ≠ 0 by
      simpa using (X_sub_C_ne_zero (1:F))))
    calc
      (X-1)^k*(C f.leadingCoeff*g) = (C f.leadingCoeff*(X-1)^k)*g := by ring
      _ = (X-1)^k*(X+1)^k := by rw [← hfirst, hnorm]
  have hmon : ((X+1 : F[X])^k).Monic := by simpa using (monic_X_add_C (1:F)).pow k
  have hunit : f.leadingCoeff*g.leadingCoeff=1 := by
    simpa only [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff] using
      congrArg leadingCoeff hpol
  refine ⟨hfirst, ?_⟩
  calc
    g = C (f.leadingCoeff*g.leadingCoeff)*g := by rw [hunit,map_one,one_mul]
    _ = C g.leadingCoeff*(C f.leadingCoeff*g) := by rw [C_mul]; ring
    _ = C g.leadingCoeff*(X+1)^k := by rw [hpol]

/-- Obtain both signed eigenvalues directly from the three published
    continuant identities (the last two evaluated at T=1). -/
theorem midpoint_eigenvalues (k : ℕ) (hk : 0 < k)
    (a b : F[X]) (c d s : F) (h2 : (2:F) ≠ 0) (hs : s^2=1)
    (ha : a.natDegree=k) (hb : b.degree < a.degree)
    (hn : a^2-b^2=(X^2-1)^k)
    (hd : a.eval 1*d-b.eval 1*c=s) (hr : a.eval 1*c-b.eval 1*d=1) :
    a+C s*b=C a.leadingCoeff*(X-1)^k ∧ a-C s*b=C a.leadingCoeff*(X+1)^k := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hn1 : (a.eval 1)^2-(b.eval 1)^2=0 := by
    simpa [eval_sub,eval_pow,zero_pow hk.ne'] using congrArg (eval (1:F)) hn
  have hor := orient_at_one (a.eval 1) (b.eval 1) c d s hn1 hd hr
  have ha1 : a.eval 1 ≠ 0 := by
    intro h; rw [h, mul_zero] at hor
    exact hs0 (by simpa [h,hor] using hd.symm)
  have hg : (a-C s*b).eval 1 ≠ 0 := by
    have hx : (a-C s*b).eval 1=2*a.eval 1 := by
      simp only [eval_sub,eval_mul,eval_C,hor]
      linear_combination (a.eval 1)*hs
    rw [hx]; exact mul_ne_zero h2 ha1
  have hlt : (C s*b).degree < a.degree := by
    rwa [degree_C_mul_of_isUnit hs0.isUnit]
  have hnd : (a+C s*b).natDegree=k := (natDegree_add_eq_left_of_degree_lt hlt).trans ha
  have hfn : a+C s*b ≠ 0 := by
    intro h; simp [h] at hnd; omega
  have hcs : (C s : F[X])^2=1 := by simpa only [map_pow,map_one] using congrArg C hs
  have hp : (a+C s*b)*(a-C s*b)=(X-1)^k*(X+1)^k := by
    calc
      _ = a^2-b^2 := by linear_combination -(b^2)*hcs
      _ = (X^2-1)^k := hn
      _ = _ := by rw [← mul_pow]; congr 1; ring
  simpa only [leadingCoeff_add_of_degree_lt' hlt,leadingCoeff_sub_of_degree_lt hlt] using
    split_norm_pair (a+C s*b) (a-C s*b) k hp hfn hnd.le hg

/-- Shift X by s. The uniformizer is T+1 and the factor multiplying it
    is a nonzero field constant. This is Eisenstein for every positive m. -/
theorem shifted_irreducible (u b : F) (hu : u ≠ 0) (hb : b ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    Irreducible (pencil ((X+1)*C u : F[X]) (C b) 0 m) := by
  let π : F[X] := X+1
  let I : Ideal F[X] := Ideal.span {π}
  let w : F[X] := π*C u
  let f := pencil w (C b) 0 m
  have hπ : Prime π := by simpa [π] using (prime_X_sub_C (-1:F))
  obtain ⟨hmon, hdeg⟩ := pencil_monic_degree w (C b) 0 m
  change Irreducible f
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hπ.ne_zero).2 hπ)
  · change f.leadingCoeff ∉ I
    rw [show f.leadingCoeff=1 from hmon]
    exact fun h => hπ.not_unit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h))
  · intro i hi
    rw [hdeg] at hi
    have him : i < m := WithBot.coe_lt_coe.mp hi
    rw [pencil_coeff, zero_pow (Nat.sub_ne_zero_of_lt him), mul_zero, add_zero]
    exact Ideal.mem_span_singleton.mpr
      ⟨C u * (C b)^(m-i) * (m.choose i : F[X]), by dsimp [w]; ring⟩
  · rw [hdeg]; exact WithBot.coe_lt_coe.mpr hm
  · rw [pencil_coeff, Nat.sub_zero, zero_pow hm.ne', mul_zero, add_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
    intro h
    obtain ⟨z,hz⟩ := h
    change (π*C u)*(C b)^m = π^2*z at hz
    have hz' : C (u*b^m) = π*z := by
      apply mul_left_cancel₀ hπ.ne_zero
      simpa only [C_mul, C_pow, pow_two, mul_assoc] using hz
    exact hπ.not_unit (isUnit_of_dvd_unit ⟨_,hz'⟩
      (isUnit_C.mpr (mul_ne_zero hu (pow_ne_zero m hb)).isUnit))
  · exact hmon.isPrimitive

/-- The unshifted polynomial of the conjecture, over F[T][X]. -/
noncomputable def factorPolynomial (s : F) (m : ℕ) : F[X][X] :=
  pencil ((X+1)*C (2:F)⁻¹ : F[X]) (C s) (-C s) m

/-- The degree-m polynomial divides the actual hyperquadratic polynomial
    with coefficients in F[T] once the two signed continuants are inserted. -/
theorem factor_dvd_H (p : ℕ) [Fact p.Prime] [CharP F p]
    (k m : ℕ) (hp : m*k+1=p) (s c : F) (a b : F[X])
    (h2 : (2:F) ≠ 0) (hs : s^2=1) (hsp : s^p=s)
    (hplus : a+C s*b=C c*(X-1)^k) (hminus : a-C s*b=C c*(X+1)^k) :
    factorPolynomial s m ∣
      C (C s) * ((C a*X+C b)-(C b*X+C a)*X^p) := by
  let ι : F →+* F[X][X] := C.comp C
  let t : F[X][X] := C (X : F[X])
  have hh : ι (2:F)⁻¹ * 2 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg ι (inv_mul_cancel₀ h2)
  have he : factorPolynomial s m =
      ι (2:F)⁻¹*((t+1)*(X+ι s)^m-(t-1)*(X-ι s)^m) := by
    change pencil ((X+1)*C (2:F)⁻¹ : F[X]) (C s) (-C s) m = _
    simp only [pencil,map_mul,map_add,map_one,map_sub,map_neg]
    change (t+1)*ι (2:F)⁻¹*(X+ι s)^m +
      (1-(t+1)*ι (2:F)⁻¹)*(X + -(ι s))^m = _
    rw [← sub_eq_add_neg]
    linear_combination -((X-ι s)^m)*hh
  rw [he]
  apply midpoint_dvd p k m hp (C a) (C b) X t (ι c) (ι s) (ι (2:F)⁻¹)
  · simpa only [map_pow,map_one] using congrArg ι hs
  · simpa only [map_pow] using congrArg ι hsp
  · exact hh
  · simpa [t,ι] using congrArg (C : F[X] →+* F[X][X]) hplus
  · simpa [t,ι] using congrArg (C : F[X] →+* F[X][X]) hminus

theorem factor_irreducible (s : F) (h2 : (2:F) ≠ 0) (hs : s ≠ 0)
    (m : ℕ) (hm : 0 < m) : Irreducible (factorPolynomial s m) := by
  let e := algEquivAevalXAddC (C s)
  apply (MulEquiv.irreducible_iff e).mp
  change Irreducible ((factorPolynomial s m).comp (X+C (C s)))
  have hshift : (factorPolynomial s m).comp (X+C (C s)) =
      pencil ((X+1)*C (2:F)⁻¹ : F[X]) (C (2*s)) 0 m := by
    simp only [factorPolynomial,pencil,add_comp,mul_comp,pow_comp,C_comp,X_comp,
      C_neg,neg_comp,map_zero,add_zero]
    have hpos : (X+C (C s : F[X]))+C (C s) = X+C (C (2*s)) := by
      rw [two_mul, C_add, C_add]; ring
    rw [hpos]; ring
  rw [hshift]
  exact shifted_irreducible _ _ (inv_ne_zero h2) (mul_ne_zero h2 hs) _ hm

/-- Irreducibility over the rational function field, with no hypotheses
    on any continuant or conjectured factorization. -/
theorem factor_irreducible_ratFunc (s : F) (h2 : (2:F) ≠ 0) (hs : s ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    Irreducible ((factorPolynomial s m).map (algebraMap F[X] (RatFunc F))) := by
  have hmon : (factorPolynomial s m).Monic := (pencil_monic_degree _ _ _ _).1
  letI : NormalizedGCDMonoid F[X] := Classical.choice inferInstance
  exact (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)).mp
    (factor_irreducible s h2 hs m hm)

/-- Combine the signed-remainder and determinant data into the three
    polynomial conclusions of Conjecture 5.3. Here c,d are the values of
    the lower row of the half-word at T=1, and s is (-1)^k. -/
theorem midpoint_algebraic_conclusion (p : ℕ) [Fact p.Prime] [CharP F p]
    (k m : ℕ) (hp : m*k+1=p) (hk : 0<k) (hm : 0<m)
    (a b : F[X]) (c d s : F) (h2 : (2:F) ≠ 0) (hs : s^2=1) (hsp : s^p=s)
    (ha : a.natDegree=k) (hb : b.degree<a.degree) (hn : a^2-b^2=(X^2-1)^k)
    (hd : a.eval 1*d-b.eval 1*c=s) (hr : a.eval 1*c-b.eval 1*d=1) :
    (factorPolynomial s m).degree=m ∧
    Irreducible ((factorPolynomial s m).map (algebraMap F[X] (RatFunc F))) ∧
    factorPolynomial s m ∣ C (C s)*((C a*X+C b)-(C b*X+C a)*X^p) := by
  obtain ⟨hplus,hminus⟩ := midpoint_eigenvalues k hk a b c d s h2 hs ha hb hn hd hr
  have hsn : s ≠ 0 := fun h => by simp [h] at hs
  exact ⟨(pencil_monic_degree _ _ _ _).2, factor_irreducible_ratFunc s h2 hsn m hm,
    factor_dvd_H p k m hp s a.leadingCoeff a b h2 hs hsp hplus hminus⟩
end Irreducibility

end Lasjaunias53
