# lasjaunias-conjecture-5-3
A proof of Lasjaunias’s 2018 Conjecture 5.3 on hyperquadratic continued fractions, establishing the minimal polynomial, irreducibility, and irrationality exponent, with Lean 4 formalization of the algebraic core

# Proof of Lasjaunias’s Conjecture 5.3 (2018)

This repository presents a proof of Alain Lasjaunias’s
Conjecture 5.3 concerning hyperquadratic continued
fractions over finite fields.

## Main Theorem

Let $k \geq 1$, $m \geq 2$, and suppose that
$p = km + 1$ is prime. Set $s=(-1)^k$.

The polynomial

$$
P(X)=\frac{(T+1)(X+s)^m-(T-1)(X-s)^m}{2}
$$

satisfies the following conclusions:

- It is irreducible over $\mathbb{F}_p(T)$.
- It divides the defining hyperquadratic polynomial.
- It is the minimal polynomial of the distinguished
  continued-fraction root $\alpha$.
- The irrationality exponent satisfies $\nu(\alpha)=m$.

The proof applies to every admissible parameter triple.

## Proof Method

The argument combines:

- Midpoint continuant symmetry.
- Eigenvalue decomposition of continuant matrices.
- Frobenius diagonalization.
- Kummer root selection at infinity.
- Eisenstein's criterion and Gauss's lemma.

## Repository Contents

- [Lasjaunias53.pdf](Lasjaunias53.pdf):
  Complete mathematical proof.
- [Lasjaunias53.lean](Lasjaunias53.lean):
  Lean 4 formalization of the algebraic core.

## Formal Verification

The Lean source targets Lean 4 and mathlib v4.19.0.

The formalization covers the midpoint eigenvalue identities,
polynomial divisibility, degree, irreducibility, and
residue-based root selection.

The continued-fraction identities and irrationality-exponent
formula are established using the published results cited
in the accompanying proof.

## Reference

A. Lasjaunias, "On particular families of hyperquadratic
continued fractions in power series fields of odd
characteristic," Journal of Integer Sequences,
21 (2018), Article 18.8.3, Conjecture 5.3.

## License

Apache License 2.0.
