-- Prove2me | Definitions.hex_71.hex_45.Def_PIT_Permanent
-- name    : PIT_Permanent
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T10:22:00.836492+00:00
-- url     : https://prove2.me/theorems/71458958-23ea-5782-a1dc-66c9611a1c8c
-- title:
--   The permanent and determinant polynomial families
-- statement:
--   The two canonical polynomial families of algebraic complexity theory (Valiant 1979), in the $n^2$ variables $x_{(i,j)}$ indexed by `Fin n × Fin n`, over an arbitrary commutative ring `K`:
--
--   1. `PIT.perm K n` is the permanent $\mathrm{perm}_n = \sum_{\sigma \in \Sigma_n} \prod_{i=0}^{n-1} x_{(i, \sigma(i))}$ — the sum over all permutations $\sigma$ of $\{0, \dots, n-1\}$ of the product of the variables picked along the graph of $\sigma$.
--   2. `PIT.det K n` is the determinant $\mathrm{det}_n = \sum_{\sigma \in \Sigma_n} \mathrm{sgn}(\sigma) \prod_{i=0}^{n-1} x_{(i, \sigma(i))}$ — the same sum with each term multiplied by the sign of $\sigma$.
--
--   The permanent is the VNP-complete explicit family (the algebraic surrogate of Boolean NP-hardness); the determinant is the VP-complete family. Both are `noncomputable def`s into `MvPolynomial (Fin n × Fin n) K`; no property is proved.
-- source:
--   Leslie G. Valiant, "The complexity of computing the permanent", Theoretical Computer Science 8 (1979), 189-201, https://doi.org/10.1016/0304-3975(79)90044-6 — the permanent and determinant as the canonical VNP- and VP-complete families.

import Mathlib

/-!
# PIT — the permanent and determinant polynomial families

The two canonical families of algebraic complexity (Valiant 1979): the permanent
$\mathrm{perm}_n$ — the VNP-complete explicit family, the algebraic surrogate for
the Boolean $\mathrm{NP}$-hard problems — and the determinant $\mathrm{det}_n$,
the VP-complete reference family, both viewed as polynomials in the $n^2$ entries
of an $n \times n$ matrix over an arbitrary commutative ring $K$.
-/

namespace PIT

/-- The permanent polynomial $\mathrm{perm}_n = \sum_{\sigma} \prod_i x_{i,\sigma(i)}$
in the $n^2$ variables $x_{(i,j)}$ indexed by `Fin n × Fin n`. -/
noncomputable def perm (K : Type) [CommRing K] (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, MvPolynomial.X ((i, σ i) : Fin n × Fin n)

/-- The determinant polynomial
$\mathrm{det}_n = \sum_{\sigma} \mathrm{sgn}(\sigma) \prod_i x_{i,\sigma(i)}$
in the same $n^2$ variables. -/
noncomputable def det (K : Type) [CommRing K] (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) •
    ∏ i : Fin n, MvPolynomial.X ((i, σ i) : Fin n × Fin n)

end PIT


