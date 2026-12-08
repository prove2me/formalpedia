-- Prove2me | Definitions.hex_15.hex_b1.Def_PerfCompQPS_KMatrix
-- name    : PerfCompQPS_KMatrix
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:15.034145+00:00
-- url     : https://prove2.me/theorems/15b11f30-ce7e-598e-889f-750fb33a9847
-- title:
--   The matrix K = α(I − M)^d (I − β(I + M)^d |z⟩⟨z|) and the coefficients α = m/2^{k+1}, β = 2^{hd}/m of a label
-- statement:
--   For a matrix $M$, $d\in\mathbb N$, reals $\alpha,\beta$ and a basis index $z$: $K:=\alpha(I-M)^d\big(I-\beta(I+M)^d|z\rangle\langle z|\big)$. For a natural number $m$ with bit length $k$ (`Nat.size m`, so $2^{k-1}\le m<2^k$ when $m\ge1$): $\alpha:=m/2^{k+1}$ and $\beta:=2^{hd}/m$.
--
--   **Formalization Note** Validity of a label, $2^{hd+2}\le m<2^\ell$ with $\ell=(h+1)d+1$, is stated in the theorems that use it.
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Equation (1.1), p. 5; Sections 5.1-5.2, p. 19

import Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates

open Matrix

/-!
# The matrix `K` and the coefficients `α`, `β` of a label `(z, m)`

Liu and Vidick, arXiv:2609.15926v3, §5.1-§5.2, pp. 19-20, Eq. (1.1) (p. 5). For a `2^w × 2^w`
matrix `M` (the acceptance operator), `d ∈ ℕ`, coefficients `α, β` and `z ∈ {0,1}^w`,
`K := α (I − M)^d (I − β (I + M)^d |z⟩⟨z|)`. For an integer `m ≥ 1` of bit length `k` (excluding
leading zeros, `2^{k−1} ≤ m < 2^k`), `α := m / 2^{k+1}` and `β := 2^{hd}/m`. A label `(z, m)` is valid
when `2^{hd+2} ≤ m < 2^ℓ`, `ℓ := (h + 1)d + 1`.
-/

namespace PerfCompQPS

/-- `K := α (I − M)^d (I − β (I + M)^d |z⟩⟨z|)` (p. 19). -/
noncomputable def Kmat {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (d : ℕ)
    (α β : ℝ) (z : ι) : Matrix ι ι ℂ :=
  (α : ℂ) • ((1 - M) ^ d *
    (1 - (β : ℂ) • ((1 + M) ^ d * Matrix.of fun i j => if i = z ∧ j = z then (1 : ℂ) else 0)))

/-- `α := m / 2^{k+1}` with `k = Nat.size m` the bit length of `m` (p. 19). -/
noncomputable def alphaOf (m : ℕ) : ℝ := (m : ℝ) / 2 ^ (Nat.size m + 1)

/-- `β := 2^{hd}/m` (p. 19). -/
noncomputable def betaOf (h d m : ℕ) : ℝ := (2 : ℝ) ^ (h * d) / (m : ℝ)

end PerfCompQPS


