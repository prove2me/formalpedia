-- Prove2me | Definitions.hex_86.hex_aa.Def_AdvFTQC_Codes_ProductParityCheck
-- name    : AdvFTQC_Codes_ProductParityCheck
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T07:25:34.541076+00:00
-- url     : https://prove2.me/theorems/86aa40fa-ac12-59bb-8d30-bf96acce6787
-- title:
--   Product-code parity-check matrix (Definition 3.2)
-- statement:
--   Definition 3.2 of arXiv:2608.16857v2 (p. 19).
--
--   For $i$ in a finite index set (the paper's $[u]$), let $H_i\in F^{R_i\times N_i}$ be a matrix with row set $R_i$ (the paper's $[m_i]$) and column set $N_i$ (the paper's $[n_i]$). Let $N=\prod_i N_i$. For each $i$ let
--   $$S_i=[n_1]\times\dots\times[n_{i-1}]\times[m_i]\times[n_{i+1}]\times\dots\times[n_u],$$
--   encoded as $R_i\times\prod_{j\ne i}N_j$ (the row index of $H_i$ together with the other column coordinates), and let $S=\bigsqcup_i S_i$. The product-code parity-check matrix $H\in F^{S\times N}$ associated to $H_1,\dots,H_u$ is given for $x\in F^N$ by
--   $$Hx=\big((I^{\otimes i-1}\otimes H_i\otimes I^{\otimes u-i})x\big)_{i}\in\bigoplus_i F^{S_i}=F^S.$$
--   Explicitly, the entry of $H$ in row $(i,(r,y))$ and column $x$ is $H_i[r,x_i]$ when $x_j=y_j$ for every $j\ne i$, and $0$ otherwise.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.2, p. 19

import Mathlib

namespace AdvFTQC.Codes

/-!
Definition 3.2 (arXiv:2608.16857v2, p. 19): the product-code parity-check matrix.

Factor `i` has column set `Nᵢ` (the paper's `[nᵢ]`) and row set `Rᵢ` (the paper's `[mᵢ]`), and
`Hᵢ ∈ F^{Rᵢ × Nᵢ}`. The column set of `H` is `N = ∏ᵢ Nᵢ`. The paper's row block
`Sᵢ = [n₁] × ⋯ × [n_{i−1}] × [mᵢ] × [n_{i+1}] × ⋯ × [n_u]` is encoded as
`Rᵢ × ∏_{j ≠ i} Nⱼ` (the row index of `Hᵢ` together with the remaining column coordinates), and
`S = ⊔ᵢ Sᵢ` as the sigma type `Σ i, Sᵢ`.
-/

variable {F : Type*} [Field F]

/-- The paper's row block `Sᵢ`, encoded as `Rᵢ × ∏_{j ≠ i} Nⱼ`. -/
abbrev ProductCheckRow {ι : Type*} (R N : ι → Type*) (i : ι) : Type _ :=
  R i × (∀ j : {j // j ≠ i}, N j)

/-- Definition 3.2: the product-code parity-check matrix `H ∈ F^{S × N}` associated to
`H₁, …, H_u`, given by `H x = ((I^{⊗ i−1} ⊗ Hᵢ ⊗ I^{⊗ u−i}) x)_{i}`. The entry of
`I^{⊗ i−1} ⊗ Hᵢ ⊗ I^{⊗ u−i}` in row `(r, y) ∈ Sᵢ` and column `x ∈ N` is `Hᵢ[r, xᵢ]` if `x`
agrees with `y` off coordinate `i`, and `0` otherwise. -/
def productParityCheck {ι : Type*} [Fintype ι] [DecidableEq ι] {R N : ι → Type*}
    [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    (H : ∀ i, Matrix (R i) (N i) F) :
    Matrix (Σ i, ProductCheckRow R N i) (∀ i, N i) F :=
  fun s x => if (∀ j : {j // j ≠ s.1}, x j = s.2.2 j) then H s.1 s.2.1 (x s.1) else 0

end AdvFTQC.Codes


