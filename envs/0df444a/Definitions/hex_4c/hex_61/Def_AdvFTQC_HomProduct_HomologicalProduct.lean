-- Prove2me | Definitions.hex_4c.hex_61.Def_AdvFTQC_HomProduct_HomologicalProduct
-- name    : AdvFTQC_HomProduct_HomologicalProduct
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:06.728274+00:00
-- url     : https://prove2.me/theorems/4c61b5bc-8ba7-526b-89c2-0b9407e9af43
-- title:
--   Single-sector homological product $\partial=\sum_iI^{\otimes i-1}\otimes(H^i_X)^\top H^i_Z\otimes I^{\otimes u-i}$ and stabilizer weight (Definition A.2)
-- statement:
--   Definition A.2 of arXiv:2608.16857v2 (p. 129), and the stabilizer weight defined in the paragraph after it.
--
--   Let $u\in\mathbb N$. For $i\in[u]$ let $C^i=(C^i_X,C^i_Z)=(\ker H^i_X,\ker H^i_Z)$, where $H^i_X,H^i_Z\in F^{R_i\times N_i}$ are parity-check matrices with the same finite row set $R_i$ and coordinate set $N_i$ (the paper's $[n_i]$).
--
--   - **Factor hypotheses.** $H^i_X$ and $H^i_Z$ have full rank, i.e. rank $|R_i|$ (linearly independent rows), so that $\dim C^i_X=|N_i|-|R_i|=\dim C^i_Z$; and $C^i$ is a CSS non-subsystem code, $(C^i_X)^\perp\subseteq C^i_Z$.
--   - **Factor boundary.** $\partial^i=(H^i_X)^\top H^i_Z\in F^{N_i\times N_i}$.
--   - **Homological boundary.** $\partial=\sum_{i\in[u]}I^{\otimes i-1}\otimes\partial^i\otimes I^{\otimes u-i}$, a square matrix indexed by $\prod_iN_i$: its entry in row $x$ and column $y$ is $\sum_i[x_j=y_j\ \text{for all}\ j\ne i]\,\partial^i[x_i,y_i]$.
--   - **Single-sector homological product.** $C=(C_X,C_Z)$ with $C_X=\ker(\partial^\top)$ and $C_Z=\ker(\partial)$.
--   - **Stabilizer weight.** The maximum number of nonzero entries in any row or column of $\partial$.
--
--   The paper restricts homological products to fields of characteristic 2 (then $\partial^2=0$, so $C_X^\perp=\operatorname{im}\partial\subseteq\ker\partial=C_Z$ and $C$ is a non-subsystem code). The Lean definition is the same formula over any field; every theorem that uses it assumes characteristic 2.
--
--   The paper writes $H^i_X,H^i_Z\in\mathbb F_q^{\ell_i\times n_i}$ "so that $\dim(C^i_X)=\ell_i=\dim(C^i_Z)$". A full-rank $\ell_i\times n_i$ matrix has kernel of dimension $n_i-\ell_i$, so the printed shape is a typo for $(n_i-\ell_i)\times n_i$. The definition takes an arbitrary shared row set $R_i$: the product $(H^i_X)^\top H^i_Z$ needs equal row counts, and full rank then gives $\dim C^i_X=\dim C^i_Z$.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition A.2 and the following paragraph, p. 129

import Mathlib
import Definitions.hex_5e.hex_bc.Def_AdvFTQC_HomProduct_CSSCodes

namespace AdvFTQC.HomProduct

/-!
Definition A.2 (arXiv:2608.16857v2, p. 129): the single-sector homological product of CSS
non-subsystem codes given by parity-check matrices, and its stabilizer weight (p. 129, the
paragraph after Definition A.2).

The index set `[u]` is `Fin u`. Factor `i` has coordinate set a finite type `N i` (the paper's
`[nᵢ]`); its parity-check matrices `Hⁱ_X, Hⁱ_Z ∈ F^{R i × N i}` share a finite row set `R i`
(the product `(Hⁱ_X)^⊤ Hⁱ_Z` requires equal row counts; the paper writes `F^{ℓᵢ × nᵢ}` for both). The product has coordinate set `∀ i, N i` (the paper's
`[n₁] × ⋯ × [n_u]`, of size `n₁ ⋯ n_u`), and `∂ ∈ ⊗ᵢ F^{nᵢ × nᵢ} ≅ F^{n₁⋯n_u × n₁⋯n_u}` is
the corresponding square matrix.

The paper restricts homological products to fields of characteristic 2 (where `∂² = 0`); the
formula below makes sense over any field, and every theorem using it assumes `CharP F 2`.
-/

open Matrix

variable {F : Type*} [Field F]

/-- The code `C = (C_X, C_Z) = (ker H_X, ker H_Z)` with parity-check matrices `H_X`, `H_Z`. -/
def parityCheckCode {N R : Type*} [Fintype N]
    (HX : Matrix R N F) (HZ : Matrix R N F) : CSSCode F N where
  CX := LinearMap.ker HX.mulVecLin
  CZ := LinearMap.ker HZ.mulVecLin

/-- The hypotheses of Definition A.2 on one factor: `H_X, H_Z ∈ F^{R × N}` are full-rank
parity-check matrices (rank equal to the number of rows `|R|`, i.e. linearly independent rows, so
that `dim C_X = |N| − |R| = dim C_Z`), and `C = (ker H_X, ker H_Z)` is a CSS non-subsystem code,
`(ker H_X)^⊥ ⊆ ker H_Z`. -/
structure IsHomProductFactor {N R : Type*} [Fintype N] [Fintype R]
    (HX : Matrix R N F) (HZ : Matrix R N F) : Prop where
  rank_HX : HX.rank = Fintype.card R
  rank_HZ : HZ.rank = Fintype.card R
  nonSubsystem : (parityCheckCode HX HZ).IsNonSubsystem

/-- Definition A.2: `∂ⁱ = (Hⁱ_X)^⊤ Hⁱ_Z ∈ F^{nᵢ × nᵢ}`. -/
def factorBoundary {N R : Type*} [Fintype R]
    (HX : Matrix R N F) (HZ : Matrix R N F) : Matrix N N F :=
  HXᵀ * HZ

/-- The matrix `∑_{i ∈ [u]} I^{⊗ i−1} ⊗ dⁱ ⊗ I^{⊗ u−i}` on the coordinate set `∏ᵢ Nᵢ`: its entry
in row `x` and column `y` is `∑ᵢ [xⱼ = yⱼ for all j ≠ i] · dⁱ[xᵢ, yᵢ]`. -/
def singleSectorSum {u : ℕ} {N : Fin u → Type*} [∀ i, DecidableEq (N i)]
    (d : ∀ i, Matrix (N i) (N i) F) : Matrix (∀ i, N i) (∀ i, N i) F :=
  fun x y => ∑ i, if (∀ j, j ≠ i → x j = y j) then d i (x i) (y i) else 0

/-- Definition A.2: the matrix `∂ := ∑_{i ∈ [u]} I^{⊗ i−1} ⊗ ∂ⁱ ⊗ I^{⊗ u−i}` with
`∂ⁱ = (Hⁱ_X)^⊤ Hⁱ_Z`. -/
def homBoundary {u : ℕ} {N R : Fin u → Type*} [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (R i)]
    (HX : ∀ i, Matrix (R i) (N i) F) (HZ : ∀ i, Matrix (R i) (N i) F) :
    Matrix (∀ i, N i) (∀ i, N i) F :=
  singleSectorSum fun i => factorBoundary (HX i) (HZ i)

/-- Definition A.2: the single-sector homological product `C = (C_X, C_Z)` of the codes
`Cⁱ = (ker Hⁱ_X, ker Hⁱ_Z)`, given by `C_X = ker(∂^⊤)` and `C_Z = ker(∂)`. -/
def homologicalProduct {u : ℕ} {N R : Fin u → Type*} [∀ i, Fintype (N i)]
    [∀ i, DecidableEq (N i)] [∀ i, Fintype (R i)]
    (HX : ∀ i, Matrix (R i) (N i) F) (HZ : ∀ i, Matrix (R i) (N i) F) :
    CSSCode F (∀ i, N i) where
  CX := LinearMap.ker (homBoundary HX HZ)ᵀ.mulVecLin
  CZ := LinearMap.ker (homBoundary HX HZ).mulVecLin

/-- The stabilizer weight of a square matrix `∂` (p. 129, after Definition A.2): the maximum
number of nonzero entries in any row or any column of `∂`. -/
def stabilizerWeight {P : Type*} [Fintype P] [DecidableEq F] (M : Matrix P P F) : ℕ :=
  max (Finset.univ.sup fun x => (Finset.univ.filter fun y => M x y ≠ 0).card)
    (Finset.univ.sup fun y => (Finset.univ.filter fun x => M x y ≠ 0).card)

end AdvFTQC.HomProduct


