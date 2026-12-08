-- Prove2me | Definitions.hex_ee.hex_80.Def_ChainMapGadgets_Vectorisation
-- name    : ChainMapGadgets_Vectorisation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T03:27:28.460198+00:00
-- url     : https://prove2.me/theorems/ee8010d6-72c5-5337-be7b-02884dea45d2
-- title:
--   Vectorisation $\mathcal V$ and the matrices $M$ (14), $P$ (19), $P_{\mathrm{CZ}}$ (87)
-- statement:
--   $\operatorname{vec}$ is column-stacking: for $X\in\mathbb F_2^{m\times n}$, $\operatorname{vec}X\in\mathbb F_2^{mn}$ stacks the columns of $X$ from left to right (Mathlib's `Matrix.vec`, indexed by pairs (column, row)); it satisfies $\operatorname{vec}(SXQ)=(Q^{\mathsf T}\otimes S)\operatorname{vec}X$ (Eq. (11)), $\otimes$ the Kronecker product. The vectorisation map is $\mathcal V(\gamma_2,\gamma_1,\gamma_0)=(\operatorname{vec}\gamma_2,\operatorname{vec}\gamma_1,\operatorname{vec}\gamma_0)$ (Eq. (15)) and
--   $$M=\begin{pmatrix}I_{r_Z^B}\otimes(H_Z^A)^{\mathsf T}&H_Z^B\otimes I_{n_A}&0\\0&I_{n_B}\otimes H_X^A&(H_X^B)^{\mathsf T}\otimes I_{r_X^A}\end{pmatrix}\qquad(14).$$
--   "The columns of $N$ form a basis of $S$" means they are linearly independent and span $S$. For matrices $N_B$, $U_A$ (intended: columns bases of $\ker\partial_1^B$ and $\ker(\partial_2^A)^{\mathsf T}$),
--   $P=\begin{pmatrix}N_B^{\mathsf T}\otimes\partial_1^A\\(\partial_2^B)^{\mathsf T}\otimes U_A^{\mathsf T}\end{pmatrix}$ (19), and for $N_B^\vee$ (intended: columns a basis of $\ker(\partial_2^B)^{\mathsf T}$), $P_{\mathrm{CZ}}=\begin{pmatrix}(N_B^\vee)^{\mathsf T}\otimes\partial_1^A\\\partial_1^B\otimes U_A^{\mathsf T}\end{pmatrix}$ (87), with $\partial_1=H_X$, $(\partial_2)^{\mathsf T}=H_Z$.
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Section 3.1, Eqs. (11)-(19), p. 6; Appendix B.2, Eq. (87), p. 32

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace ChainMapGadgets

/-! Vectorisation (arXiv:2607.02482v1, Section 3.1, Eqs. (11)-(19), p. 6; Appendix B.2,
Eq. (87), p. 32). `vec` is Mathlib's column-stacking `Matrix.vec`: for `X : Matrix m n R`,
`vec X : n × m → R`, `vec X (j, i) = X i j` (column index first), and Mathlib's
`kronecker_mulVec_vec` reads `(Q ⊗ₖ S) *ᵥ vec X = vec (S * X * Qᵀ)`, i.e. the paper's (11)
`vec(SXQ) = (Qᵀ ⊗ S) vec X`. Kronecker products are `⊗ₖ` (`Matrix.kroneckerMap (· * ·)`),
indexed by pairs (row of the left factor, row of the right factor). -/

/-- The vectorisation map `𝒱 (γ₂, γ₁, γ₀) = (vec γ₂, vec γ₁, vec γ₀)` (Eq. (15)), the three blocks
concatenated in this order. -/
def vecV (B A : CSSCode)
    (γ : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2) × Matrix (Fin A.n) (Fin B.n) (ZMod 2) ×
      Matrix (Fin A.rX) (Fin B.rX) (ZMod 2)) :
    ((Fin B.rZ × Fin A.rZ) ⊕ (Fin B.n × Fin A.n)) ⊕ (Fin B.rX × Fin A.rX) → ZMod 2 :=
  Sum.elim (Sum.elim (vec γ.1) (vec γ.2.1)) (vec γ.2.2)

/-- The binary matrix `M` of Eq. (14):
`M = [[I_{r_Z^B} ⊗ (H_Z^A)ᵀ, H_Z^B ⊗ I_{n_A}, 0], [0, I_{n_B} ⊗ H_X^A, (H_X^B)ᵀ ⊗ I_{r_X^A}]]`.
Row blocks: `r_Z^B · n_A` rows (Eq. (12)), then `n_B · r_X^A` rows (Eq. (13)); column blocks match
`vec γ₂`, `vec γ₁`, `vec γ₀`. -/
def matM (B A : CSSCode) :
    Matrix ((Fin B.rZ × Fin A.n) ⊕ (Fin B.n × Fin A.rX))
      (((Fin B.rZ × Fin A.rZ) ⊕ (Fin B.n × Fin A.n)) ⊕ (Fin B.rX × Fin A.rX)) (ZMod 2) :=
  fromRows
    (fromCols
      (fromCols ((1 : Matrix (Fin B.rZ) (Fin B.rZ) (ZMod 2)) ⊗ₖ A.HZᵀ)
        (B.HZ ⊗ₖ (1 : Matrix (Fin A.n) (Fin A.n) (ZMod 2))))
      0)
    (fromCols
      (fromCols 0 ((1 : Matrix (Fin B.n) (Fin B.n) (ZMod 2)) ⊗ₖ A.HX))
      (B.HXᵀ ⊗ₖ (1 : Matrix (Fin A.rX) (Fin A.rX) (ZMod 2))))

/-- "The columns of `N` form a basis of the subspace `S`": the columns `j ↦ (i ↦ N i j)` are
linearly independent and span `S`. -/
def IsColumnBasis {m k : ℕ} (S : Submodule (ZMod 2) (Fin m → ZMod 2))
    (N : Matrix (Fin m) (Fin k) (ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) (fun j : Fin k => fun i : Fin m => N i j) ∧
    Submodule.span (ZMod 2) (Set.range fun j : Fin k => fun i : Fin m => N i j) = S

/-- The matrix `P = [[N_Bᵀ ⊗ ∂₁^A], [(∂₂^B)ᵀ ⊗ U_Aᵀ]]` of Eq. (19), with `∂₁^A = H_X^A` and
`(∂₂^B)ᵀ = H_Z^B`. Intended use: the columns of `NB` form a basis of `ker ∂₁^B` and the columns
of `UA` a basis of `ker (∂₂^A)ᵀ` (Eqs. (17)-(18)). -/
def matP (B A : CSSCode) {kN kU : ℕ} (NB : Matrix (Fin B.n) (Fin kN) (ZMod 2))
    (UA : Matrix (Fin A.n) (Fin kU) (ZMod 2)) :
    Matrix ((Fin kN × Fin A.rX) ⊕ (Fin B.rZ × Fin kU)) (Fin B.n × Fin A.n) (ZMod 2) :=
  fromRows (NBᵀ ⊗ₖ A.HX) (B.HZ ⊗ₖ UAᵀ)

/-- The matrix `P_CZ = [[(N^∨_B)ᵀ ⊗ ∂₁^A], [∂₁^B ⊗ U_Aᵀ]]` of Eq. (87), with `∂₁ = H_X`.
Intended use: the columns of `NvB` form a basis of `ker (∂₂^B)ᵀ` and those of `UA` a basis of
`ker (∂₂^A)ᵀ` (Eqs. (85)-(86)). -/
def matPCZ (B A : CSSCode) {kN kU : ℕ} (NvB : Matrix (Fin B.n) (Fin kN) (ZMod 2))
    (UA : Matrix (Fin A.n) (Fin kU) (ZMod 2)) :
    Matrix ((Fin kN × Fin A.rX) ⊕ (Fin B.rX × Fin kU)) (Fin B.n × Fin A.n) (ZMod 2) :=
  fromRows (NvBᵀ ⊗ₖ A.HX) (B.HX ⊗ₖ UAᵀ)

end ChainMapGadgets


