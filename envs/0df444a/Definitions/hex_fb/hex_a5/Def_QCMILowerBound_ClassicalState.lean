-- Prove2me | Definitions.hex_fb.hex_a5.Def_QCMILowerBound_ClassicalState
-- name    : QCMILowerBound_ClassicalState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:28.484833+00:00
-- url     : https://prove2.me/theorems/fba5e594-4cad-55ec-9842-a72442c66810
-- title:
--   The operator $M=\rho_{AB}^{1/2}\rho_B^{-1/2}\rho_{BC}^{1/2}$, classical tripartite states and the ratio $p_{ij}p_{jk}/p_j$
-- statement:
--   For an operator $\rho=\rho_{ABC}$, $M=(\rho_{AB}^{1/2}\otimes 1_C)(1_A\otimes\rho_B^{-1/2}\otimes 1_C)(1_A\otimes\rho_{BC}^{1/2})$ (p. 2). For a joint probability distribution $\{p_{ijk}\}$ on $A\times(B\times C)$, the classical state is $\rho_{ABC}=\sum_{i,j,k}p_{ijk}|ijk\rangle\langle ijk|$, with marginals $p_{ij}=\sum_kp_{ijk}$, $p_{jk}=\sum_ip_{ijk}$, $p_j=\sum_{i,k}p_{ijk}$, and the ratio $p_{ij}p_{jk}/p_j$ (Remark 3.1, p. 7).
--
--   **Formalization Note** $\rho_B^{-1/2}$ is `cfc (x ↦ x^(-1/2))`; the mission uses $M$ and the ratio only when every $p_j>0$, where this is the inverse square root and the ratio has a nonzero denominator.
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Section 1 (p. 2), Remark 3.1 (p. 7)

import Mathlib
import Definitions.hex_93.hex_bf.Def_QCMILowerBound_MatrixFunctions
import Definitions.hex_13.hex_b4.Def_QCMILowerBound_Tripartite

noncomputable section

namespace QCMILowerBound

/-!
# The operator `M`, classical tripartite states and their Markov ratio

L. Zhang, J. Wu, arXiv:1403.1424v2, Section 1 (p. 2) and Remark 3.1 (p. 7):
`M = (ρ_AB^{1/2} ⊗ 1_C)(1_A ⊗ ρ_B^{-1/2} ⊗ 1_C)(1_A ⊗ ρ_BC^{1/2})`, and for a joint probability
distribution `{p_ijk}` the diagonal state `ρ_ABC = Σ_{i,j,k} p_ijk |ijk⟩⟨ijk|` with marginals
`p_ij = Σ_k p_ijk`, `p_jk = Σ_i p_ijk`, `p_j = Σ_{i,k} p_ijk`. Indices `i ∈ A`, `j ∈ B`, `k ∈ C`;
`|ijk⟩` is the basis vector indexed by `(i, (j, k)) : A × (B × C)`.
-/

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- `M = (ρ_AB^{1/2} ⊗ 1_C)(1_A ⊗ ρ_B^{-1/2} ⊗ 1_C)(1_A ⊗ ρ_BC^{1/2})` (p. 2). `ρ_B^{-1/2}` is
`minvsqrt`, the inverse square root whenever `ρ_B` is invertible (the only case the mission uses). -/
def opM (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  padAB (msqrt (margAB ρ)) * padB (minvsqrt (margB ρ)) * padBC (msqrt (margBC ρ))

/-- `p` is a joint probability distribution on `A × (B × C)`. -/
def IsJointDistribution (p : A × (B × C) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The diagonal (classical) state `Σ_{i,j,k} p_ijk |ijk⟩⟨ijk|`. -/
def classicalState (p : A × (B × C) → ℝ) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.diagonal fun x => (p x : ℂ)

/-- `p_ij = Σ_k p_ijk`. -/
def pIJ (p : A × (B × C) → ℝ) (i : A) (j : B) : ℝ := ∑ k, p (i, (j, k))

/-- `p_jk = Σ_i p_ijk`. -/
def pJK (p : A × (B × C) → ℝ) (j : B) (k : C) : ℝ := ∑ i, p (i, (j, k))

/-- `p_j = Σ_{i,k} p_ijk`. -/
def pJ (p : A × (B × C) → ℝ) (j : B) : ℝ := ∑ i, ∑ k, p (i, (j, k))

/-- The ratio `p_ij p_jk / p_j` at `(i, (j, k))`; the mission uses it only when every `p_j > 0`. -/
def markovRatio (p : A × (B × C) → ℝ) (x : A × (B × C)) : ℝ :=
  pIJ p x.1 x.2.1 * pJK p x.2.1 x.2.2 / pJ p x.2.1

end QCMILowerBound


