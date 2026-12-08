-- Prove2me | Definitions.hex_2b.hex_e2.Def_ZhangCMISelfComm_ClassicalState
-- name    : ZhangCMISelfComm_ClassicalState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:33.182+00:00
-- url     : https://prove2.me/theorems/2be24e94-3622-5070-aa26-f6a575254dc4
-- title:
--   Joint distributions $\{p_{ijk}\}$, the diagonal state $\sum p_{ijk}|ijk\rangle\langle ijk|$, marginals and the ratio $p_{ij}p_{jk}/p_j$
-- statement:
--   For finite index sets $A\ni i$, $B\ni j$, $C\ni k$ (the computational bases of $\mathcal H_A,\mathcal H_B,\mathcal H_C$):
--
--   - $p$ is a **joint probability distribution**: $p_{ijk}\ge0$ and $\sum_{i,j,k}p_{ijk}=1$.
--   - The **classical state** $\rho_{ABC}=\sum_{i,j,k}p_{ijk}|ijk\rangle\langle ijk|$ (p. 5).
--   - Marginals $p_{ij}=\sum_kp_{ijk}$, $p_{jk}=\sum_ip_{ijk}$, $p_j=\sum_{i,k}p_{ijk}$ (p. 6).
--   - The ratio $p_{ij}p_{jk}/p_j$, taken to be $0$ when $p_j=0$.
--
--   **Formalization Note** The convention at $p_j=0$ is Lean's $x/0=0$; it is the natural value, since $p_j=0$ forces $p_{ij}=p_{jk}=0$ for a distribution (and it is the value of $MM^\dagger$ there, because $\rho_B^{-1/2}$ vanishes on the kernel).
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 3, pp. 5-6

import Mathlib

noncomputable section

namespace ZhangCMISelfComm

/-!
# The classical (diagonal) tripartite state of Section 3

L. Zhang, arXiv:1212.5023v2, Section 3, pp. 5-6: `ρ_ABC = Σ_{i,j,k} p_ijk |ijk⟩⟨ijk|` for an
arbitrary joint probability distribution `{p_ijk}`, with marginals `p_ij = Σ_k p_ijk`,
`p_jk = Σ_i p_ijk`, `p_j = Σ_{i,k} p_ijk`. Indices `i ∈ A`, `j ∈ B`, `k ∈ C` label the
computational bases; `|ijk⟩` is the basis vector indexed by `(i, (j, k)) : A × (B × C)`.
-/

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- `p` is a joint probability distribution on `A × (B × C)`. -/
def IsJointDistribution (p : A × (B × C) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The diagonal state `Σ_{i,j,k} p_ijk |ijk⟩⟨ijk|`. -/
def classicalState (p : A × (B × C) → ℝ) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.diagonal fun x => (p x : ℂ)

/-- `p_ij = Σ_k p_ijk`. -/
def pIJ (p : A × (B × C) → ℝ) (i : A) (j : B) : ℝ := ∑ k, p (i, (j, k))

/-- `p_jk = Σ_i p_ijk`. -/
def pJK (p : A × (B × C) → ℝ) (j : B) (k : C) : ℝ := ∑ i, p (i, (j, k))

/-- `p_j = Σ_{i,k} p_ijk`. -/
def pJ (p : A × (B × C) → ℝ) (j : B) : ℝ := ∑ i, ∑ k, p (i, (j, k))

/-- The ratio `p_ij p_jk / p_j` at `(i, (j, k))`. Convention (declared): it is `0` when `p_j = 0`
(Lean's `x / 0 = 0`); then `p_ij = p_jk = 0` for a distribution, so the numerator vanishes too. -/
def markovRatio (p : A × (B × C) → ℝ) (x : A × (B × C)) : ℝ :=
  pIJ p x.1 x.2.1 * pJK p x.2.1 x.2.2 / pJ p x.2.1

end ZhangCMISelfComm


