-- Prove2me | Definitions.hex_05.hex_46.Def_BipartiteQS_Flower_AccessibleInfo
-- name    : BipartiteQS_Flower_AccessibleInfo
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:03.817565+00:00
-- url     : https://prove2.me/theorems/0546260b-b4c4-5a55-8b2b-429835f36f72
-- title:
--   Accessible information I_acc as an attained maximum over POVMs; the ensemble E = ½E₀ + ½E₁
-- statement:
--   For an ensemble $\{p_x,\rho_x\}$ and a measurement (POVM) $\{M_y\}$ with finitely many outcomes, the label $X$ and outcome $Y$ have joint law $P(x,y)=p_x\operatorname{Tr}(M_y\rho_x)$ and $I(X;Y)=H(X)+H(Y)-H(XY)$ (Shannon entropies in bits). $I_{acc}(\{p_x,\rho_x\})=\max_M I(X;Y)$ (p. xx); `IsAccessibleInfo p ρ v` says $v$ is the greatest value of $I(X;Y)$ over all measurements. The ensemble $E=\tfrac12E_0+\tfrac12E_1$ of Corollary 4.23 is $\{\tfrac1{2d},U_j|i\rangle\}_{i\in G,\,j\in\{0,1\}}$ with $U_0=\mathbb 1$, $U_1=U$.
--
--   **Formalization Note** Outcome sets are `Fin n` for every $n$ (every finite outcome set is in bijection with one); the maximum is stated as `IsGreatest`, i.e. attained.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 0.4 (p. xx) and Corollary 4.23, p. 146

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_d4.hex_53.Def_BipartiteQS_Flower_Ensembles

/-!
# Accessible information and the ensemble `E = ½E_0 + ½E_1` (Christandl 2006, p. xx and p. 146)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1. `I_acc(E) = max_M I(X;Y)` over measurements `M` with outcome `Y`
(Theorem 0.4, p. xx, PDF 21); measurements are POVMs (published `QAlgorithms.IsPOVM`) with a
finite outcome set `Fin n`; Shannon entropies are in bits.
-/

noncomputable section

open scoped Matrix

namespace BipartiteQS.Flower

open QAlgorithms

/-- Shannon entropy in bits of a finitely supported weight vector:
`H(P) = −Σ_z P(z) log₂ P(z)` (`0 log 0 = 0`). -/
def shannonBits {Z : Type} [Fintype Z] (P : Z → ℝ) : ℝ :=
  ∑ z, Real.negMulLog (P z) / Real.log 2

/-- `I(X;Y) = H(X) + H(Y) − H(XY)` (p. 93) for the label `X ~ p` of the ensemble `{p_x, ρ_x}`
and the outcome `Y` of the measurement `M`, whose joint law is
`P(x, y) = p_x Tr(M_y ρ_x)` (real part). -/
def measuredMutualInfo {X H : Type} [Fintype X] [Fintype H] {n : ℕ}
    (p : X → ℝ) (ρ : X → Matrix H H ℂ) (M : Fin n → Matrix H H ℂ) : ℝ :=
  let P : X × Fin n → ℝ := fun xy => p xy.1 * (M xy.2 * ρ xy.1).trace.re
  shannonBits (fun x => ∑ y, P (x, y)) + shannonBits (fun y => ∑ x, P (x, y)) - shannonBits P

/-- The values `I(X;Y)` over all measurements (POVMs with finitely many outcomes) on the
ensemble `{p_x, ρ_x}`. -/
def accessibleValues {X H : Type} [Fintype X] [Fintype H] [DecidableEq H]
    (p : X → ℝ) (ρ : X → Matrix H H ℂ) : Set ℝ :=
  {v | ∃ (n : ℕ) (M : Fin n → Matrix H H ℂ), IsPOVM M ∧ v = measuredMutualInfo p ρ M}

/-- `I_acc({p_x, ρ_x}) = v` with the maximum of Theorem 0.4 (p. xx) attained:
`v` is the greatest value of `I(X;Y)` over all measurements. -/
def IsAccessibleInfo {X H : Type} [Fintype X] [Fintype H] [DecidableEq H]
    (p : X → ℝ) (ρ : X → Matrix H H ℂ) (v : ℝ) : Prop :=
  IsGreatest (accessibleValues p ρ) v

/-- `U_j` with `U_0 = 𝟙`, `U_1 = U` (pp. 146, (4.7)). -/
def unitaryJ {G : Type} [DecidableEq G] (U : Matrix G G ℂ) (j : Fin 2) : Matrix G G ℂ :=
  if j = 0 then 1 else U

/-- The states `U_j|i⟩⟨i|U_j†` of `E = ½E_0 + ½E_1` (Corollary 4.23, p. 146), labelled by
`(i, j) ∈ G × {0,1}`. -/
def mixedEnsembleState {G : Type} [Fintype G] [DecidableEq G] (U : Matrix G G ℂ)
    (x : G × Fin 2) : Matrix G G ℂ :=
  unitaryJ U x.2 * ketBra x.1 * (unitaryJ U x.2)ᴴ

/-- The uniform weights `1/(2d)` of `E = ½E_0 + ½E_1` (Corollary 4.23, p. 146). -/
def mixedEnsembleWeight (G : Type) [Fintype G] (_ : G × Fin 2) : ℝ :=
  1 / (2 * (Fintype.card G : ℝ))

end BipartiteQS.Flower


