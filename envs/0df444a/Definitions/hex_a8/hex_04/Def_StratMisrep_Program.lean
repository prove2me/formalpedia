-- Prove2me | Definitions.hex_a8.hex_04.Def_StratMisrep_Program
-- name    : StratMisrep_Program
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:12.337788+00:00
-- url     : https://prove2.me/theorems/a80425c4-8a88-5a0a-bd11-e70984fb0806
-- title:
--   The symmetric program $(\hat P_\alpha)$: objective, constraints, value $\hat V_\alpha$, optimal contests
-- statement:
--   For $n$ agents and $k$ items the symmetric (single-agent) program is
--   $$\hat V_\alpha = \sup_{Q, U} E_\theta[\alpha \theta Q(\theta) + (1-\alpha) U(\theta)] \quad \text{s.t. } Q \text{ is monotone and feasible, } (Q, U) \text{ satisfies (IC)}.$$
--   An optimal solution (an optimal contest) $(Q_\alpha, U_\alpha)$ is a feasible pair whose objective is at least that of every feasible pair.
--
--   **Formalization Note** $Q : \Theta \to [0,1]$; feasibility is (ĉIF) with the $Q_E$ of $(n,k)$ (p. 12: for monotone allocations in symmetric environments interim feasibility is equivalent to (ĉIF), Lemma 5). $\hat V_\alpha$ is the real supremum of a non-empty set bounded above by $\alpha\bar\theta + 1 - \alpha$.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, program (P̂_α), p. 10

import Mathlib
import Definitions.hex_62.hex_26.Def_StratMisrep_QE
import Definitions.hex_ab.hex_03.Def_StratMisrep_ICcond

namespace StratMisrep

open MeasureTheory

/-- The single-agent objective `E_θ[α·θ·Q(θ) + (1 − α)·U(θ)]` of the program `(P̂_α)`
(arXiv:2603.04173v1, p. 10). For a symmetric profile it is `1/n` times `Obj_α` of (1). -/
noncomputable def obj (D : CHMSPricing.SpmMatroid.ValueDist) (α : ℝ) (Q U : ℝ → ℝ) : ℝ :=
  ∫ θ, (α * θ * Q θ + (1 - α) * U θ) ∂D.law

/-- The constraints of the symmetric program `(P̂_α)` for `n` agents and `k` items (p. 10):
`Q : Θ → [0, 1]` is monotone and feasible, and `(Q, U)` satisfies (IC) of Lemma 2.

**Formalization Note** Feasibility is the cumulative constraint (ĉIF) with the efficient rule
`Q_E` of `(n, k)`: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5) that for
monotone allocations in symmetric environments interim feasibility is equivalent to it. -/
def Admissible (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (n k : ℕ) (Q U : ℝ → ℝ) : Prop :=
  (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ Q θ ∧ Q θ ≤ 1) ∧ MonotoneOn Q (Set.Icc D.lo D.hi) ∧
    CIF D n k Q ∧ ICcond D η Q U

/-- An **optimal solution** `(Q_α, U_α)` of `(P̂_α)` for `n` agents and `k` items (an *optimal
contest*): an admissible pair whose objective is at least that of every admissible pair. -/
def IsOptimal (D : CHMSPricing.SpmMatroid.ValueDist) (η α : ℝ) (n k : ℕ) (Q U : ℝ → ℝ) : Prop :=
  Admissible D η n k Q U ∧ ∀ Q' U', Admissible D η n k Q' U' → obj D α Q' U' ≤ obj D α Q U

/-- The value `V̂_α = sup_{Q,U} E_θ[α·θ·Q(θ) + (1 − α)·U(θ)]` of `(P̂_α)` (p. 10).

**Formalization Note** The set is non-empty (`Q = U = 0` is admissible) and bounded above by
`α·θ̄ + (1 − α)` since `U ≤ Q ≤ 1`, so the real `sSup` is the supremum. -/
noncomputable def Vhat (D : CHMSPricing.SpmMatroid.ValueDist) (η α : ℝ) (n k : ℕ) : ℝ :=
  sSup {v | ∃ Q U, Admissible D η n k Q U ∧ obj D α Q U = v}

end StratMisrep


