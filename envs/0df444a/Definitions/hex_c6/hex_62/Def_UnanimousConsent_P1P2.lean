-- Prove2me | Definitions.hex_c6.hex_62.Def_UnanimousConsent_P1P2
-- name    : UnanimousConsent_P1P2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:07.871822+00:00
-- url     : https://prove2.me/theorems/c6625143-9685-59c5-8f5b-072444474198
-- title:
--   Problems (P1) and (P2): randomized binary tests ω : Θ → [0, 1] (Section A.2)
-- statement:
--   **Problems (P1), (P2)** (Section A.2, pp. 26-27). A proposal rule is a measurable $\omega:\mathbb R\to[0,1]$, $\omega(\theta)$ the probability of the proposal signal in state $\theta$.
--
--   (P1): maximize $\int_\Theta u\omega\,dG\cdot F\{\lambda\in\Lambda:\int_\Theta v(\theta,\lambda)\omega(\theta)\,dG\ge0\}$ subject to $\int_\Theta u(1-\omega)\,dG\le0$ if $\omega\not\equiv0$.
--
--   (P2) at the cutoff type $\lambda^*$: maximize $\int_\Theta u\omega\,dG\cdot\Pr[\lambda\ge\lambda^*]$ subject to $\int_\Theta u(1-\omega)\,dG\le0$ and $\int_\Theta v(\theta,\lambda^*)\omega(\theta)\,dG\ge0$. A solution is a feasible rule whose objective is at least that of every feasible rule.
--
--   **Formalization Note.** $\Pr[\lambda\ge\lambda^*]=F([\lambda^*,\infty))$. "$\omega\not\equiv0$" is read on $\Theta$.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section A.2, pp. 26-27 (PDF 27-28)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model

open MeasureTheory Set

namespace UnanimousConsent

/-- A randomized binary test in the form of Section A.2 (p. 26): a measurable `ω : ℝ → [0, 1]`,
`ω(θ)` being the probability of the proposal signal in state `θ`. -/
def IsProposalRule (ω : ℝ → ℝ) : Prop := Measurable ω ∧ ∀ θ, ω θ ∈ Icc (0 : ℝ) 1

/-- Problem (P1) (p. 26), objective: `∫_Θ u ω dG · Pr[∫_Θ v(θ, λ) ω(θ) dG ≥ 0]`. -/
noncomputable def Env.P1Obj (E : Env) (ω : ℝ → ℝ) : ℝ :=
  (∫ θ in stateSpace, E.u θ * ω θ ∂E.G) *
    E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in stateSpace, E.v θ l * ω θ ∂E.G}

/-- Problem (P1), feasibility: a proposal rule with `∫_Θ u (1 − ω) dG ≤ 0` if `ω ≢ 0`
(on `Θ`). -/
def Env.P1Feasible (E : Env) (ω : ℝ → ℝ) : Prop :=
  IsProposalRule ω ∧ ((∃ θ ∈ stateSpace, ω θ ≠ 0) →
    ∫ θ in stateSpace, E.u θ * (1 - ω θ) ∂E.G ≤ 0)

/-- Problem (P2) at the cutoff type `λ*` (p. 27), objective:
`∫_Θ u ω dG · Pr[λ ≥ λ*]`. -/
noncomputable def Env.P2Obj (E : Env) (ls : ℝ) (ω : ℝ → ℝ) : ℝ :=
  (∫ θ in stateSpace, E.u θ * ω θ ∂E.G) * E.F.real (Ici ls)

/-- Problem (P2) at `λ*`, feasibility: a proposal rule with `∫_Θ u (1 − ω) dG ≤ 0` and
`∫_Θ v(θ, λ*) ω(θ) dG ≥ 0`. -/
def Env.P2Feasible (E : Env) (ls : ℝ) (ω : ℝ → ℝ) : Prop :=
  IsProposalRule ω ∧ ∫ θ in stateSpace, E.u θ * (1 - ω θ) ∂E.G ≤ 0 ∧
    0 ≤ ∫ θ in stateSpace, E.v θ ls * ω θ ∂E.G

/-- `ω` solves Problem (P2) at `λ*`: feasible, and its objective is at least that of every
feasible proposal rule. -/
def Env.SolvesP2 (E : Env) (ls : ℝ) (ω : ℝ → ℝ) : Prop :=
  E.P2Feasible ls ω ∧ ∀ ω', E.P2Feasible ls ω' → E.P2Obj ls ω' ≤ E.P2Obj ls ω

end UnanimousConsent


