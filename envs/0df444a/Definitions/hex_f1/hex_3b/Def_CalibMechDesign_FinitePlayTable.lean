-- Prove2me | Definitions.hex_f1.hex_3b.Def_CalibMechDesign_FinitePlayTable
-- name    : CalibMechDesign_FinitePlayTable
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T22:32:47.880744+00:00
-- url     : https://prove2.me/theorems/f13bfe13-8c3e-56df-98b2-4d7a803985b4
-- title:
--   Finite path probabilities in a behavioral mechanism
-- statement:
--   For a finite history, let $P_i$ be the agent's probability of the recorded report or refusal and let $Q_i$ be the probability of the recorded allocation given that action and the state. The agent and designer contribute the respective path factors $$\prod_i P_i,\qquad \prod_i Q_i.$$ Histories are represented by a true-type word, an action word, and an allocation word. After refusal the allocation law assigns unit mass to the outside option.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix D.3.1, p. 69 finite-horizon recursion and (D.9); finite-message case.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open MeasureTheory ProbabilityTheory Finset
namespace CalibMechDesign.PlayTable
abbrev Act (M : Type*) := M ⊕ Unit

/-- Coordinates of a private history, written as three separate words. -/
def hist {Θ M A : Type*} {n : ℕ} (t : Fin n → Θ) (m : Fin n → Act M) (a : Fin n → A) :
    Fin n → Rec Θ M A := fun i => (t i,m i,a i)

/-- The public history of messages and allocations. -/
def publicHist {M A : Type*} {n : ℕ} (m : Fin n → Act M) (a : Fin n → A) : Fin n → Act M × A :=
  fun i => (m i,a i)

/-- The strict prefix that precedes date i. -/
def pre {X : Type*} {T : ℕ} (x : Fin T → X) (i : Fin T) : Fin i.val → X := fun l => x (l.castLE i.isLt.le)

abbrev Policy (Θ M A : Type*) := (n : ℕ) → (Fin n → Θ) → (Fin n → Act M) → (Fin n → A) → Θ → Act M → ℝ
abbrev Chance (S M A : Type*) := (n : ℕ) → S → (Fin n → Act M) → (Fin n → A) → Act M → A → ℝ

/-- Participation and reporting as a single probability on messages and refusal. -/
noncomputable def decision {Θ M A : Type*} [MeasurableSpace Θ] [MeasurableSpace M] [MeasurableSpace A]
    (st : AgentStrategy Θ M A) : Policy Θ M A := fun n t m a θ j =>
  j.elim (fun v => st.p n (hist t m a,θ) * ((st.σ n (hist t m a,θ)) {v}).toReal)
    (fun _ => 1-st.p n (hist t m a,θ))

/-- The allocation probabilities, with the outside option after refusal. -/
noncomputable def chance {S M A : Type*} [MeasurableSpace S] [MeasurableSpace M] [MeasurableSpace A]
    [DecidableEq A] (φ : DynMech S M A) (a0 : A) : Chance S M A := fun n s m a j v =>
  j.elim (fun m' => ((φ.κ n (s,publicHist m a,m')) {v}).toReal) (fun _ => if v = a0 then 1 else 0)

/-- Product of the agent's action probabilities along a history. -/
def agentMass {Θ M A : Type*} (P : Policy Θ M A) {T : ℕ} (t : Fin T → Θ) (m : Fin T → Act M)
    (a : Fin T → A) := ∏ i, P i.val (pre t i) (pre m i) (pre a i) (t i) (m i)

/-- Product of the designer's allocation probabilities along a history. -/
def chanceMass {S M A : Type*} (Q : Chance S M A) {T : ℕ} (s : S) (m : Fin T → Act M)
    (a : Fin T → A) := ∏ i, Q i.val s (pre m i) (pre a i) (m i) (a i)
end CalibMechDesign.PlayTable


