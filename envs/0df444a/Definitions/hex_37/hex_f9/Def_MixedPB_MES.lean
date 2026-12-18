-- Prove2me | Definitions.hex_37.hex_f9.Def_MixedPB_MES
-- name    : MixedPB_MES
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:45.831732+00:00
-- url     : https://prove2.me/theorems/37f918d8-32cb-54ac-a0e1-ce5c336f7a94
-- title:
--   Method of Equal Shares from arbitrary initial budgets
-- statement:
--   MES states, least affordability rates, all minimum-rate tie-breakings, budget updates, and terminal outcomes, for cost or common positive additive satisfaction.
-- source:
--   arXiv:2606.23320v2, Method of Equal Shares, PDF p. 4

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

noncomputable section

namespace MixedPB

open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- A common positive satisfaction value for supporters of each project.  Satisfaction is
zero off the approval set.  Cost satisfaction is obtained with `μ p = c(p)`. -/
def PositiveSatisfaction (_I : Instance n P) (μ : P → ℝ) : Prop :=
  ∀ p, 0 < μ p

def voterSatisfaction (I : Instance n P) (μ : P → ℝ) (i : Fin n) (S : Finset P) : ℝ :=
  ∑ p ∈ S, if p ∈ I.approvals i then μ p else 0

structure MESState (n : ℕ) (P : Type*) where
  chosen : Finset P
  remaining : Fin n → ℝ

def MESBudgetNonnegative (s : MESState n P) : Prop := ∀ i, 0 ≤ s.remaining i

def SupporterFunds (I : Instance n P) (s : MESState n P) (p : P) : ℝ :=
  ∑ i ∈ supporters I p, s.remaining i

def MESRate (I : Instance n P) (μ : P → ℝ) (s : MESState n P)
    (p : P) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p) = I.cost p

def IsLeastMESRate (I : Instance n P) (μ : P → ℝ) (s : MESState n P)
    (p : P) (ρ : ℝ) : Prop :=
  MESRate I μ s p ρ ∧ ∀ q, MESRate I μ s p q → ρ ≤ q

def MESPurchasable (I : Instance n P) (s : MESState n P) (p : P) : Prop :=
  p ∉ s.chosen ∧ I.cost p ≤ SupporterFunds I s p

def MESSelects (I : Instance n P) (μ : P → ℝ) (s : MESState n P)
    (p : P) (ρ : ℝ) : Prop :=
  MESPurchasable I s p ∧ IsLeastMESRate I μ s p ρ ∧
    ∀ q σ, MESPurchasable I s q → IsLeastMESRate I μ s q σ → ρ ≤ σ

def MESSelectsLarge (I : Instance n P) (μ : P → ℝ) (s : MESState n P)
    (p : P) (ρ : ℝ) : Prop :=
  MESSelects I μ s p ρ ∧
    ∀ q σ, MESPurchasable I s q → IsLeastMESRate I μ s q σ →
      ρ = σ → I.cost q ≤ I.cost p

def mesNext (I : Instance n P) (μ : P → ℝ) (s : MESState n P)
    (p : P) (ρ : ℝ) : MESState n P where
  chosen := insert p s.chosen
  remaining := fun i =>
    if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * μ p)
    else s.remaining i

/-- All MES tie-breakings are retained: a step may select any project attaining the
minimum price `ρ`. -/
inductive MESRun (I : Instance n P) (μ : P → ℝ) : MESState n P → MESState n P → Prop
  | refl (s : MESState n P) : MESRun I μ s s
  | step (s t u : MESState n P) (p : P) (ρ : ℝ)
      (hselect : MESSelects I μ s p ρ)
      (ht : t = mesNext I μ s p ρ)
      (hrest : MESRun I μ t u) : MESRun I μ s u

def MESTerminal (I : Instance n P) (s : MESState n P) : Prop :=
  ∀ p, p ∉ s.chosen → SupporterFunds I s p < I.cost p

/-- A terminal outcome of an arbitrary MES run from `P₀` and initial budgets `b`. -/
def IsMESOutcome (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P)
    (b : Fin n → ℝ) (Pstar : Finset P) : Prop :=
  ∃ s : MESState n P,
    MESRun I μ ⟨P₀, b⟩ s ∧ MESTerminal I s ∧ s.chosen = Pstar

def IsCostMESOutcome (I : Instance n P) (P₀ : Finset P)
    (b : Fin n → ℝ) (Pstar : Finset P) : Prop :=
  IsMESOutcome I I.cost P₀ b Pstar

inductive LargeTieMESRun (I : Instance n P) (μ : P → ℝ) :
    MESState n P → MESState n P → Prop
  | refl (s : MESState n P) : LargeTieMESRun I μ s s
  | step (s t u : MESState n P) (p : P) (ρ : ℝ)
      (hselect : MESSelectsLarge I μ s p ρ)
      (ht : t = mesNext I μ s p ρ)
      (hrest : LargeTieMESRun I μ t u) : LargeTieMESRun I μ s u

def IsLargeTieMESOutcome (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P)
    (b : Fin n → ℝ) (Pstar : Finset P) : Prop :=
  ∃ s : MESState n P,
    LargeTieMESRun I μ ⟨P₀, b⟩ s ∧ MESTerminal I s ∧ s.chosen = Pstar

abbrev MES := @IsMESOutcome

end MixedPB


