-- Prove2me | Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
-- name    : MixedPB_NullMESStyle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:23.244239+00:00
-- url     : https://prove2.me/theorems/a08ece2c-671e-5bda-83dd-e1263f9103bd
-- title:
--   Null and MES-Style pre-allocation
-- statement:
--   Methods 1-2, including every order of the pre-selected projects and discarded unfunded remainders.
-- source:
--   arXiv:2606.23320v2, Methods 1-2, PDF p. 7

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

inductive NullMESStyle
  | null
  | mesStyle
  deriving DecidableEq

def IsNullPayment (π : Fin n → ℝ) : Prop := ∀ i, π i = 0

structure MESStyleState (n : ℕ) (P : Type*) where
  processed : Finset P
  remaining : Fin n → ℝ
  paid : Fin n → ℝ

def mesStyleStart (B_MES : ℝ) : MESStyleState n P where
  processed := ∅
  remaining := fun _ => B_MES / (n : ℝ)
  paid := fun _ => 0

/-- One MES-Style pre-allocation step.  If supporters cannot fund the project, each
spends all remaining budget and the unfunded remainder is discarded. -/
def MESStyleStep (I : Instance n P) (p : P)
    (s t : MESStyleState n P) : Prop :=
  p ∉ s.processed ∧ t.processed = insert p s.processed ∧
    ((I.cost p ≤ ∑ i ∈ supporters I p, s.remaining i ∧
        ∃ ρ, MESRate I I.cost ⟨s.processed, s.remaining⟩ p ρ ∧
          t.remaining = (fun i => if i ∈ supporters I p then
            s.remaining i - min (s.remaining i) (ρ * I.cost p) else s.remaining i) ∧
          t.paid = (fun i => if i ∈ supporters I p then
            s.paid i + min (s.remaining i) (ρ * I.cost p) else s.paid i)) ∨
      (∑ i ∈ supporters I p, s.remaining i < I.cost p ∧
          t.remaining = (fun i => if i ∈ supporters I p then 0 else s.remaining i) ∧
          t.paid = (fun i => if i ∈ supporters I p then s.paid i + s.remaining i else s.paid i)))

inductive MESStyleRun (I : Instance n P) :
    MESStyleState n P → MESStyleState n P → Prop
  | refl (s : MESStyleState n P) : MESStyleRun I s s
  | step (s t u : MESStyleState n P) (p : P)
      (h : MESStyleStep I p s t) (hrest : MESStyleRun I t u) : MESStyleRun I s u

/-- Method 2, for every order of `P₀`. -/
def IsMESStylePayment (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P)
    (π : Fin n → ℝ) : Prop :=
  ∃ s, MESStyleRun I (mesStyleStart B_MES) s ∧ s.processed = P₀ ∧ s.paid = π

end MixedPB


