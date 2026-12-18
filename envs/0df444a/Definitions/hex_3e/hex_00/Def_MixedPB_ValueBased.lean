-- Prove2me | Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
-- name    : MixedPB_ValueBased
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:39.167772+00:00
-- url     : https://prove2.me/theorems/3e005bee-f901-571a-917c-c26078963aa5
-- title:
--   Value-Based threshold and payments
-- statement:
--   The maximum eligible threshold value (zero if none) and Value-Based payments for cost or positive common additive satisfaction.
-- source:
--   arXiv:2606.23320v2, Method 4, PDFs 8-9

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

noncomputable section

namespace MixedPB

open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

def projectValue (I : Instance n P) (μ : P → ℝ) (p : P) : ℝ :=
  (supporters I p).card * μ p / I.cost p

def upperContour (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P) (p : P) : Finset P :=
  P₀.filter fun q => projectValue I μ p ≤ projectValue I μ q

def ThresholdEligible (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ)
    (P₀ : Finset P) (p : P) : Prop :=
  p ∉ P₀ ∧ costSet I (upperContour I μ P₀ p) + I.cost p ≤ B_MES

/-- `v*` is the maximum eligible value, or zero when there is no eligible project. -/
def IsThresholdValue (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ)
    (P₀ : Finset P) (vstar : ℝ) : Prop :=
  (¬ ∃ p, ThresholdEligible I μ B_MES P₀ p) ∧ vstar = 0 ∨
    (∃ p, ThresholdEligible I μ B_MES P₀ p ∧ projectValue I μ p = vstar) ∧
      ∀ q, ThresholdEligible I μ B_MES P₀ q → projectValue I μ q ≤ vstar

def valueBasedPayment (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P)
    (vstar : ℝ) (i : Fin n) : ℝ :=
  ∑ p ∈ P₀ ∩ I.approvals i, μ p / max (projectValue I μ p) vstar

def IsValueBasedPayment (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ)
    (P₀ : Finset P) (π : Fin n → ℝ) (vstar : ℝ) : Prop :=
  PositiveSatisfaction I μ ∧ IsThresholdValue I μ B_MES P₀ vstar ∧
    π = valueBasedPayment I μ P₀ vstar

abbrev ValueBased := @IsValueBasedPayment

end MixedPB


