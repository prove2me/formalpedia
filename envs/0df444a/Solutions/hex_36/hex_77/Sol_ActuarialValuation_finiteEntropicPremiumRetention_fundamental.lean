-- Prove2me | solution 1 for ActuarialValuation.finiteEntropicPremiumRetention_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-09T15:33:38.585289+00:00
-- url     : https://prove2.me/submissions/58f89ef9-148f-41c8-a6a7-d3bd3f00d09e

import Mathlib
import Definitions.hex_35.hex_7e.Def_actuarial_finiteEntropicOptimalCost
import Definitions.hex_e3.hex_51.Def_actuarial_finiteEntropicRetentionCost
import Theorems.hex_c1.hex_5b.Thm_ActuarialValuation_finiteEntropicOptimalCost_le_action
import Theorems.hex_c6.hex_e4.Thm_ActuarialValuation_finiteEntropicOptimalCost_attained
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory
open ActuarialValuation

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A]
    [Nonempty A] (w z : Ω → ℝ)
    (reinsurancePremium : ℝ → ℝ)
    (retention : A → ℝ) (gamma : ℝ) :
    ((∀ a : A, finiteEntropicOptimalCost w z reinsurancePremium retention gamma ≤
      finiteEntropicRetentionCost w z reinsurancePremium gamma (retention a))
    ∧ (∃ a : A, finiteEntropicOptimalCost w z reinsurancePremium retention gamma =
      finiteEntropicRetentionCost w z reinsurancePremium gamma (retention a))) := by
  constructor
  · intro a
    exact finiteEntropicOptimalCost_le_action w z reinsurancePremium retention gamma a
  · exact finiteEntropicOptimalCost_attained w z reinsurancePremium retention gamma
