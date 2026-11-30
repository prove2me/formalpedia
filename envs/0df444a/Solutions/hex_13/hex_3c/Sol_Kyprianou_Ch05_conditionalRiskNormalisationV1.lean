-- Prove2me | solution 1 for Kyprianou.Ch05.conditionalRiskNormalisationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:22:37.980823+00:00
-- url     : https://prove2.me/submissions/5f4f3e0d-12ed-4bdf-b992-f699c6d2a540

import Mathlib
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Conditional risk law from unnormalised event masses. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal) (x : Real) (A B : Set Real)
    (K Ktotal : ENNReal)
    (hNumerator : P {omega : Omega |
      PassageFinite Y death x omega ∧
      passageOvershoot Y death x omega ∈ A ∧
      x - runningSupremumBefore Y
        (passageFiniteTime Y death x omega) omega ∈ B} = K)
    (hDenominator : P {omega : Omega |
      PassageFinite Y death x omega} = Ktotal) :
    conditionalRunningSupremumPair P Y death x A B =
      K.toReal / Ktotal.toReal := by
  unfold conditionalRunningSupremumPair
  rw [hNumerator, hDenominator]
