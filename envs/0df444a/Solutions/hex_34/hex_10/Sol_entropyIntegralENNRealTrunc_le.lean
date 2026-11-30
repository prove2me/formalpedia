-- Prove2me | solution 1 for entropyIntegralENNRealTrunc_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:54:55.619101+00:00
-- url     : https://prove2.me/submissions/4ca94ee2-f3df-4f1b-a3fb-3802aebb26c2

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} {D : ℝ} (hD : 0 < D) (K : ℕ) :
    entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D ≤ entropyIntegralENNReal s D := by
  unfold entropyIntegralENNRealTrunc entropyIntegralENNReal
  apply lintegral_mono'
  · apply Measure.restrict_mono
    · intro x hx
      exact ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2⟩
    · exact le_rfl
  · exact fun _ => le_rfl
