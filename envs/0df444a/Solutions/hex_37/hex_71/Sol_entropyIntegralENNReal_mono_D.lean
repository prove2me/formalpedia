-- Prove2me | solution 1 for entropyIntegralENNReal_mono_D
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:40.8038+00:00
-- url     : https://prove2.me/submissions/64e8484b-2c72-441a-b0c6-a414221b836f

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
theorem _root_.solution {s : Set A} {D₁ D₂ : ℝ}
    (hD : D₁ ≤ D₂) :
    entropyIntegralENNReal s D₁ ≤ entropyIntegralENNReal s D₂ := by
  unfold entropyIntegralENNReal
  apply lintegral_mono'
  · apply Measure.restrict_mono
    · intro x hx
      exact ⟨hx.1, le_trans hx.2 hD⟩
    · exact le_rfl
  · exact fun _ => le_rfl
