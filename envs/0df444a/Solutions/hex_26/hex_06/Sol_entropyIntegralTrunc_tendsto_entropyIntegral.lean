-- Prove2me | solution 1 for entropyIntegralTrunc_tendsto_entropyIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:15.711738+00:00
-- url     : https://prove2.me/submissions/4fc78025-cdee-4bdf-bc50-4b18b20352bc

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_46.hex_2d.Thm_entropyIntegralENNRealTrunc_mono_K
import Theorems.hex_34.hex_10.Thm_entropyIntegralENNRealTrunc_le
import Theorems.hex_9d.hex_39.Thm_iSup_entropyIntegralENNRealTrunc_eq

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} {D : ℝ}
    (hD : 0 < D)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤) :
    Filter.Tendsto (fun K : ℕ => entropyIntegralTrunc s (D * 2^(-(K:ℤ))) D)
      Filter.atTop (nhds (entropyIntegral s D)) := by
  unfold entropyIntegralTrunc entropyIntegral
  have h_ennreal_mono : Monotone (fun K : ℕ => entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D) :=
    entropyIntegralENNRealTrunc_mono_K hD
  have h_tendsto_ennreal : Filter.Tendsto
      (fun K : ℕ => entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D)
      Filter.atTop (nhds (entropyIntegralENNReal s D)) := by
    rw [← iSup_entropyIntegralENNRealTrunc_eq hD]
    exact tendsto_atTop_iSup h_ennreal_mono
  -- Each truncated integral is bounded by the full integral, hence finite
  have h_trunc_finite : ∀ K : ℕ, entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D ≠ ⊤ := by
    intro K
    exact ne_top_of_le_ne_top hfinite (entropyIntegralENNRealTrunc_le hD K)
  rw [ENNReal.tendsto_toReal_iff h_trunc_finite hfinite]
  exact h_tendsto_ennreal
