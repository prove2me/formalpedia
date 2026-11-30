-- Prove2me | solution 1 for metricEntropyOfNat_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:54.50765+00:00
-- url     : https://prove2.me/submissions/748d622f-3bca-42e5-915c-bad5db7068c8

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
theorem _root_.solution (n : ℕ) : 0 ≤ metricEntropyOfNat n := by
  unfold metricEntropyOfNat
  split_ifs with hn
  · exact le_rfl
  · push Not at hn
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_of_lt hn))
