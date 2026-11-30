-- Prove2me | solution 1 for metricEntropyOfNat_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:54:20.667256+00:00
-- url     : https://prove2.me/submissions/20860773-f369-4e39-8f05-8cf2d7fed7e5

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
theorem _root_.solution {n m : ℕ} (h : n ≤ m) : metricEntropyOfNat n ≤ metricEntropyOfNat m := by
  unfold metricEntropyOfNat
  split_ifs with hn hm hm
  · exact le_rfl
  · push Not at hm
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_of_lt hm))
  · push Not at hn
    omega
  · push Not at hn
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < n)) (Nat.cast_le.mpr h)
