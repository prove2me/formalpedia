-- Prove2me | solution 1 for sqrt_log_card_le_sqrtEntropy_of_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:30.954439+00:00
-- url     : https://prove2.me/submissions/65ac4c2d-5712-4e19-9596-b3224a9224c3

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
theorem _root_.solution {eps : ℝ} {s : Set A} {n : ℕ}
    (heps : 0 < eps) (hs : TotallyBounded s)
    (hle : (n : WithTop ℕ) ≤ coveringNumber eps s) :
    Real.sqrt (Real.log n) ≤ sqrtEntropy eps s := by
  have hfin : coveringNumber eps s < ⊤ := coveringNumber_lt_top_of_totallyBounded heps hs
  have hne : coveringNumber eps s ≠ ⊤ := ne_top_of_lt hfin
  -- Get the natural number value of coveringNumber
  let m := (coveringNumber eps s).untop hne
  have hm : coveringNumber eps s = m := (WithTop.coe_untop _ hne).symm
  -- From hle and hm: n ≤ m
  rw [hm] at hle
  have hnm : n ≤ m := WithTop.coe_le_coe.mp hle
  -- sqrtEntropy eps s = √(metricEntropy eps s)
  unfold sqrtEntropy metricEntropy
  split
  · -- Case: coveringNumber = ⊤ (contradicts hfin)
    rename_i h; rw [h] at hfin; exact absurd rfl (ne_of_lt hfin)
  · -- Case: coveringNumber = some m'
    rename_i m' hm'
    -- From hm and hm': m = m'
    have hmm' : m = m' := by
      have h1 : (↑m : WithTop ℕ) = coveringNumber eps s := hm.symm
      have h2 : coveringNumber eps s = ↑m' := hm'
      have : (↑m : WithTop ℕ) = ↑m' := h1.trans h2
      exact WithTop.coe_injective this
    subst hmm'
    -- Need: √(log n) ≤ √(metricEntropyOfNat m)
    apply Real.sqrt_le_sqrt
    -- Need: log n ≤ metricEntropyOfNat m
    unfold metricEntropyOfNat
    split_ifs with h1
    · -- Case m ≤ 1: metricEntropyOfNat = 0
      -- n ≤ m ≤ 1, so log n ≤ 0
      have hn_le : n ≤ 1 := le_trans hnm h1
      interval_cases n
      · simp
      · simp
    · -- Case m > 1: metricEntropyOfNat = log m
      push Not at h1
      by_cases hn1 : n ≤ 1
      · -- n ≤ 1: log n ≤ 0 ≤ log m
        have hlog_n : Real.log n ≤ 0 := by
          interval_cases n
          · simp
          · simp
        have hlog_m : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ m))
        linarith
      · -- n > 1: use log monotonicity
        push Not at hn1
        apply Real.log_le_log
        · exact Nat.cast_pos.mpr (by omega : 0 < n)
        · exact Nat.cast_le.mpr hnm
