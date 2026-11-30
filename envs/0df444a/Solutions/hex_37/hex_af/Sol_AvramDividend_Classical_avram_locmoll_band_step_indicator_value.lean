-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_step_indicator_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:15:58.753009+00:00
-- url     : https://prove2.me/submissions/3280c45d-e337-4b0e-add7-2fc0e380cf7b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (v : ℕ → ℝ) (N : ℕ) (f : ℕ → ℝ) :
    let S : ℝ → ℝ := fun t => ∑ i ∈ Finset.range N,
      (Ioc (v i) (v (i+1))).indicator (fun _ => f i) t
    Measurable S ∧
      ∀ t i, i ∈ Finset.range N → t ∈ Ioc (v i) (v (i+1)) →
        (∀ j ∈ Finset.range N, t ∈ Ioc (v j) (v (j+1)) → j = i) → S t = f i := by 
  classical
  dsimp only
  constructor
  · exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ioc)
  · intro t i hi ht hu
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem ht _
    · intro j hj hji
      exact indicator_of_notMem (fun hjt => hji (hu j hj hjt)) _
    · exact fun hn => (hn hi).elim
