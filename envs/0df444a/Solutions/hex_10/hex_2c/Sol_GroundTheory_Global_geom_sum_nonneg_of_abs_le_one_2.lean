-- Prove2me | solution 2 for GroundTheory.Global.geom_sum_nonneg_of_abs_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:26:53.443855+00:00
-- url     : https://prove2.me/submissions/f984b204-84ab-41a7-925c-2d6aeea65e02

import Mathlib
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_55.hex_a8.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingDivisorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Complex Filter Topology
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem solution {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range n, x ^ j := by 
  by_cases h1 : x = 1
  · subst h1; simp
  · rw [geom_sum_eq h1]
    have hle : x ≤ 1 := (abs_le.mp hx).2
    have hlt : x < 1 := lt_of_le_of_ne hle h1
    have hpow : x ^ n ≤ 1 := by
      have h1' : |x ^ n| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg x) hx
      exact (abs_le.mp h1').2
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
