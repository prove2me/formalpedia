-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.derivativeZeroPlusMatchesSecant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:08.362353+00:00
-- url     : https://prove2.me/submissions/2b9dcc0f-6010-4081-bd45-eb93cca8167f

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_71.hex_3d.Thm_Noba2018_Periodic_originSlopeFromLocalMonotonicity
import Mathlib.Analysis.Convex.Slope

open Set Filter AvramDividend.Classical Renaud2019.Parisian
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ)
    (hC : ContinuousOn W (Ici 0))
    (hD : ∀ x > 0, DifferentiableAt ℝ W x)
    (hCv : ConvexOn ℝ (Ioi 0) (deriv W))
    (hGreat : IsGreatest (classicalMinimisers W) (classicalBarrier W))
    (hStrict : StrictMonoOn (deriv W) (Ioi (classicalBarrier W))) :
    derivZeroPlus W = Noba2018.Periodic.rightSlopeZero W := by
  let c := classicalBarrier W
  have hc : 0 ≤ c := hGreat.1.1
  rcases hc.eq_or_lt with hzero | hc'
  · obtain hz : c = 0 := hzero.symm
    apply Noba2018.Periodic.originSlopeFromLocalMonotonicity W 1 zero_lt_one hC hD
    left
    exact hStrict.monotoneOn.mono (show Ioo (0 : ℝ) 1 ⊆ Ioi c by rw [hz]; exact Ioo_subset_Ioi_self)
  · apply Noba2018.Periodic.originSlopeFromLocalMonotonicity W c hc' hC hD
    right
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy'
    · exact le_rfl
    · have hlim := hGreat.1.2 y hy.1.le
      have hypos : 0 < y := hy.1
      have hcpos : 0 < classicalBarrier W := hc'
      rw [scaleDeriv, scaleDeriv, if_neg hcpos.ne', if_neg hypos.ne'] at hlim
      have hcy : deriv W c ≤ deriv W y := EReal.coe_le_coe_iff.mp hlim
      have hSlope := hCv.slope_mono_adjacent (x := x) (y := y) (z := c) hx.1 hc' hxy' hy.2
      have hUpper : (deriv W c-deriv W y)/(c-y) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcy) (sub_pos.mpr hy.2).le
      exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr hxy')).mp (hSlope.trans hUpper))
