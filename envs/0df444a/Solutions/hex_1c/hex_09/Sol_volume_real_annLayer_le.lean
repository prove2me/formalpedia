-- Prove2me | solution 1 for volume_real_annLayer_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:07.782029+00:00
-- url     : https://prove2.me/submissions/a80424ce-8359-4c5d-84d2-890add87f25e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_18.hex_6c.Thm_volume_real_closedBall_zero
public import Theorems.hex_9f.hex_e9.Thm_volume_real_ball_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    volume.real (annLayer t) ≤ 2 * π * t := by
  set s := √(1 - 2 * t)
  have hsub : annLayer t ⊆ closedBall 0 1 \ ball 0 s := by
    rintro z ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg z]
    · rw [mem_ball_zero_iff, not_lt]
      calc s ≤ √(‖z‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = ‖z‖ := Real.sqrt_sq (norm_nonneg _)
  have hs1 : ball (0 : ℂ) s ⊆ closedBall 0 1 := by
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  calc volume.real (annLayer t) ≤ volume.real (closedBall (0 : ℂ) 1 \ ball 0 s) :=
        measureReal_mono hsub (measure_ne_top_of_subset diff_subset measure_closedBall_lt_top.ne)
    _ = volume.real (closedBall (0 : ℂ) 1) - volume.real (ball (0 : ℂ) s) :=
        measureReal_diff hs1 measurableSet_ball measure_closedBall_lt_top.ne
    _ = 2 * π * t := by
        rw [volume_real_closedBall_zero zero_le_one, volume_real_ball_zero (Real.sqrt_nonneg _),
          Real.sq_sqrt (by linarith)]
        ring
