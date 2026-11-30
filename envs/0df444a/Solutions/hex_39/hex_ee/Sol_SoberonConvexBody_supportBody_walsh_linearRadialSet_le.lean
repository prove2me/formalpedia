-- Prove2me | solution 1 for SoberonConvexBody.supportBody_walsh_linearRadialSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:18:46.54153+00:00
-- url     : https://prove2.me/submissions/7f18c9f4-f739-4b0e-8691-bd87a6bf4d73

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Theorems.hex_0b.hex_dc.Thm_SoberonConvexBody_linearRadialSet_subset_closedBall_three_halves
import Theorems.hex_37.hex_1c.Thm_SoberonConvexBody_symmDiff_eq_sdiff_of_subset
import Theorems.hex_4a.hex_d2.Thm_SoberonConvexBody_supportBody_symmDiff_linearRadialSet_le
import Theorems.hex_82.hex_d8.Thm_SoberonConvexBody_abs_walsh_restrict_sub_le_symmDiff


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2)
    (hdelta : 2 * D * eps^2 < 1)
    (hinner : shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps)
    (houter : supportBody tau eps ⊆ linearRadialSet tau eps)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    |walsh (supportMeasure tau eps) c I -
      walsh (volume.restrict (linearRadialSet tau eps)) c I| ≤
      128 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by
  have hlin_ball := linearRadialSet_subset_closedBall_three_halves hM hbound heM
  have hballfin : volume (Metric.closedBall (0 : E4) (3 / 2)) ≠ ⊤ :=
    (isCompact_closedBall (0 : E4) (3 / 2)).measure_ne_top
  have hlinfin : volume (linearRadialSet tau eps) ≠ ⊤ :=
    measure_ne_top_of_subset hlin_ball hballfin
  have hsupfin : volume (supportBody tau eps) ≠ ⊤ :=
    measure_ne_top_of_subset houter hlinfin
  have hsymfin : volume (symmDiff (supportBody tau eps)
      (linearRadialSet tau eps)) ≠ ⊤ := by
    have hsub : symmDiff (supportBody tau eps) (linearRadialSet tau eps) ⊆
        linearRadialSet tau eps := by
      rw [symmDiff_comm, symmDiff_eq_sdiff_of_subset houter]
      exact sdiff_subset
    exact measure_ne_top_of_subset hsub hlinfin
  have hstable := abs_walsh_restrict_sub_le_symmDiff
    (A := supportBody tau eps) (B := linearRadialSet tau eps) c I
    hsupfin hlinfin hsymfin
  have hvol := supportBody_symmDiff_linearRadialSet_le
    hM hD hbound heM hdelta hinner houter
  unfold supportMeasure
  calc
    |walsh (volume.restrict (supportBody tau eps)) c I -
      walsh (volume.restrict (linearRadialSet tau eps)) c I|
        ≤ 16 * volume.real (symmDiff (supportBody tau eps)
            (linearRadialSet tau eps)) := hstable
    _ ≤ 16 *
        (8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2) :=
          mul_le_mul_of_nonneg_left hvol (by norm_num)
    _ = 128 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by ring
end SoberonConvexBody
