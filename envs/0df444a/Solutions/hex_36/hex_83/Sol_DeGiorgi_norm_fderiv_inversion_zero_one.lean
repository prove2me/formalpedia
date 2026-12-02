-- Prove2me | solution 1 for DeGiorgi.norm_fderiv_inversion_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:05:08.006348+00:00
-- url     : https://prove2.me/submissions/4fdb49b0-0022-4b74-96df-d35686e3873c

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {x : E} (hx : x ≠ (0 : E)) :
    ‖fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x‖ ≤ (1 / ‖x‖) ^ 2 := by
  have hfd :
      HasFDerivAt (EuclideanGeometry.inversion (0 : E) 1)
        (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)) x := by
    simpa using
      (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx)
  have hreflect :
      ‖((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_le_iff
      (f := ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)) (M := 1) (by positivity)).2 ?_
    intro y
    simp [((ℝ ∙ x)ᗮ).reflection.norm_map y]
  calc
    ‖fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x‖
        = ‖(((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E))‖ := by
            rw [hfd.fderiv]
    _ = |(1 / dist x (0 : E)) ^ 2| * ‖((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |(1 / dist x (0 : E)) ^ 2| * 1 := by
          gcongr
    _ = (1 / ‖x‖) ^ 2 := by
          rw [abs_of_nonneg]
          · simp [dist_zero_right]
          · positivity
end DeGiorgi
