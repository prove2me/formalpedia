-- Prove2me | solution 1 for DeGiorgi.lintegral_outerShell_comp_inversion_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:07:06.696906+00:00
-- url     : https://prove2.me/submissions/76bbe218-5ab1-4f78-97dc-a2d36961eff5

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_11.hex_c6.Thm_DeGiorgi_measurableSet_unitBallInnerShell
import Theorems.hex_41.hex_b6.Thm_DeGiorgi_inversion_image_unitBallInnerShell
import Theorems.hex_cd.hex_26.Thm_DeGiorgi_injOn_inversion_unitBallInnerShell
import Theorems.hex_e6.hex_e8.Thm_DeGiorgi_hasFDerivWithinAt_inversion_unitBallInnerShell
import Theorems.hex_64.hex_ce.Thm_DeGiorgi_abs_det_fderiv_inversion_zero_one_le_of_mem_innerShell

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    (Φ : E → ℝ≥0∞) :
    ∫⁻ y in unitBallOuterShell (d := d),
        Φ (EuclideanGeometry.inversion (0 : E) 1 y) ∂volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
        ∫⁻ x in unitBallInnerShell (d := d), Φ x ∂volume := by
  let inv : E → E := EuclideanGeometry.inversion (0 : E) 1
  let f' : E → E →L[ℝ] E := fun x =>
    (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E))
  have himage :
      inv '' unitBallInnerShell (d := d) = unitBallOuterShell (d := d) :=
    inversion_image_unitBallInnerShell (d := d)
  have hcov :=
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := volume) (s := unitBallInnerShell (d := d)) (f := inv) (f' := f')
      measurableSet_unitBallInnerShell
      (fun x hx => by
        simpa [inv, f'] using hasFDerivWithinAt_inversion_unitBallInnerShell (d := d) hx)
      injOn_inversion_unitBallInnerShell
      (fun y => Φ (inv y))
  rw [himage] at hcov
  calc
    ∫⁻ y in unitBallOuterShell (d := d), Φ (EuclideanGeometry.inversion (0 : E) 1 y) ∂volume
        = ∫⁻ x in unitBallInnerShell (d := d), ENNReal.ofReal |(f' x).det| * Φ (inv (inv x))
            ∂volume := by
              simpa [inv] using hcov
    _ ≤ ∫⁻ x in unitBallInnerShell (d := d),
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * Φ (inv (inv x)) ∂volume := by
            refine lintegral_mono_ae ?_
            rw [ae_restrict_iff' measurableSet_unitBallInnerShell]
            refine Filter.Eventually.of_forall ?_
            intro x hx
            have hweight :
                ENNReal.ofReal |(f' x).det| ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) := by
              have hx0 : x ≠ (0 : E) := by
                intro hx0
                have : 0 < ‖x‖ := by
                  rcases hx with ⟨h1, _h2⟩
                  linarith
                simp [hx0] at this
              have hfderiv : f' x = fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x := by
                have hfdx :
                    HasFDerivAt (EuclideanGeometry.inversion (0 : E) 1) (f' x) x := by
                  simpa [f'] using
                    (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx0)
                exact hfdx.fderiv.symm
              exact ENNReal.ofReal_le_ofReal
                (by simpa [hfderiv] using
                  abs_det_fderiv_inversion_zero_one_le_of_mem_innerShell (d := d) hx)
            exact mul_le_mul' hweight le_rfl
    _ = ∫⁻ x in unitBallInnerShell (d := d),
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * Φ x ∂volume := by
            congr with x
            simp [inv, EuclideanGeometry.inversion_inversion, (by norm_num : (1 : ℝ) ≠ 0)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ∫⁻ x in unitBallInnerShell (d := d), Φ x ∂volume := by
            rw [lintegral_const_mul']
            simp
end DeGiorgi
