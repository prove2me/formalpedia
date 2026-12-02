-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.tendsto_fderiv_smoothUnitBallExtensionApprox_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:30.63627+00:00
-- url     : https://prove2.me/submissions/dbf06950-d4b5-438d-bc69-557bdf3fbc13

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_e9.hex_13.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_pos
import Theorems.hex_2b.hex_48.Thm_DeGiorgi_SmoothApproximationInternal_tendsto_unitBallApproxEps
import Theorems.hex_0b.hex_0a.Thm_DeGiorgi_SmoothApproximationInternal_fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell
import Theorems.hex_72.hex_fa.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_mem_innerCore
import Theorems.hex_61.hex_70.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_mem_shellCore
import Theorems.hex_f4.hex_26.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_zero_of_norm_ge
import Theorems.hex_da.hex_00.Thm_DeGiorgi_isOpen_unitBallOuterShell
import Theorems.hex_84.hex_8b.Thm_DeGiorgi_unitBallExtension_eq_shellFormula_of_mem_outerShell
import Theorems.hex_fc.hex_87.Thm_DeGiorgi_unitBallExtension_eq_zero_of_two_le_norm


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} {x : E}
    (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ ≠ 2) :
    Tendsto
      (fun n => fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
      atTop (nhds (fderiv ℝ (unitBallExtension (d := d) ψ) x)) := by
  have hε := tendsto_unitBallApproxEps
  by_cases hlt1 : ‖x‖ < 1
  · have hgap : 0 < 1 - ‖x‖ := by linarith
    have hev :
        ∀ᶠ n in atTop, unitBallApproxEps n < 1 - ‖x‖ := hε (Iio_mem_nhds hgap)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hxball : x ∈ Metric.ball (0 : E) (1 - unitBallApproxEps n) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hEq :
        smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ =ᶠ[𝓝 x]
          unitBallExtension (d := d) ψ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
      exact smoothUnitBallExtensionApprox_eq_of_mem_innerCore (d := d)
        (unitBallApproxEps_pos n) hy
    exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEq).symm
  · have hge1 : 1 ≤ ‖x‖ := by linarith
    by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := lt_of_le_of_ne hge1 hx1.symm
      let δ : ℝ := min (‖x‖ - 1) (2 - ‖x‖)
      have hδ : 0 < δ := by
        dsimp [δ]
        exact lt_min (by linarith) (by linarith)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < δ := hε (Iio_mem_nhds hδ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hxl : 1 + unitBallApproxEps n < ‖x‖ := by
        dsimp [δ] at hn
        have : unitBallApproxEps n < ‖x‖ - 1 := lt_of_lt_of_le hn (min_le_left _ _)
        linarith
      have hxr : ‖x‖ < 2 - unitBallApproxEps n := by
        dsimp [δ] at hn
        have : unitBallApproxEps n < 2 - ‖x‖ := lt_of_lt_of_le hn (min_le_right _ _)
        linarith
      have hxOuter : x ∈ unitBallOuterShell (d := d) := by constructor <;> linarith
      have hEq :
          smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ =ᶠ[𝓝 x]
            unitBallExtension (d := d) ψ := by
        have hLeft :
            {y : E | 1 + unitBallApproxEps n < ‖y‖} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hxl
        have hRight :
            {y : E | ‖y‖ < 2 - unitBallApproxEps n} ∈ 𝓝 x :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hxr
        filter_upwards [hLeft, hRight] with y hyL hyR
        exact smoothUnitBallExtensionApprox_eq_of_mem_shellCore (d := d)
          (unitBallApproxEps_pos n) hyL hyR
      have hShell :
          fderiv ℝ (unitBallExtension (d := d) ψ) x =
            fderiv ℝ (unitBallShellFormula (d := d) ψ) x :=
        fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hxOuter
      rw [hShell]
      have hEqShell :
          smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ =ᶠ[𝓝 x]
            unitBallShellFormula (d := d) ψ := by
        filter_upwards [hEq, isOpen_unitBallOuterShell (d := d) |>.mem_nhds hxOuter] with y hyEq hyOuter
        simpa [unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hyOuter] using hyEq
      exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEqShell).symm
    · have hge2 : 2 ≤ ‖x‖ := by linarith
      have hgt2 : 2 < ‖x‖ := lt_of_le_of_ne hge2 hx2.symm
      have hgap : 0 < ‖x‖ - 2 := by linarith
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < ‖x‖ - 2 := hε (Iio_mem_nhds hgap)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hxgt : 2 + unitBallApproxEps n < ‖x‖ := by linarith
      have hZeroEq :
          smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ =ᶠ[𝓝 x]
            unitBallExtension (d := d) ψ := by
        have hNhds :
            {y : E | 2 + unitBallApproxEps n < ‖y‖} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hxgt
        filter_upwards [hNhds] with y hy
        have hy1 : smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ y = 0 := by
          exact smoothUnitBallExtensionApprox_eq_zero_of_norm_ge (d := d)
            (unitBallApproxEps_pos n) (le_of_lt hy)
        have hy2 : unitBallExtension (d := d) ψ y = 0 := by
          have hy2' : 2 ≤ ‖y‖ := by
            have hεpos : 0 < unitBallApproxEps n := unitBallApproxEps_pos n
            linarith
          exact unitBallExtension_eq_zero_of_two_le_norm (d := d) hy2'
        simp [hy1, hy2]
      exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hZeroEq).symm
end DeGiorgi.SmoothApproximationInternal
