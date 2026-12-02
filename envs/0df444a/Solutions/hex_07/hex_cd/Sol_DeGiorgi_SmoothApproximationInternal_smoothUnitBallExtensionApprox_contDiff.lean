-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:17:12.758829+00:00
-- url     : https://prove2.me/submissions/9b56050f-bb4b-4299-a55e-32ed2bbdf521

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_83.hex_58.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_eq_zero_of_mem_ball
import Theorems.hex_cf.hex_93.Thm_DeGiorgi_SmoothApproximationInternal_contDiff_sphereOneBlend
import Theorems.hex_73.hex_da.Thm_DeGiorgi_SmoothApproximationInternal_contDiff_sphereTwoBlend
import Theorems.hex_0f.hex_71.Thm_DeGiorgi_SmoothApproximationInternal_contDiffAt_unitBallShellFormula
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub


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
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothUnitBallExtensionApprox (d := d) ε ψ) := by
  let β1 := sphereOneBlend (d := d) ε
  let β2 := sphereTwoBlend (d := d) ε
  have hβ1 : ContDiff ℝ (⊤ : ℕ∞) β1 := contDiff_sphereOneBlend (d := d) hε hε1
  have hβ2 : ContDiff ℝ (⊤ : ℕ∞) β2 := contDiff_sphereTwoBlend (d := d) hε (by linarith)
  have hsmooth1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => (1 - β1 x) * ψ x) :=
    (contDiff_const.sub hβ1).mul hψ
  have hsmooth2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x => β1 x * β2 x * unitBallShellFormula (d := d) ψ x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : E) (1 - ε)
    · have hβ1_zero :
          β1 =ᶠ[𝓝 x] fun _ : E => (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        simp [β1, sphereOneBlend_eq_zero_of_mem_ball (d := d) hε hy]
      have hzero :
          (fun y => β1 y * β2 y * unitBallShellFormula (d := d) ψ y)
            =ᶠ[𝓝 x] fun _ : E => (0 : ℝ) := by
        filter_upwards [hβ1_zero] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · have hxnorm : 1 - ε ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact le_of_not_gt hx
      have hx0 : x ≠ (0 : E) := by
        intro hx0
        simp [hx0] at hxnorm
        linarith [hε1]
      exact ((hβ1.mul hβ2).contDiffAt.mul
        (contDiffAt_unitBallShellFormula (d := d) hψ hx0))
  unfold smoothUnitBallExtensionApprox
  exact hsmooth1.add hsmooth2
end DeGiorgi.SmoothApproximationInternal
