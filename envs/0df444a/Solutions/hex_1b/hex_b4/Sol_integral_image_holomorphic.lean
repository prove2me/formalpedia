-- Prove2me | solution 1 for integral_image_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:44.838139+00:00
-- url     : https://prove2.me/submissions/91d40166-ee40-4e59-9731-2ae2f361134b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {s : Set ℂ} (hs : IsOpen s) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G s) (hinj : InjOn G s) (h : ℂ → ℝ) :
    ∫ z in G '' s, h z = ∫ η in s, ‖deriv G η‖ ^ 2 * h (G η) := by
  have hf' : ∀ z ∈ s, HasFDerivWithinAt G
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv G z)).restrictScalars ℝ) s z :=
    fun z hz => ((hG.differentiableAt (hs.mem_nhds hz)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs.measurableSet hf' hinj h]
  refine setIntegral_congr_fun hs.measurableSet fun z _ => ?_
  simp only [smul_eq_mul]
  congr 1
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars]
  simp [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
