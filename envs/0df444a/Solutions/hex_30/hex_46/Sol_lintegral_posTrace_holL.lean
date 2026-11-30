-- Prove2me | solution 1 for lintegral_posTrace_holL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:30:06.21104+00:00
-- url     : https://prove2.me/submissions/8dd818c1-9531-4a28-a83c-e89b90b27c12

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_cb.hex_65.Thm_volume_image_ball_eq
public import Theorems.hex_4e.hex_22.Thm_lintegral_ball_polar
public import Theorems.hex_22.hex_e0.Thm_lintegral_angle_jac
public import Theorems.hex_04.hex_ea.Thm_posTrace_holL

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) {b : ℝ} (hb1 : b < 1) :
    ∫⁻ r in Icc 0 b, posTrace (holL G k r) = ENNReal.ofReal (k ^ 2 / 2) * volume (G '' ball 0 b) := by
  have hsub : Icc 0 b ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right hb1
  rw [setLIntegral_congr_fun measurableSet_Icc (fun r hr => posTrace_holL k hG (hsub hr)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, volume_image_ball_eq hG hinj hb1.le,
    lintegral_ball_polar _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Icc.symm]
  congr 1
  refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
  exact (lintegral_angle_jac hG ⟨hr.1.le, hr.2.trans hb1⟩).symm
