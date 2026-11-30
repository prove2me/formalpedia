-- Prove2me | solution 1 for exists_scaled_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:50.928124+00:00
-- url     : https://prove2.me/submissions/4af1ec5a-9a92-43b8-af96-b756af8ef05f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_74.hex_71.Thm_exists_scaled_ball_subset
public import Theorems.hex_80.hex_f2.Thm_image_mul_ofReal_ball
public import Theorems.hex_56.hex_aa.Thm_image_mul_ofReal_closedBall
public import Theorems.hex_0b.hex_3e.Thm_image_mul_ofReal_sphere


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hDU : closedBall (0 : ℂ) r ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U) :
    ∃ R0 > 1, ball (0 : ℂ) (r * R0) ⊆ U ∧
      DifferentiableOn ℂ (fun η => F (r * η)) (ball 0 R0) ∧
      InjOn (fun η => F (r * η)) (ball 0 R0) ∧
      (fun η => F (r * η)) '' ball 0 1 = F '' ball 0 r ∧
      (fun η => F (r * η)) '' closedBall 0 1 = F '' closedBall 0 r ∧
      (fun η => F (r * η)) '' sphere 0 1 = F '' sphere 0 r := by
  obtain ⟨R0, hR0, hsub⟩ := exists_scaled_ball_subset hU hr hDU
  have himg : ∀ A : Set ℂ, (fun η => F (r * η)) '' A =
      F '' ((fun η : ℂ => (r : ℂ) * η) '' A) := fun A => (image_image F _ A).symm
  have hmaps : MapsTo (fun η : ℂ => (r : ℂ) * η) (ball 0 R0) U := by
    intro η hη
    apply hsub
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hη) hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨R0, hR0, hsub, hF.comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn) hmaps,
    fun a ha b hb hab => mul_left_cancel₀ hr0 (hinj (hmaps ha) (hmaps hb) hab), ?_, ?_, ?_⟩
  · rw [himg, image_mul_ofReal_ball hr]
  · rw [himg, image_mul_ofReal_closedBall hr]
  · rw [himg, image_mul_ofReal_sphere hr]
