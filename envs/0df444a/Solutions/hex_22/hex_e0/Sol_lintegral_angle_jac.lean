-- Prove2me | solution 1 for lintegral_angle_jac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:27.292653+00:00
-- url     : https://prove2.me/submissions/94f0a83f-9088-4836-a733-b2f891226ff5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a4.hex_f1.Thm_continuous_jac
public import Theorems.hex_91.hex_b4.Thm_jac_nonneg


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * ENNReal.ofReal (‖deriv G (r * exp (θ * I))‖ ^ 2) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), jac G r θ) := by
  have hc := continuous_jac hG hr
  have hper : Function.Periodic (jac G r) (2 * π) := by
    intro θ
    simp only [jac]
    congr 3
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (2 : ℂ), ← mul_assoc (2 : ℂ),
      Complex.exp_two_pi_mul_I, mul_one]
  have h1 : ∀ θ : ℝ, ENNReal.ofReal r * ENNReal.ofReal (‖deriv G (r * exp (θ * I))‖ ^ 2) =
      ENNReal.ofReal (jac G r θ) := fun θ => by
    rw [← ENNReal.ofReal_mul hr.1]; rfl
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self)
    (Eventually.of_forall fun θ => jac_nonneg hr.1 θ)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this
