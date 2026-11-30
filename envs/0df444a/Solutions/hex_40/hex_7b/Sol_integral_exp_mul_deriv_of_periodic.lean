-- Prove2me | solution 1 for integral_exp_mul_deriv_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:40:42.679739+00:00
-- url     : https://prove2.me/submissions/b2ce9321-a023-4e4d-9fe4-e0b3c1b3aa27

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {F F' : ℝ → ℂ} (hF : ∀ θ, HasDerivAt F (F' θ) θ)
    (hF' : Continuous F') (hper : F (2 * π) = F 0) (n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * F' θ =
      n * I * ∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * F θ := by
  have hu : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => cexp (-(n * θ * I)))
      (cexp (-(n * θ * I)) * (-(n * I))) θ := by
    intro θ
    have := (((hasDerivAt_id θ).ofReal_comp).const_mul (n : ℂ)).mul_const I |>.neg |>.cexp
    simpa! only [Pi.neg_apply, id_eq, Complex.ofReal_one, mul_one] using this
  have hcu : Continuous fun θ : ℝ => cexp (-(n * θ * I)) * (-(n * I)) := by fun_prop
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun θ _ => hu θ) (fun θ _ => hF θ)
    (hcu.intervalIntegrable _ _) (hF'.intervalIntegrable _ _)]
  have h2 : cexp (-(n * ((2 * π : ℝ) : ℂ) * I)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I (-n)
    rw [← this]; congr 1; push_cast; ring
  rw [h2, hper]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, sub_self,
    zero_sub]
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  congr 1; funext θ; ring
