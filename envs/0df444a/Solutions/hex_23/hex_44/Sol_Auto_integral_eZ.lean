-- Prove2me | solution 1 for Auto.integral_eZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:52:05.189255+00:00
-- url     : https://prove2.me/submissions/52b0ea87-1b59-4525-a9c2-13ce6771d22b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (k : ℤ) :
    (∫ θ in (0:ℝ)..1, eZ k θ) = if k = 0 then 1 else 0 := by
  simp only [eZ]
  by_cases hk : k = 0
  · simp [hk, e]
  · have hc : (2 * ↑π * I * (k : ℂ)) ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, not_or]
      refine ⟨⟨⟨two_ne_zero, ?_⟩, Complex.I_ne_zero⟩, ?_⟩
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hrw : ∀ θ : ℝ, e (k * θ) = Complex.exp ((2 * ↑π * I * (k : ℂ)) * θ) := by
      intro θ; simp [e]; ring_nf
    simp only [hrw, hk, if_false]
    rw [integral_exp_mul_complex hc]
    have h1 : (2 * ↑π * I * (k : ℂ)) * (1 : ℝ) = (k : ℂ) * (2 * ↑π * I) := by push_cast; ring
    have h0 : (2 * ↑π * I * (k : ℂ)) * (0 : ℝ) = 0 := by simp
    rw [h1, h0, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, Complex.exp_zero,
      sub_self, zero_div]
end Auto
