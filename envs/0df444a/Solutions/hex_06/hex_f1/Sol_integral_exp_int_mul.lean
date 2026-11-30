-- Prove2me | solution 1 for integral_exp_int_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:33:57.921081+00:00
-- url     : https://prove2.me/submissions/558b4f37-c7c7-49aa-9566-14999dc52e95

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (j : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, cexp (j * θ * I) = if j = 0 then 2 * π else 0 := by
  split_ifs with hj
  · subst hj; simp
  · have hc : (j : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hj) I_ne_zero
    have := integral_exp_mul_complex (a := 0) (b := 2 * π) hc
    simp_rw [show ∀ θ : ℝ, (j : ℂ) * θ * I = j * I * θ from fun θ => by ring]
    rw [this]
    have h2 : cexp (j * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I j]; congr 1; push_cast; ring
    push_cast at h2
    simp [h2]
