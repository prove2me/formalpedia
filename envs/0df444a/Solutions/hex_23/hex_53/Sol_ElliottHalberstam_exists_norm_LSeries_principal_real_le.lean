-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LSeries_principal_real_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:59.329968+00:00
-- url     : https://prove2.me/submissions/35fd18da-a7a6-4bd7-abc3-023beb55666f

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Theorems.hex_d7.hex_c1.Thm_ElliottHalberstam_exists_norm_LSeries_principal_le

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (x : ℝ), 0 < x → x ≤ 1 →
      ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) (1 + x)‖
        ≤ C * (1 + Real.log q) / x := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_principal_le
  refine ⟨2 + 2 * C, by linarith, fun q _ x hx hx1 ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hlogq := Real.log_nonneg hq1
  have h' := h q (1 + x) (by simp; linarith)
  have e1 : ‖(1 + (x : ℂ)) - 1‖ = x := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have e2 : ‖(1 + (x : ℂ))‖ = 1 + x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  rw [e1, e2] at h'
  have hlog : Real.log (q * (1 + x)) ≤ 1 + Real.log q := by
    have h1 : Real.log (q * (1 + x)) ≤ Real.log (q * Real.exp 1) :=
      Real.log_le_log (by nlinarith) (mul_le_mul_of_nonneg_left
        (by have := Real.add_one_le_exp (1 : ℝ); linarith) (by linarith))
    rw [Real.log_mul (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith
  rw [div_eq_mul_inv]
  have hxinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx).2 hx1
  have hbig : C * (1 + Real.log (q * (1 + x))) ≤ 2 * C * (1 + Real.log q) := by nlinarith
  calc _ ≤ 2 / x + C * (1 + Real.log (q * (1 + x))) := h'
    _ ≤ 2 * x⁻¹ + 2 * C * (1 + Real.log q) * x⁻¹ := by
        rw [div_eq_mul_inv]
        have : 0 ≤ 2 * C * (1 + Real.log q) := by positivity
        nlinarith
    _ ≤ (2 + 2 * C) * (1 + Real.log q) * x⁻¹ := by
        have : 0 ≤ x⁻¹ := by positivity
        nlinarith
