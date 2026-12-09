-- Prove2me | solution 1 for Helfgott.integral_norm_sq_PhiG_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T10:29:39.25524+00:00
-- url     : https://prove2.me/submissions/6c45c104-29e7-4573-a82a-23b71ae34f5a

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Theorems.hex_6b.hex_ae.Thm_Helfgott_integral_exp_neg_comp_book
open Complex MeasureTheory Set Filter
open scoped Real
open Helfgott

theorem norm_PhiG_sq (φ : ℝ → ℂ) (u : ℝ) :
    ‖PhiG φ u‖ ^ 2 = Real.exp (-u) * ‖φ (Real.exp (-u))‖ ^ 2 := by
  rw [PhiG, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

theorem solution (φ : ℝ → ℂ) :
    ∫ u, ‖PhiG φ u‖ ^ 2 = ∫ v in Ioi (0:ℝ), ‖φ v‖ ^ 2 := by
  simp_rw [norm_PhiG_sq]
  have hpt : ∀ u : ℝ, Real.exp (-u) • ((‖φ (Real.exp (-u))‖ ^ 2 : ℝ) : ℂ)
      = ((Real.exp (-u) * ‖φ (Real.exp (-u))‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [Complex.real_smul, ← Complex.ofReal_mul]
  have hA := integral_exp_neg_comp_book (fun v : ℝ => ((‖φ v‖ ^ 2 : ℝ) : ℂ))
  simp_rw [hpt] at hA
  have hL : ∫ u : ℝ, ((Real.exp (-u) * ‖φ (Real.exp (-u))‖ ^ 2 : ℝ) : ℂ)
      = ((∫ u : ℝ, Real.exp (-u) * ‖φ (Real.exp (-u))‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  have hR : ∫ v in Ioi (0:ℝ), ((‖φ v‖ ^ 2 : ℝ) : ℂ)
      = ((∫ v in Ioi (0:ℝ), ‖φ v‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hL, hR] at hA
  exact_mod_cast hA
