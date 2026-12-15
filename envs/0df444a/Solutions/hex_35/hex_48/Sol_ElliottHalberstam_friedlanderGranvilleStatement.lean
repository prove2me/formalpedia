-- Prove2me | solution 1 for ElliottHalberstam.friedlanderGranvilleStatement
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:28:00.335542+00:00
-- url     : https://prove2.me/submissions/8e9f15f0-cb4f-4dbc-aa82-188e604de873

import Mathlib
import Definitions.hex_c9.hex_52.Def_EH_Endpoint
import Theorems.hex_ec.hex_a7.Thm_ElliottHalberstam_sum_E_Icc_ge
import Theorems.hex_9f.hex_f5.Thm_ElliottHalberstam_primeCounting_ge

open Finset Real
open ElliottHalberstam
theorem solution : FriedlanderGranvilleStatement := by
  intro h
  obtain ⟨C, hC, hb⟩ := h 2 two_pos
  -- a large `x`, with `log x ≥ 16 C` and `x ≥ 2000`
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ, x = ⌈Real.exp (16 * C)⌉₊ + 2000 := ⟨_, rfl⟩
  have hcast : (x : ℝ) = (⌈Real.exp (16 * C)⌉₊ : ℝ) + 2000 := by rw [hxdef]; push_cast; rfl
  have hx2000 : (2000 : ℝ) ≤ x := by
    linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.exp (16 * C)⌉₊]
  have hxexp : Real.exp (16 * C) ≤ x := by
    linarith [Nat.le_ceil (Real.exp (16 * C))]
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogC : 16 * C ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hxexp
  have hlog : 0 < Real.log x := by linarith
  have hxn : 2000 ≤ x := by omega
  -- `log x < x / 16`
  have hlogx : Real.log x < x / 16 := by
    have hs : Real.log (√x) ≤ √x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_sqrt hxpos.le] at hs
    have hsq : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt hxpos.le
    have h32 : (32 : ℝ) < √x := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    nlinarith
  have hbound := hb x (by omega)
  have hsum := sum_E_Icc_ge (x := x) (by omega)
  have hpi := primeCounting_ge (n := x) (by omega)
  rw [Real.rpow_two] at hbound
  -- `x / (8 log x) - 1 ≤ C x / (log x)^2`, impossible
  have h1 : (x : ℝ) / (8 * Real.log x) - 1 ≤ C * x / Real.log x ^ 2 := by
    have : (x : ℝ) / (8 * Real.log x) = (x : ℝ) / (2 * Real.log x) / 4 := by ring
    linarith
  have h2 : C * x / Real.log x ^ 2 ≤ (x : ℝ) / (16 * Real.log x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hxpos.le hlog.le]
  have h3 : (1 : ℝ) < (x : ℝ) / (16 * Real.log x) := by
    rw [one_lt_div (by positivity)]; linarith
  have h4 : (x : ℝ) / (8 * Real.log x) = 2 * ((x : ℝ) / (16 * Real.log x)) := by
    field_simp; ring
  linarith
