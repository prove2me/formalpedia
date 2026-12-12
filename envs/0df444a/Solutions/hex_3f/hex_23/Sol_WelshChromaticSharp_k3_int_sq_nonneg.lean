-- Prove2me | solution 1 for WelshChromaticSharp.k3_int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:06:41.993924+00:00
-- url     : https://prove2.me/submissions/6152e1fa-e485-4413-9765-e18d35bdafbb

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T
import Theorems.hex_e9.hex_af.Thm_WelshChromaticSharp_k3_int_pow_two

open WelshChromaticSharp

theorem solution (z : Int) : (0 : Int) ≤ z ^ 2 := by
  rw [k3_int_pow_two]
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : (0 : Int) ≤ -z := by omega
    have h2 : z * z = (-z) * (-z) := (Int.neg_mul_neg z z).symm
    rw [h2]; exact Int.mul_nonneg h1 h1
