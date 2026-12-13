-- Prove2me | solution 1 for ElliottHalberstam.sum_Ico_inv_mul_succ
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:02:01.311024+00:00
-- url     : https://prove2.me/submissions/e4a8c36b-f8a8-432c-9411-b7b3daada3f0

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) {R : ℕ} (hR : Q₁ ≤ R) :
    ∑ d ∈ Ico Q₁ R, (1 : ℝ) / ((d : ℝ) * (d + 1)) = 1 / Q₁ - 1 / R := by
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hQ₁.trans hn
    push_cast
    field_simp
    ring
