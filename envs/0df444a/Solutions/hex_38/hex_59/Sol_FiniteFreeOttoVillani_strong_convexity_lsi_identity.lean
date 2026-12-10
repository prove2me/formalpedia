-- Prove2me | solution 1 for FiniteFreeOttoVillani.strong_convexity_lsi_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:57:36.615911+00:00
-- url     : https://prove2.me/submissions/2d4dafba-28ec-4940-aa9a-79788ede1702

import Theorems.hex_dc.hex_8c.Thm_FiniteFreeOttoVillani_mul_pair_sq

open FiniteFreeOttoVillani

theorem solution (kappa g w : Int) :
    g * g - (kappa * w - g) * (kappa * w - g) = kappa * (2 * g * w - kappa * (w * w)) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have h1 : kappa * w * (kappa * w) = kappa * (kappa * (w * w)) := by
    rw [mul_pair_sq kappa w, Int.mul_assoc]
  have h2 : g * (kappa * w) = kappa * (g * w) := by
    rw [← Int.mul_assoc g kappa w, Int.mul_comm g kappa, Int.mul_assoc]
  have h3 : kappa * w * g = kappa * (g * w) := by
    rw [Int.mul_assoc, Int.mul_comm w g]
  have h4 : kappa * (2 * g * w) = 2 * (kappa * (g * w)) := by
    rw [Int.mul_assoc 2 g w, ← Int.mul_assoc kappa 2 (g * w), Int.mul_comm kappa 2, Int.mul_assoc]
  rw [h1, h2, h3, h4]
  omega
