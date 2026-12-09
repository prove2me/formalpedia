-- Prove2me | solution 1 for ProperDelayMajorization.rigidity_psd_zero_surplus
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:21:41.991165+00:00
-- url     : https://prove2.me/submissions/a248484b-6201-47b5-9d3a-907c7a413905

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM
import Theorems.hex_3e.hex_54.Thm_ProperDelayMajorization_int_sq_nonneg
import Theorems.hex_37.hex_fe.Thm_ProperDelayMajorization_stability_psd_frobenius_bound

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution {a c s : Int}
    (hdet : 0 ≤ a * c - s * s) (hsat : a + c = 2 * s) :
    a = s ∧ c = s := by
  have hb := stability_psd_frobenius_bound hdet
  have hrhs : (a + c) * (a + c - 2 * s) = 0 := by
    rw [hsat]
    simp
  have h1 : 0 ≤ (a - s) * (a - s) := int_sq_nonneg (a - s)
  have h2 : 0 ≤ (c - s) * (c - s) := int_sq_nonneg (c - s)
  have ha0 : (a - s) * (a - s) = 0 := by omega
  have hc0 : (c - s) * (c - s) = 0 := by omega
  have ha : a - s = 0 := by rcases Int.mul_eq_zero.mp ha0 with h | h <;> exact h
  have hc : c - s = 0 := by rcases Int.mul_eq_zero.mp hc0 with h | h <;> exact h
  omega
