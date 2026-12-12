-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n4_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:06:50.470169+00:00
-- url     : https://prove2.me/submissions/2345aec4-5428-4b39-908b-bfc888b35bbc

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (S d : Int) (hS : 0 < S) (hd : 0 < d) :
    27 * (S + d) ^ 4 - 256 * S ^ 3 * d = (S - 3 * d) ^ 2 * (27 * S ^ 2 + 14 * S * d + 3 * d ^ 2) ∧
    256 * S ^ 3 * d ≤ 27 * (S + d) ^ 4 ∧
    (27 * (S + d) ^ 4 = 256 * S ^ 3 * d ↔ S = 3 * d) := by
  have hid : 27 * (S + d) ^ 4 - 256 * S ^ 3 * d
      = (S - 3 * d) ^ 2 * (27 * S ^ 2 + 14 * S * d + 3 * d ^ 2) := by grind
  have hSd : 0 < S * d := Int.mul_pos hS hd
  have hfac : 0 < 27 * S ^ 2 + 14 * S * d + 3 * d ^ 2 := by
    have h14 : 14 * S * d = 14 * (S * d) := by grind
    have := sq_nonneg_int S; have := sq_nonneg_int d; omega
  have hnn := Int.mul_nonneg (sq_nonneg_int (S - 3 * d)) (by omega : 0 ≤ 27 * S ^ 2 + 14 * S * d + 3 * d ^ 2)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hsq0 : (S - 3 * d) ^ 2 = 0 := by
      by_cases h0 : (S - 3 * d) ^ 2 = 0
      · exact h0
      · have hp : 0 < (S - 3 * d) ^ 2 := by have := sq_nonneg_int (S - 3 * d); omega
        have := Int.mul_pos hp hfac; omega
    have e := sq_eq_zero_int hsq0; omega
  · intro heq
    have hz : S - 3 * d = 0 := by omega
    rw [hz] at hid; grind
