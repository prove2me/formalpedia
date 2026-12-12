-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n4_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:17:23.726674+00:00
-- url     : https://prove2.me/submissions/7e5e41a9-f86d-4ebb-90d6-b2b89771e21c

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (S d : Int) (hS : 0 < S) (hd : 0 < d) :
    27 * (S + d) ^ 4 - 256 * S ^ 3 * d = (S - 3 * d) ^ 2 * (27 * S ^ 2 + 14 * S * d + 3 * d ^ 2) ∧
    256 * S ^ 3 * d ≤ 27 * (S + d) ^ 4 ∧
    (27 * (S + d) ^ 4 = 256 * S ^ 3 * d ↔ S = 3 * d) := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have sqz : ∀ t : Int, t ^ 2 = 0 → t = 0 := by
    intro t h
    have e : t * t = 0 := by grind
    rcases Int.mul_eq_zero.mp e with h | h <;> exact h
  have pz : ∀ p t : Int, 0 < p → p * t ^ 2 = 0 → t = 0 := by
    intro p t hp h
    rcases Int.mul_eq_zero.mp h with h | h
    · omega
    · exact sqz t h
  have i1 : 27 * (S + d) ^ 4 - 256 * S ^ 3 * d = (S - 3 * d) ^ 2 * (27 * S ^ 2 + 14 * S * d + 3 * d ^ 2) := by grind
  have hp : 0 < 27 * S ^ 2 + 14 * S * d + 3 * d ^ 2 := by
    have e1 : S ^ 2 = S * S := by grind
    have e2 : d ^ 2 = d * d := by grind
    have := Int.mul_pos hS hS
    have := Int.mul_pos hS hd
    have e3 : 14 * S * d = 14 * (S * d) := by grind
    have := Int.mul_pos hd hd
    omega
  have hn := Int.mul_nonneg (sq (S - 3 * d)) (Int.le_of_lt hp)
  refine ⟨i1, by omega, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hz : (S - 3 * d) ^ 2 * (27 * S ^ 2 + 14 * S * d + 3 * d ^ 2) = 0 := by omega
    rcases Int.mul_eq_zero.mp hz with h' | h'
    · have := sqz _ h'
      omega
    · omega
  · have h0 : S - 3 * d = 0 := by omega
    have h00 : (S - 3 * d) ^ 2 = 0 := by rw [h0]; decide
    rw [h00, Int.zero_mul] at i1
    omega
