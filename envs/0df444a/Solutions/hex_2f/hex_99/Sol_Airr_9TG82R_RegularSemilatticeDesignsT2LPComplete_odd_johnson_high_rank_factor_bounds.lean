-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.odd_johnson_high_rank_factor_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:22:05.78286+00:00
-- url     : https://prove2.me/submissions/05c30555-23ab-47e7-8723-20a82505b22f

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_f3.hex_16.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_odd_johnson_diff_ident
import Theorems.hex_c3.hex_c0.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_pos_of_pos_mul_pos

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (p i : Int) (hp : 2 ≤ p) :
    ((0 ≤ i ∧ i ≤ p) →
      (0 ≤ (p + 1) * i ∧
       (p + 1) * i < (2 * p + 1 - i) * (2 * p + 1 - i) ∧
       (2 * p + 1 - i) * (2 * p + 1 - i) - (p + 1) * i < (4 * p + 2 - i) * (p + 1 - i))) ∧
    ((2 ≤ i ∧ i ≤ p) →
      (0 < (4 * p + 2 - i) * (p + 1 - i) ∧
       (4 * p + 2 - i) * (p + 1 - i) < (2 * p + 1 - i) * (2 * p + 1 - i))) ∧
    (6 ≤ p →
      ((2 * p + 2) * (4 * p + 1) < (4 * p + 3) * (2 * p + 1) ∧
       (4 * p - 3) * (p - 4) * (4 * p) < (4 * p - 3) * ((2 * p - 4) * (2 * p - 4)) ∧
       ((2 * p + 2) * (4 * p + 1)) * ((4 * p - 3) * (p - 4)) <
         ((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4)))) ∧
    (2 * ((p + 1) * (4 * p + 1) - p) ≤ 9 * p * (p + 1) ∧
     (2 * p + 1) * (3 * p + 1) < 6 * p * (p + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hi0, hip⟩
    have h1 : 0 ≤ (p + 1) * i := Int.mul_nonneg (by omega) hi0
    have hden_ge : p + 1 ≤ 2 * p + 1 - i := by omega
    have h2 : (p + 1) * i < (2 * p + 1 - i) * (2 * p + 1 - i) := by
      have ha : (p + 1) * i < (p + 1) * (p + 1) := by
        have := Int.mul_pos (show 0 < p + 1 by omega) (show 0 < p + 1 - i by omega)
        rw [Int.mul_sub] at this; omega
      have hb : (p + 1) * (p + 1) ≤ (2 * p + 1 - i) * (2 * p + 1 - i) :=
        Int.mul_le_mul hden_ge hden_ge (by omega) (by omega)
      omega
    have hid := odd_johnson_diff_ident p i
    exact ⟨h1, h2, by omega⟩
  · rintro ⟨hi2, hip⟩
    have hpos : 0 < (4 * p + 2 - i) * (p + 1 - i) := Int.mul_pos (by omega) (by omega)
    have hid := odd_johnson_diff_ident p i
    have hpi : 2 * p + 2 ≤ (p + 1) * i := by
      have := Int.mul_le_mul_of_nonneg_left hi2 (show 0 ≤ p + 1 by omega)
      omega
    exact ⟨hpos, by omega⟩
  · intro hp6
    have h01 : (2 * p + 2) * (4 * p + 1) < (4 * p + 3) * (2 * p + 1) := by
      have e1 : (2 * p + 2) * (4 * p + 1) = 8 * (p * p) + 10 * p + 2 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have c : 2 * p * (4 * p) = (2 * 4) * (p * p) := by ac_rfl
        rw [c]; omega
      have e2 : (4 * p + 3) * (2 * p + 1) = 8 * (p * p) + 10 * p + 3 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have c : 4 * p * (2 * p) = (4 * 2) * (p * p) := by ac_rfl
        rw [c]; omega
      omega
    have hf5_core : (p - 4) * (4 * p) < (2 * p - 4) * (2 * p - 4) := by
      have e1 : (p - 4) * (4 * p) = 4 * (p * p) - 16 * p := by
        rw [Int.sub_mul]
        have c : p * (4 * p) = 4 * (p * p) := by ac_rfl
        rw [c]; omega
      have e2 : (2 * p - 4) * (2 * p - 4) = 4 * (p * p) - 16 * p + 16 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have c : 2 * p * (2 * p) = (2 * 2) * (p * p) := by ac_rfl
        rw [c]; omega
      omega
    have hf5 : (4 * p - 3) * (p - 4) * (4 * p) < (4 * p - 3) * ((2 * p - 4) * (2 * p - 4)) := by
      have hpos : 0 < 4 * p - 3 := by omega
      have h := Int.mul_lt_mul_of_pos_left hf5_core hpos
      have hass : (4 * p - 3) * ((p - 4) * (4 * p)) = (4 * p - 3) * (p - 4) * (4 * p) := by ac_rfl
      omega
    have hprod : ((2 * p + 2) * (4 * p + 1)) * ((4 * p - 3) * (p - 4)) <
        ((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4)) := by
      have hpos1 : 0 < (4 * p - 3) * (p - 4) := Int.mul_pos (by omega) (by omega)
      have hstep1 : ((2 * p + 2) * (4 * p + 1)) * ((4 * p - 3) * (p - 4)) <
          ((4 * p + 3) * (2 * p + 1)) * ((4 * p - 3) * (p - 4)) :=
        Int.mul_lt_mul_of_pos_right h01 hpos1
      have hstep2 : ((4 * p + 3) * (2 * p + 1)) * ((4 * p - 3) * (p - 4)) * (4 * p) <
          ((4 * p + 3) * (2 * p + 1)) * ((4 * p - 3) * ((2 * p - 4) * (2 * p - 4))) := by
        have hposA : 0 < (4 * p + 3) * (2 * p + 1) := Int.mul_pos (by omega) (by omega)
        have hm := Int.mul_lt_mul_of_pos_left hf5 hposA
        have hass : ((4 * p + 3) * (2 * p + 1)) * ((4 * p - 3) * (p - 4) * (4 * p)) =
            ((4 * p + 3) * (2 * p + 1)) * ((4 * p - 3) * (p - 4)) * (4 * p) := by ac_rfl
        omega
      have hsq : (4 * p + 3) * (4 * p - 3) < (4 * p) * (4 * p) := by
        have e : (4 * p + 3) * (4 * p - 3) = (4 * p) * (4 * p) - 9 := by
          rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
        omega
      have hstep3 : ((4 * p + 3) * (2 * p + 1)) * ((4 * p - 3) * ((2 * p - 4) * (2 * p - 4))) <
          ((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4)) * (4 * p) := by
        have hposB : 0 < (2 * p + 1) * ((2 * p - 4) * (2 * p - 4)) :=
          Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
        have hm := Int.mul_lt_mul_of_pos_right hsq hposB
        have hL : (4 * p + 3) * (4 * p - 3) * ((2 * p + 1) * ((2 * p - 4) * (2 * p - 4))) =
            ((4 * p + 3) * (2 * p + 1)) * ((4 * p - 3) * ((2 * p - 4) * (2 * p - 4))) := by ac_rfl
        have hR : 4 * p * (4 * p) * ((2 * p + 1) * ((2 * p - 4) * (2 * p - 4))) =
            ((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4)) * (4 * p) := by ac_rfl
        omega
      have hmul_all : ((2 * p + 2) * (4 * p + 1)) * ((4 * p - 3) * (p - 4)) * (4 * p) <
          ((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4)) * (4 * p) := by
        have h1' := Int.mul_lt_mul_of_pos_right hstep1 (show 0 < 4 * p by omega)
        omega
      have hdiff_pos : 0 < (4 * p) *
          (((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4)) -
           ((2 * p + 2) * (4 * p + 1)) * ((4 * p - 3) * (p - 4))) := by
        rw [Int.mul_sub]
        have c1 : 4 * p * (((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4))) =
            ((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4)) * (4 * p) := by ac_rfl
        have c2 : 4 * p * (((2 * p + 2) * (4 * p + 1)) * ((4 * p - 3) * (p - 4))) =
            ((2 * p + 2) * (4 * p + 1)) * ((4 * p - 3) * (p - 4)) * (4 * p) := by ac_rfl
        omega
      have hd := pos_of_pos_mul_pos (show 0 < 4 * p by omega) hdiff_pos
      omega
    exact ⟨h01, hf5, hprod⟩
  · constructor
    · have e1 : (p + 1) * (4 * p + 1) = 4 * (p * p) + 5 * p + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have c : p * (4 * p) = 4 * (p * p) := by ac_rfl
        rw [c]; omega
      have e2 : 9 * p * (p + 1) = 9 * (p * p) + 9 * p := by
        rw [Int.mul_add, Int.mul_one]
        have c : 9 * p * p = 9 * (p * p) := by ac_rfl
        rw [c]
      have hp2 : 4 ≤ p * p := Int.mul_le_mul hp hp (by omega) (by omega)
      omega
    · have e1 : (2 * p + 1) * (3 * p + 1) = 6 * (p * p) + 5 * p + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have c : 2 * p * (3 * p) = (2 * 3) * (p * p) := by ac_rfl
        rw [c]; omega
      have e2 : 6 * p * (p + 1) = 6 * (p * p) + 6 * p := by
        rw [Int.mul_add, Int.mul_one]
        have c : 6 * p * p = 6 * (p * p) := by ac_rfl
        rw [c]
      omega
