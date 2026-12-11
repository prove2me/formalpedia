-- Prove2me | solution 1 for YoungMultichainReciprocity.fourBeta_specializations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:47:55.312565+00:00
-- url     : https://prove2.me/submissions/73426d88-904b-4b7e-bab1-38cf2c6860e5

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution (m : Int) :
    fourBeta 1 m = 2 * m * (m - 1) ∧
    fourBeta 2 m = 8 * m * m ∧
    fourBeta 3 m = 6 * (3 * m - 1) * (m + 1) ∧
    fourBeta 4 m = 8 * (4 * m * m + 5 * m - 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fourBeta
    have h1 : (m * 1 - 1) * (2 * m + 1 - 1) = (m - 1) * (2 * m) := by
      have ha : m * 1 - 1 = m - 1 := by omega
      have hb : 2 * m + 1 - 1 = 2 * m := by omega
      rw [ha, hb]
    have h2 : (1 - 1 : Int) * (1 - 3) = 0 := rfl
    rw [h1, h2, Int.sub_zero, Int.one_mul, Int.mul_comm (m - 1) (2 * m)]
  · unfold fourBeta
    have h1 : (m * 2 - 1) * (2 * m + 2 - 1) = (2 * m - 1) * (2 * m + 1) := by
      have ha : m * 2 - 1 = 2 * m - 1 := by omega
      have hb : 2 * m + 2 - 1 = 2 * m + 1 := by omega
      rw [ha, hb]
    have h2 : (2 - 1 : Int) * (2 - 3) = -1 := rfl
    have h3 : (2 * m - 1) * (2 * m + 1) = 4 * m * m - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have : (2 * m) * (2 * m) = 4 * m * m := by
        calc
          (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Int.mul_assoc _ _ _
          _ = 2 * ((2 * m) * m) := by rw [Int.mul_comm m (2 * m)]
          _ = 2 * (2 * (m * m)) := by rw [Int.mul_assoc 2 m m]
          _ = (2 * 2) * (m * m) := (Int.mul_assoc 2 2 (m * m)).symm
          _ = 4 * m * m := (Int.mul_assoc 4 m m).symm
      rw [this]; omega
    rw [h1, h2, h3]
    have h4 : 4 * m * m - 1 - -1 = 4 * m * m := by omega
    rw [h4, ← Int.mul_assoc 2 (4 * m) m, ← Int.mul_assoc 2 4 m]
    rfl
  · unfold fourBeta
    have h1 : (m * 3 - 1) * (2 * m + 3 - 1) = (3 * m - 1) * (2 * (m + 1)) := by
      have ha : m * 3 - 1 = 3 * m - 1 := by omega
      have hb : 2 * m + 3 - 1 = 2 * (m + 1) := by omega
      rw [ha, hb]
    have h2 : (3 - 1 : Int) * (3 - 3) = 0 := rfl
    rw [h1, h2, Int.sub_zero]
    calc
      3 * ((3 * m - 1) * (2 * (m + 1)))
        = 3 * (2 * ((3 * m - 1) * (m + 1))) := by
            rw [← Int.mul_assoc (3 * m - 1) 2 (m + 1), Int.mul_comm (3 * m - 1) 2, Int.mul_assoc]
      _ = (3 * 2) * ((3 * m - 1) * (m + 1)) := (Int.mul_assoc 3 2 _).symm
      _ = 6 * (3 * m - 1) * (m + 1) := (Int.mul_assoc 6 (3 * m - 1) (m + 1)).symm
  · unfold fourBeta
    have h1 : (m * 4 - 1) * (2 * m + 4 - 1) = (4 * m - 1) * (2 * m + 3) := by
      have ha : m * 4 - 1 = 4 * m - 1 := by omega
      have hb : 2 * m + 4 - 1 = 2 * m + 3 := by omega
      rw [ha, hb]
    have h2 : (4 - 1 : Int) * (4 - 3) = 3 := rfl
    have h3 : (4 * m - 1) * (2 * m + 3) = 8 * (m * m) + 10 * m - 3 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul]
      have t1 : (4 * m) * (2 * m) = 8 * (m * m) := by
        calc
          (4 * m) * (2 * m) = 4 * (m * (2 * m)) := Int.mul_assoc _ _ _
          _ = 4 * ((2 * m) * m) := by rw [Int.mul_comm m (2 * m)]
          _ = 4 * (2 * (m * m)) := by rw [Int.mul_assoc 2 m m]
          _ = (4 * 2) * (m * m) := (Int.mul_assoc 4 2 (m * m)).symm
          _ = 8 * (m * m) := rfl
      have t2 : (4 * m) * 3 = 12 * m := by
        rw [Int.mul_comm (4 * m) 3, ← Int.mul_assoc]; rfl
      rw [t1, t2]; omega
    have h4 : 4 * (8 * (m * m) + 10 * m - 3 - 3) = 8 * (4 * m * m + 5 * m - 3) := by
      have hm2 : 4 * m * m = 4 * (m * m) := Int.mul_assoc 4 m m
      rw [hm2]
      omega
    rw [h1, h2, h3, h4]
