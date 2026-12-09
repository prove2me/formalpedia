-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.am_gm_three_sorted
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:01:39.104789+00:00
-- url     : https://prove2.me/submissions/908af7fa-3bfd-4005-936d-59b6ba01f534

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution (a b c : Nat) :
    27 * a * (a + b) * (a + b + c) ≤
      (a + (a + b) + (a + b + c)) * (a + (a + b) + (a + b + c)) * (a + (a + b) + (a + b + c)) := by
  have hsum : a + (a + b) + (a + b + c) = 3 * a + (2 * b + c) := by omega
  rw [hsum]
  let s := 2 * b + c
  change 27 * a * (a + b) * (a + b + c) ≤ (3 * a + s) * (3 * a + s) * (3 * a + s)
  -- (3a + s)^3 = 27 a^3 + 27 a^2 s + 9 a s^2 + s^3
  have hlhs : (3 * a + s) * (3 * a + s) * (3 * a + s) =
      27 * (a * (a * a)) + 27 * (a * (a * s)) + 9 * (a * (s * s)) + s * (s * s) := by
    have h3a2 : (3 * a) * (3 * a) = 9 * (a * a) := by
      calc (3 * a) * (3 * a) = 3 * (a * (3 * a)) := Nat.mul_assoc _ _ _
        _ = 3 * (3 * (a * a)) := by rw [Nat.mul_left_comm a 3 a]
        _ = 9 * (a * a) := (Nat.mul_assoc 3 3 _).symm
    have hsa : s * (3 * a) = 3 * (a * s) := by
      calc s * (3 * a) = (3 * a) * s := Nat.mul_comm _ _
        _ = 3 * (a * s) := Nat.mul_assoc _ _ _
    have h3as : (3 * a) * s = 3 * (a * s) := Nat.mul_assoc _ _ _
    have hsq : (3 * a + s) * (3 * a + s) = 9 * (a * a) + 6 * (a * s) + s * s := by
      simp only [Nat.mul_add, Nat.add_mul, h3a2, hsa, h3as]
      omega
    rw [hsq]
    have h1 : (9 * (a * a)) * (3 * a) = 27 * (a * (a * a)) := by
      calc (9 * (a * a)) * (3 * a) = 9 * ((a * a) * (3 * a)) := Nat.mul_assoc _ _ _
        _ = 9 * (3 * ((a * a) * a)) := by rw [Nat.mul_left_comm (a * a) 3 a]
        _ = 27 * ((a * a) * a) := (Nat.mul_assoc 9 3 _).symm
        _ = 27 * (a * (a * a)) := by rw [Nat.mul_assoc a a a]
    have h2 : (6 * (a * s)) * (3 * a) = 18 * (a * (a * s)) := by
      calc (6 * (a * s)) * (3 * a) = 6 * ((a * s) * (3 * a)) := Nat.mul_assoc _ _ _
        _ = 6 * (3 * ((a * s) * a)) := by rw [Nat.mul_left_comm (a * s) 3 a]
        _ = 18 * ((a * s) * a) := (Nat.mul_assoc 6 3 _).symm
        _ = 18 * (a * (a * s)) := by rw [Nat.mul_comm (a * s) a]
    have h3 : (s * s) * (3 * a) = 3 * (a * (s * s)) := by
      calc (s * s) * (3 * a) = (3 * a) * (s * s) := Nat.mul_comm _ _
        _ = 3 * (a * (s * s)) := Nat.mul_assoc _ _ _
    have h4 : (9 * (a * a)) * s = 9 * (a * (a * s)) := by
      calc (9 * (a * a)) * s = 9 * ((a * a) * s) := Nat.mul_assoc _ _ _
        _ = 9 * (a * (a * s)) := by rw [Nat.mul_assoc a a s]
    have h5 : (6 * (a * s)) * s = 6 * (a * (s * s)) := by
      calc (6 * (a * s)) * s = 6 * ((a * s) * s) := Nat.mul_assoc _ _ _
        _ = 6 * (a * (s * s)) := by rw [Nat.mul_assoc a s s]
    have h6 : (s * s) * s = s * (s * s) := Nat.mul_assoc _ _ _
    simp only [Nat.mul_add, Nat.add_mul, h1, h2, h3, h4, h5, h6]
    omega
  -- 27 * a * (a + b) * (a + b + c) = 27 a^3 + 27 a^2 (2b + c) + 27 a b (b + c)
  have hprod : 27 * a * (a + b) * (a + b + c) =
      27 * (a * (a * a)) + 27 * (a * (a * s)) + 27 * (a * (b * (b + c))) := by
    have hba : b * a = a * b := Nat.mul_comm b a
    have h2b : a * (2 * b) = 2 * (a * b) := by
      calc a * (2 * b) = (2 * b) * a := Nat.mul_comm _ _
        _ = 2 * (b * a) := Nat.mul_assoc _ _ _
        _ = 2 * (a * b) := by rw [hba]
    have hinner : (a + b) * (a + b + c) = a * a + a * s + b * (b + c) := by
      change (a + b) * (a + b + c) = a * a + a * (2 * b + c) + b * (b + c)
      simp only [Nat.mul_add, Nat.add_mul, hba, h2b]
      omega
    calc 27 * a * (a + b) * (a + b + c)
        = 27 * (a * ((a + b) * (a + b + c))) := by simp only [Nat.mul_assoc]
      _ = 27 * (a * (a * a + a * s + b * (b + c))) := by rw [hinner]
      _ = 27 * (a * (a * a)) + 27 * (a * (a * s)) + 27 * (a * (b * (b + c))) := by
            simp only [Nat.mul_add]
  -- Compare 27 a b(b+c) <= 9 a (2b+c)^2, i.e., 3 b(b+c) <= (2b+c)^2 = 4 b^2 + 4 b c + c^2
  have hbc : 3 * (b * (b + c)) ≤ s * s := by
    have h2b2 : (2 * b) * (2 * b) = 4 * (b * b) := by
      calc (2 * b) * (2 * b) = 2 * (b * (2 * b)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (b * b)) := by rw [Nat.mul_left_comm b 2 b]
        _ = 4 * (b * b) := (Nat.mul_assoc 2 2 _).symm
    have hcb : c * (2 * b) = 2 * (b * c) := by
      calc c * (2 * b) = (2 * b) * c := Nat.mul_comm _ _
        _ = 2 * (b * c) := Nat.mul_assoc _ _ _
    have h2bc : (2 * b) * c = 2 * (b * c) := Nat.mul_assoc _ _ _
    have hss : s * s = 4 * (b * b) + 4 * (b * c) + c * c := by
      change (2 * b + c) * (2 * b + c) = 4 * (b * b) + 4 * (b * c) + c * c
      simp only [Nat.mul_add, Nat.add_mul, h2b2, hcb, h2bc]
      omega
    have hl : 3 * (b * (b + c)) = 3 * (b * b) + 3 * (b * c) := by
      simp only [Nat.mul_add]
    omega
  have hterm : 27 * (a * (b * (b + c))) ≤ 9 * (a * (s * s)) := by
    calc 27 * (a * (b * (b + c)))
        = 9 * (a * (3 * (b * (b + c)))) := by
            calc 27 * (a * (b * (b + c))) = (9 * 3) * (a * (b * (b + c))) := rfl
              _ = 9 * (3 * (a * (b * (b + c)))) := Nat.mul_assoc _ _ _
              _ = 9 * (a * (3 * (b * (b + c)))) := by rw [Nat.mul_left_comm 3 a]
      _ ≤ 9 * (a * (s * s)) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left a hbc)
  rw [hlhs, hprod]
  omega
