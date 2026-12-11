-- Prove2me | solution 2 for OV96.equicorr_exact_equality_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:19:31.112585+00:00
-- url     : https://prove2.me/submissions/4eb0ac89-898f-429d-9712-be6a199d9781

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n : Int) :
    -- With common factor n^{n-3} factored out:
    -- F_1 = (n - 1) * n, F_2 = (n - 2) * (n - 1) * n, extra = 2 * (n - 1)
    let f1 := (n - 1) * n
    let f2 := (n - 2) * (n - 1) * n
    let extra := 2 * (n - 1)
    let phi3 := f2 - f1 + extra
    (phi3 = (n - 1) * (n - 1) * (n - 2)) ∧
    (n * phi3 = (n - 1) * (n - 2) * f1) := by
  have h1 : (n - 2) * (n - 1) * n - (n - 1) * n + 2 * (n - 1) = (n - 1) * (n - 1) * (n - 2) := by
    have a1 : (n - 2) * (n - 1) * n = (n - 1) * ((n - 2) * n) := by
      rw [Int.mul_comm (n - 2) (n - 1), Int.mul_assoc]
    have a2 : (n - 1) * (n - 1) * (n - 2) = (n - 1) * ((n - 1) * (n - 2)) := Int.mul_assoc _ _ _
    have a3 : (n - 1) * ((n - 2) * n) - (n - 1) * n + (n - 1) * 2 =
        (n - 1) * ((n - 2) * n - n + 2) := by
      rw [Int.mul_add, Int.mul_sub]
    have a4 : 2 * (n - 1) = (n - 1) * 2 := Int.mul_comm 2 (n - 1)
    have a5 : (n - 2) * n - n + 2 = (n - 1) * (n - 2) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : n * 2 = 2 * n := Int.mul_comm n 2
      omega
    rw [a1, a4, a3, a5, ← a2]
  have h2 : n * ((n - 1) * (n - 1) * (n - 2)) = (n - 1) * (n - 2) * ((n - 1) * n) := by
    calc n * ((n - 1) * (n - 1) * (n - 2))
        = (n - 1) * (n - 1) * (n - 2) * n := Int.mul_comm _ _
      _ = ((n - 1) * (n - 2) * (n - 1)) * n := by
        congr 1
        calc (n - 1) * (n - 1) * (n - 2)
            = (n - 1) * ((n - 1) * (n - 2)) := Int.mul_assoc _ _ _
          _ = (n - 1) * ((n - 2) * (n - 1)) := by rw [Int.mul_comm (n - 1) (n - 2)]
          _ = (n - 1) * (n - 2) * (n - 1) := by rw [← Int.mul_assoc]
      _ = (n - 1) * (n - 2) * ((n - 1) * n) := Int.mul_assoc _ _ _
  exact ⟨h1, by rw [h1]; exact h2⟩
