-- Prove2me | solution 2 for ModPHammingCapacity.zwMul_scalar_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:57:35.194515+00:00
-- url     : https://prove2.me/submissions/6c55be53-b226-4f5d-b524-a1cbd926fbae

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (c : Int) (u v : Int × Int) :
    zwMul (c * u.1, c * u.2) v = (c * (zwMul u v).1, c * (zwMul u v).2) := by
  rcases u with ⟨a, b⟩; rcases v with ⟨x, y⟩
  simp only [zwMul]
  apply Prod.ext
  · simp only [Int.mul_sub, Int.mul_assoc]
  · simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc]
