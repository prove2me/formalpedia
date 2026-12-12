-- Prove2me | solution 4 for HadamardRenyiCore.leading_term_deficit_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:02:07.432159+00:00
-- url     : https://prove2.me/submissions/7ed59d91-c047-45cf-afd2-7068289202f5

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_1a.hex_75.Thm_HadamardRenyiCore_expand_sq_sub
import Theorems.hex_0f.hex_fb.Thm_HadamardRenyiCore_sq_mul_sq

open HadamardRenyiCore

theorem solution (s x y : Int) :
    ((s * s) * (x * x) - 2 * (s * x * y) + 1) - (s * s) * (1 - y * y) * (x * x) =
      (s * x * y - 1) * (s * x * y - 1) := by
  rw [expand_sq_sub (s * x * y) 1]
  rw [Int.mul_sub, Int.sub_mul]
  have h1 : (s * s) * 1 * (x * x) = (s * s) * (x * x) := by simp
  have h2 : (s * s) * (y * y) * (x * x) = (s * x * y) * (s * x * y) := by
    calc (s * s) * (y * y) * (x * x)
        = (s * s) * (x * x) * (y * y) := by
            rw [Int.mul_assoc (s * s) (y * y) (x * x), Int.mul_comm (y * y) (x * x), ← Int.mul_assoc]
      _ = ((s * x) * (s * x)) * (y * y) := by rw [sq_mul_sq s x]
      _ = (s * x * y) * (s * x * y) := sq_mul_sq (s * x) y
  have h3 : (s * x * y) * 1 = s * x * y := Int.mul_one _
  rw [h1, h2, h3]
  omega
