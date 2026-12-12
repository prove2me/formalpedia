-- Prove2me | solution 1 for Immanant2QuotientRG.core_size_S_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:13:58.354358+00:00
-- url     : https://prove2.me/submissions/091b8814-0263-49d7-80cd-9ee77bc9861f

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (s : Int) :
    4 * (s * (s + 1)) = (2 * s + 1) * (2 * s + 1) - 1 := by
  rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : 2 * s * (2 * s) = 4 * (s * s) := by
    rw [Int.mul_assoc, Int.mul_left_comm s 2 s, ← Int.mul_assoc]; omega
  rw [h1]
  omega
