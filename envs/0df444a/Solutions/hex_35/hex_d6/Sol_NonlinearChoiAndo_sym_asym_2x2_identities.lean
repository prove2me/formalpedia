-- Prove2me | solution 1 for NonlinearChoiAndo.sym_asym_2x2_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:18:26.237735+00:00
-- url     : https://prove2.me/submissions/21fa72d9-8b80-4999-bc0b-6d8beca0aa7a

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (a b c d : Int) :
    (4 * (a * a) + 4 * (d * d) + 2 * ((b + c) * (b + c))) + (2 * ((b - c) * (b - c))) =
      4 * (a * a + b * b + c * c + d * d) ∧
    (4 * (a * a) + 4 * (d * d) + 2 * ((b + c) * (b + c))) - (2 * ((b - c) * (b - c))) =
      4 * (a * a + 2 * (b * c) + d * d) := by
  have h1 : (b + c) * (b + c) = b * b + 2 * (b * c) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c b]; omega
  have h2 : (b - c) * (b - c) = b * b - 2 * (b * c) + c * c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c b]; omega
  constructor
  · rw [h1, h2]; omega
  · rw [h1, h2]; omega
