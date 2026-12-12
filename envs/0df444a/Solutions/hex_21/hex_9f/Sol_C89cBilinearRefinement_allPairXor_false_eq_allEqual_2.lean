-- Prove2me | solution 2 for C89cBilinearRefinement.allPairXor_false_eq_allEqual
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:27:11.251369+00:00
-- url     : https://prove2.me/submissions/e9eaba5c-f5bc-474a-acde-ab45f60221a1

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ ps : List (Bool × Bool), allPairXor false ps = allEqual ps
  | [] => rfl
  | (a, b) :: rest => by
    have h1 : (xor a b == false) = (a == b) := by cases a <;> cases b <;> rfl
    simp only [allPairXor, allEqual, h1, solution rest]
