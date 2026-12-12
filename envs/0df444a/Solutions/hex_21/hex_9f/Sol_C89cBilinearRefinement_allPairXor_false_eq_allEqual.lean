-- Prove2me | solution 1 for C89cBilinearRefinement.allPairXor_false_eq_allEqual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:23:07.309551+00:00
-- url     : https://prove2.me/submissions/649815d8-a9c3-4b28-bcee-6a936c1387d3

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ ps : List (Bool × Bool), allPairXor false ps = allEqual ps := by
  intro ps
  induction ps with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨a, b⟩ := p
    simp only [allPairXor, allEqual, ih]
    cases a <;> cases b <;> rfl
