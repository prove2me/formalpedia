-- Prove2me | solution 2 for C89cBilinearRefinement.thm_F_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:27:45.179804+00:00
-- url     : https://prove2.me/submissions/2b100454-870f-4bab-9f6a-fc7f32e4910c

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (a0 b0 : Bool) (rest : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hF : inF ((a0, b0) :: rest) zm2 zm1 = true) : beta ((a0, b0) :: rest) zm2 zm1 = true := by
  simp only [inF, allEqual, allDiff, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hF
  rcases hF with ⟨⟨hzm2, ⟨hab, _⟩⟩, _⟩ | ⟨⟨hzm2, _⟩, ⟨hab, _⟩⟩
  · cases a0 <;> cases b0 <;> simp_all [beta]
  · cases a0 <;> cases b0 <;> simp_all [beta]
