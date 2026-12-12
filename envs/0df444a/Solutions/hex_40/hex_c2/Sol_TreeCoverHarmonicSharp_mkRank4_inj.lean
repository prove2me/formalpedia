-- Prove2me | solution 1 for TreeCoverHarmonicSharp.mkRank4_inj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:06:40.993742+00:00
-- url     : https://prove2.me/submissions/481f487b-46e8-40d7-be6b-ea4c590e3071

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∀ x y : Fin 4, mkRank4 a b c d x = mkRank4 a b c d y → x = y := by
  intro x y hxy
  have hcov : ∀ z : Fin 4, z = a ∨ z = b ∨ z = c ∨ z = d := by
    intro z
    omega
  rcases hcov x with rfl | rfl | rfl | rfl <;>
    rcases hcov y with rfl | rfl | rfl | rfl <;>
    simp [mkRank4, Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd] at hxy ⊢
