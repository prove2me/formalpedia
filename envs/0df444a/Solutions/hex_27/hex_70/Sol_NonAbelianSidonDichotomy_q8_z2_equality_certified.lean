-- Prove2me | solution 1 for NonAbelianSidonDichotomy.q8_z2_equality_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:58:55.995927+00:00
-- url     : https://prove2.me/submissions/7010e054-8f9a-4dfc-80ba-233fb204a3d7

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution :
    let G := prodOps q8Ops z2BoolOps.toGroupOps
    IsLSidon G (fun p => ∃ i : Fin 4, p = q8z2Wit i) ∧
    (∀ i j : Fin 4, q8z2Wit i = q8z2Wit j → i = j) ∧
    (∀ x : Fin 8 × Bool, G.mul x x = (⟨0, by decide⟩, false) ∨ G.mul x x = (⟨1, by decide⟩, false)) ∧
    (∀ x y : Fin 8 × Bool, G.mul x y ≠ G.mul y x → G.mul x x = G.mul y y) := by
  intro G
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩
    subst hi hj hk hl
    revert i j k l
    decide
  · decide
  · rintro ⟨a, b⟩
    revert a b
    decide
  · rintro ⟨a, b⟩ ⟨c, d⟩
    revert a b c d
    decide
