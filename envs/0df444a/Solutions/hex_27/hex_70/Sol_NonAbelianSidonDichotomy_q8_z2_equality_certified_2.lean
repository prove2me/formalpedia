-- Prove2me | solution 2 for NonAbelianSidonDichotomy.q8_z2_equality_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:03:15.08282+00:00
-- url     : https://prove2.me/submissions/df8e817f-6cca-4e41-ade1-3bdef580922e

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_28.hex_b5.Thm_NonAbelianSidonDichotomy_isLSidon_of_enum

open NonAbelianSidonDichotomy

theorem solution :
    let G := prodOps q8Ops z2BoolOps.toGroupOps
    IsLSidon G (fun p => ∃ i : Fin 4, p = q8z2Wit i) ∧
    (∀ i j : Fin 4, q8z2Wit i = q8z2Wit j → i = j) ∧
    (∀ x : Fin 8 × Bool, G.mul x x = (⟨0, by decide⟩, false) ∨ G.mul x x = (⟨1, by decide⟩, false)) ∧
    (∀ x y : Fin 8 × Bool, G.mul x y ≠ G.mul y x → G.mul x x = G.mul y y) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · exact isLSidon_of_enum (prodOps q8Ops z2BoolOps.toGroupOps) q8z2Wit (by decide)
  · intro ⟨a, ba⟩; revert a ba; decide
  · intro ⟨a, ba⟩ ⟨b, bb⟩; revert a ba b bb; decide
