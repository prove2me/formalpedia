-- Prove2me | solution 2 for NonAbelianSidonDichotomy.allFin_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:46:27.888993+00:00
-- url     : https://prove2.me/submissions/9e1a95ea-fb1a-48b5-aa49-7c39729d411c

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_1a.hex_92.Thm_NonAbelianSidonDichotomy_allUpTo_iff

open NonAbelianSidonDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) :
    allFin P = true ↔ ∀ x : Fin n, P x = true := by
  unfold allFin
  rw [allUpTo_iff]
  constructor
  · intro h ⟨i, hi⟩; exact h i hi
  · intro h i hi; exact h ⟨i, hi⟩
