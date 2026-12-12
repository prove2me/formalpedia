-- Prove2me | solution 2 for NonAbelianSidonDichotomy.isLSidon_of_enum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:02:58.507354+00:00
-- url     : https://prove2.me/submissions/52a255bd-7208-44e8-a381-191d35514b1d

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {G : Type} [DecidableEq G] (Gops : GroupOps G)
    {k : Nat} (w : Fin k → G)
    (hcheck : ∀ i j r s : Fin k, i ≠ j → r ≠ s →
      Gops.mul (w i) (Gops.inv (w j)) = Gops.mul (w r) (Gops.inv (w s)) → w i = w r ∧ w j = w s) :
    IsLSidon Gops (fun g => ∃ i : Fin k, g = w i) := by
  rintro a b c d ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨r, rfl⟩ ⟨s, rfl⟩ hab hcd heq
  have hij : i ≠ j := fun h => hab (by rw [h])
  have hrs : r ≠ s := fun h => hcd (by rw [h])
  exact hcheck i j r s hij hrs heq
