-- Prove2me | solution 1 for NonAbelianSidonDichotomy.isLSidon_of_enum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:53:45.587317+00:00
-- url     : https://prove2.me/submissions/e4f086ac-a195-4b49-8a5a-5c9f76c5af38

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {G : Type} [DecidableEq G] (Gops : GroupOps G)
    {k : Nat} (w : Fin k → G)
    (hcheck : ∀ i j r s : Fin k, i ≠ j → r ≠ s →
      Gops.mul (w i) (Gops.inv (w j)) = Gops.mul (w r) (Gops.inv (w s)) → w i = w r ∧ w j = w s) :
    IsLSidon Gops (fun g => ∃ i : Fin k, g = w i) := by
  intro a b c d ha hb hc hd hab hcd h
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨r, rfl⟩ := hc
  obtain ⟨s, rfl⟩ := hd
  exact hcheck i j r s (fun e => hab (by rw [e])) (fun e => hcd (by rw [e])) h
