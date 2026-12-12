-- Prove2me | solution 2 for IsingPottsLadderV4.listSum_map
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:42:51.651824+00:00
-- url     : https://prove2.me/submissions/94facdae-c135-4687-afc1-d8b31761e7e1

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution {α β : Type} (f : β → Int) (g : α → β) (xs : List α) :
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSum, ih]
