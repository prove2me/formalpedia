-- Prove2me | solution 1 for IsingPottsLadderV4.listSum_map
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:41:23.272186+00:00
-- url     : https://prove2.me/submissions/74a3e466-aaf3-4533-a1ee-01191d5c87a4

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution {α β : Type} (f : β → Int) (g : α → β) (xs : List α) :
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSum, ih]
