-- Prove2me | solution 2 for OrientedProductFreeDichotomy.ite_eq_left_of
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:03:11.576829+00:00
-- url     : https://prove2.me/submissions/8c26c9e0-1881-4ddc-8ecd-4184a6ade357

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction
