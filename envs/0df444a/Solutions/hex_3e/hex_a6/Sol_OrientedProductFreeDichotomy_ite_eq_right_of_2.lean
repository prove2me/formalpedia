-- Prove2me | solution 2 for OrientedProductFreeDichotomy.ite_eq_right_of
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:03:28.363416+00:00
-- url     : https://prove2.me/submissions/9f0d46c8-87d3-4d74-9a87-dd97066d10a4

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl
