-- Prove2me | solution 1 for OrientedProductFreeDichotomy.ite_eq_right_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:49:52.671999+00:00
-- url     : https://prove2.me/submissions/7fed0116-70c2-4c04-855e-2448c0f341c8

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]
