-- Prove2me | solution 1 for OrientedProductFreeDichotomy.ite_eq_left_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:46:09.910583+00:00
-- url     : https://prove2.me/submissions/c52cfb84-cd42-4285-8eb7-3e3e10effb8b

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]
