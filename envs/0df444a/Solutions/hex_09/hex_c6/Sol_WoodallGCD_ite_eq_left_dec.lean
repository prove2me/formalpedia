-- Prove2me | solution 1 for WoodallGCD.ite_eq_left_dec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:46:54.53786+00:00
-- url     : https://prove2.me/submissions/fbb6fcf0-393a-4ea9-8534-963583c3777a

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution {α : Type} {p : Prop} [h : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by simp [hp]
