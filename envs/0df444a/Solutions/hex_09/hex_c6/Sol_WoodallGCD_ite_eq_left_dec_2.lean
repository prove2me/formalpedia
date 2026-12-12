-- Prove2me | solution 2 for WoodallGCD.ite_eq_left_dec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:49:42.806597+00:00
-- url     : https://prove2.me/submissions/90229496-6712-486b-9489-34863297d984

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution {α : Type} {p : Prop} [h : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hp hn
