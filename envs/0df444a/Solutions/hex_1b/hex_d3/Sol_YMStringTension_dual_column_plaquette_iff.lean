-- Prove2me | solution 1 for YMStringTension.dual_column_plaquette_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:49:07.115216+00:00
-- url     : https://prove2.me/submissions/552f7bfe-a642-471e-85f3-e6d35c4b699b

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (i j x1 x2 : Nat) :
    ((x1 = i ∧ x2 <= j) ↔ ¬ (x1 = i ∧ x2 + 1 <= j)) ↔ (x1 = i ∧ x2 = j) := by omega
