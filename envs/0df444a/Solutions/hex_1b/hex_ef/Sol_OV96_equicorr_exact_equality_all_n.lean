-- Prove2me | solution 1 for OV96.equicorr_exact_equality_all_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:15:13.472374+00:00
-- url     : https://prove2.me/submissions/f4d6f643-8580-4ea7-b407-d062e6bd45b3

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n : Int) :
    let f1 := (n - 1) * n
    let f2 := (n - 2) * (n - 1) * n
    let extra := 2 * (n - 1)
    let phi3 := f2 - f1 + extra
    (phi3 = (n - 1) * (n - 1) * (n - 2)) ∧
    (n * phi3 = (n - 1) * (n - 2) * f1) := by
  intro f1 f2 extra phi3
  simp only [phi3, f1, f2, extra]
  constructor <;> grind
