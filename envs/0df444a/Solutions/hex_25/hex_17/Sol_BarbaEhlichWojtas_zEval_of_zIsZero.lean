-- Prove2me | solution 1 for BarbaEhlichWojtas.zEval_of_zIsZero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:48:19.198939+00:00
-- url     : https://prove2.me/submissions/c9c1ed16-529a-4dca-aa4b-3ff5fb3bd070

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution {a : ZPair} (h : zIsZero a = true) : zEval a = 0 := by
  have heq : a.pos = a.neg := Nat.eq_of_beq_eq_true h
  simp [zEval, heq]
