-- Prove2me | solution 1 for BarbaEhlichWojtas.zEval_zOfInt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:48:35.69515+00:00
-- url     : https://prove2.me/submissions/3edb100b-147c-4e09-a69d-4f7f5cbc1838

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (c : Int) : zEval (zOfInt c) = c := by
  cases c with
  | ofNat n => simp [zEval, zOfInt]
  | negSucc n => simp [zEval, zOfInt]; omega
