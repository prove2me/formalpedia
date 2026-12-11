-- Prove2me | solution 1 for BarbaEhlichWojtas.zEval_zMul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:47:51.275099+00:00
-- url     : https://prove2.me/submissions/18a1fc36-be40-4ca6-8d10-b813a229f24b

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (a b : ZPair) : zEval (zMul a b) = zEval a * zEval b := by
  simp only [zEval, zMul]
  push_cast
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega
