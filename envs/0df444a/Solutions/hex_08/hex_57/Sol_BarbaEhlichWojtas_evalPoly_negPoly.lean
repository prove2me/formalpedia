-- Prove2me | solution 1 for BarbaEhlichWojtas.evalPoly_negPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:50:27.104341+00:00
-- url     : https://prove2.me/submissions/a9ee1ff0-4e74-43b8-8e89-2b0a2f824612

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_59.hex_3f.Thm_BarbaEhlichWojtas_zEval_zNeg

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (env : Nat → Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [negPoly, evalPoly, ih, zEval_zNeg, Int.neg_mul]
    omega
