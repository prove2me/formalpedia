-- Prove2me | solution 1 for OV99.ring_eq_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:56:46.147498+00:00
-- url     : https://prove2.me/submissions/da0437d9-76bb-44a4-aa29-38d1bc94923a

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_4a.hex_7e.Thm_OV99_evalPoly_norm

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (e1 e2 : RExpr)
    (h : e1.norm = e2.norm) : e1.eval env = e2.eval env := by
  rw [← evalPoly_norm env e1, ← evalPoly_norm env e2, h]
