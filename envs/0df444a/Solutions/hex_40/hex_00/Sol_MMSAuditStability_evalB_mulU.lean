-- Prove2me | solution 1 for MMSAuditStability.evalB_mulU
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:31:19.891531+00:00
-- url     : https://prove2.me/submissions/6a0474dd-b319-41cc-a551-3445e400c0fb

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_53.hex_6f.Thm_MMSAuditStability_evalP_mul

open MMSAuditStability

theorem solution (u w : Int) (r : List Int) (Q : BPoly) :
    evalB u w (bMulU r Q) = evalP u r * evalB u w Q := by
  induction Q with
  | nil => change 0 = evalP u r * 0; exact (Int.mul_zero _).symm
  | cons s ss ih =>
    change evalP u (polyMul r s) + w * evalB u w (bMulU r ss)
           = evalP u r * (evalP u s + w * evalB u w ss)
    rw [evalP_mul, ih, Int.mul_add, Int.mul_left_comm w (evalP u r) (evalB u w ss)]
