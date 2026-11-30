-- Prove2me | solution 1 for LiCriterion.sq_sub_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:52:26.863165+00:00
-- url     : https://prove2.me/submissions/d157ff28-534e-4575-9162-a6ff1696e8d2

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap

set_option autoImplicit false
open LiCriterion
open Complex Real
namespace LiCriterion
theorem _root_.solution (a b : ℝ) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by
  rw [sub_sq]
end LiCriterion
