-- Prove2me | solution 1 for LiebMarcus.gint_normSq_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:42:13.253846+00:00
-- url     : https://prove2.me/submissions/8b8b1e81-2ef6-43ed-aaf7-63532e5a79a0

import Mathlib
import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (x y : GInt) :
    (GInt.mul x y).normSq = x.normSq * y.normSq := by
  simp only [GInt.mul, GInt.normSq]; ring
