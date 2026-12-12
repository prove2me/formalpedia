-- Prove2me | solution 1 for LiebMarcus.thm_permGInt_3x3_lieb12_bridge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:41:41.215838+00:00
-- url     : https://prove2.me/submissions/5bf3f5b1-e0b7-44d9-97ed-5a4aac975ae8

import Mathlib
import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (D : Int) (b1 b2 c : GInt) :
    let zD : GInt := ⟨D, 0⟩
    let H : List (List GInt) :=
      [ [zD, GInt.conj b1, GInt.conj b2],
        [b1, zD, c],
        [b2, GInt.conj c, zD] ]
    let C : List (List GInt) :=
      [ [zD, c],
        [GInt.conj c, zD] ]
    (permGInt H).re - D * (permGInt C).re =
      D * (b1.normSq + b2.normSq) + 2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re := by
  intro zD H C
  simp [H, C, zD, permGInt, permGIntFuel, permGIntLoop, removeCol, dropIdx, GInt.mul, GInt.add, GInt.conj, GInt.normSq]
  ring
