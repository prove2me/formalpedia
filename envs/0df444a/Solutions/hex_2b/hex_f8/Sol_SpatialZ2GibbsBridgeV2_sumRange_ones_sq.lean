-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_ones_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:54:05.905357+00:00
-- url     : https://prove2.me/submissions/f27359c6-1783-436d-bcab-156625481697

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_be.hex_71.Thm_SpatialZ2GibbsBridgeV2_sumRange_const

open SpatialZ2GibbsBridgeV2

theorem solution (n : Nat) : sumRange n (fun _ => (1 : Int) * 1) = (n : Int) := by
  have h1 : (fun _ : Nat => (1 : Int) * 1) = (fun _ => 1) := rfl
  rw [h1, sumRange_const, Int.mul_one]
