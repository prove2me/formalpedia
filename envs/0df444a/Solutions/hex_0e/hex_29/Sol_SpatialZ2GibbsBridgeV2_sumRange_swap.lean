-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:53:38.0732+00:00
-- url     : https://prove2.me/submissions/66480a04-032e-4038-ab89-ff09e06e0ebf

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_35.hex_21.Thm_SpatialZ2GibbsBridgeV2_sumRange_add
import Theorems.hex_9f.hex_73.Thm_SpatialZ2GibbsBridgeV2_sumRange_zero

open SpatialZ2GibbsBridgeV2

theorem solution (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero n).symm
  | succ m ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add n (fun j => sumRange m (fun i => f i j)) (fun j => f m j)]
