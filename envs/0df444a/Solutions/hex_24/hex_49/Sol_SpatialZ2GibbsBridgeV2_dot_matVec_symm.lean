-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.dot_matVec_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:55:40.535078+00:00
-- url     : https://prove2.me/submissions/32500157-7c56-4ae7-b85f-49a3c7302c6f

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_62.hex_88.Thm_SpatialZ2GibbsBridgeV2_sumRange_congr
import Theorems.hex_5f.hex_27.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_left
import Theorems.hex_91.hex_bd.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_right
import Theorems.hex_0e.hex_29.Thm_SpatialZ2GibbsBridgeV2_sumRange_swap

open SpatialZ2GibbsBridgeV2

theorem solution (d : Nat) (K : Nat → Nat → Int)
    (hSym : ∀ i j, K i j = K j i) (u v : Nat → Int) :
    dot d u (matVec d K v) = dot d (matVec d K u) v := by
  simp only [dot, matVec]
  calc
    sumRange d (fun i => u i * sumRange d (fun j => K i j * v j))
        = sumRange d (fun i => sumRange d (fun j => u i * (K i j * v j))) := by
          apply sumRange_congr
          intro i _
          exact (sumRange_mul_left d (u i) (fun j => K i j * v j)).symm
    _ = sumRange d (fun j => sumRange d (fun i => u i * (K i j * v j))) := sumRange_swap d d _
    _ = sumRange d (fun j => sumRange d (fun i => (K j i * u i) * v j)) := by
          apply sumRange_congr
          intro j _
          apply sumRange_congr
          intro i _
          rw [hSym i j, Int.mul_comm (u i) (K j i * v j), Int.mul_assoc (K j i) (v j) (u i),
              Int.mul_comm (v j) (u i), ← Int.mul_assoc (K j i) (u i) (v j)]
    _ = sumRange d (fun j => sumRange d (fun i => K j i * u i) * v j) := by
          apply sumRange_congr
          intro j _
          exact sumRange_mul_right d (v j) (fun i => K j i * u i)
