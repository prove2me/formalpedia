-- Prove2me | solution 1 for Hadamard668.topCoreDistance_334
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:20:20.031639+00:00
-- url     : https://prove2.me/submissions/650110a8-678a-4c1c-a54f-754e34eea8ca

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_64.hex_61.Thm_Hadamard668_topCoreList_check


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t a i : Nat}
    (ht : t < 4) (ha : a < 4) (hi : i < 166) :
    topCoreDistanceList t a i = 334 := by
  have houter := (List.all_eq_true.mp topCoreList_check) t (by simp [ht])
  have hrow := (List.all_eq_true.mp houter) a (by simp [ha])
  have hcell := (List.all_eq_true.mp hrow) i (by simp [hi])
  norm_num at hcell
  exact hcell
end Hadamard668
