-- Prove2me | solution 3 for Hadamard668.corePairList_0_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:17.874632+00:00
-- url     : https://prove2.me/submissions/7231473b-dfa2-4b09-91d0-54b355ae63ef

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : corePairCheckList 0 2 = true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold corePairCheckList; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
