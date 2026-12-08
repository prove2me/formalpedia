-- Prove2me | solution 3 for Hadamard668.baseListTable_2_3_0_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:04:22.439563+00:00
-- url     : https://prove2.me/submissions/35fbbaa0-9621-4fd7-8304-8fefd8318997

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 2 3 0 false = baseExpectedTable 2 3 0 false := by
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
  | (try unfold baseListTable; try unfold false; try unfold baseExpectedTable; first | rfl | ring | abel | norm_num | simp_all | grind)
