-- Prove2me | solution 3 for Hadamard668.baseListTable_1_1_2_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:04:24.332484+00:00
-- url     : https://prove2.me/submissions/afdf7d3e-a792-4f98-8ed5-9663a2d61994

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 1 1 2 false = baseExpectedTable 1 1 2 false := by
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
