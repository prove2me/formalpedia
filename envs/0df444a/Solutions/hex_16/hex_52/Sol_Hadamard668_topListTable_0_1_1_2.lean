-- Prove2me | solution 2 for Hadamard668.topListTable_0_1_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:01.011156+00:00
-- url     : https://prove2.me/submissions/3a4e86d1-e135-4ece-95b7-07eef98e8447

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 0 1 1 = topExpectedTable 0 1 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
