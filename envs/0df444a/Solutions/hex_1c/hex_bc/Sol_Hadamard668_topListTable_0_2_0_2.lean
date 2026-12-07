-- Prove2me | solution 2 for Hadamard668.topListTable_0_2_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:00.65773+00:00
-- url     : https://prove2.me/submissions/f8ac8bfc-c145-466d-8b35-ce96804a15eb

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 0 2 0 = topExpectedTable 0 2 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
