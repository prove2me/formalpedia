-- Prove2me | solution 2 for Hadamard668.topListTable_3_1_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:59.100093+00:00
-- url     : https://prove2.me/submissions/a5c6066a-7246-4284-a6d3-9b89cda4e04d

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 3 1 0 = topExpectedTable 3 1 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
