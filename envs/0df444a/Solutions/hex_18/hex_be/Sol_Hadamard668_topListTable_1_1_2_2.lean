-- Prove2me | solution 2 for Hadamard668.topListTable_1_1_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:00.179666+00:00
-- url     : https://prove2.me/submissions/e647e899-658e-4211-bcdf-97d8b9425bf0

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 1 1 2 = topExpectedTable 1 1 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
