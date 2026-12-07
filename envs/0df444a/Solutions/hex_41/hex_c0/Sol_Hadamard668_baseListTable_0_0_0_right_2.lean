-- Prove2me | solution 2 for Hadamard668.baseListTable_0_0_0_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:35:34.477285+00:00
-- url     : https://prove2.me/submissions/d3fc5c33-1d4d-4959-b353-38a5712f3f86

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 0 0 0 true = baseExpectedTable 0 0 0 true := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
