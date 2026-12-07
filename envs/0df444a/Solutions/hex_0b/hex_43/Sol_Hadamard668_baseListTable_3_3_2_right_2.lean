-- Prove2me | solution 2 for Hadamard668.baseListTable_3_3_2_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:07:53.954548+00:00
-- url     : https://prove2.me/submissions/096a2d5f-d4e8-4b55-8ccc-ce2fa97a9693

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 3 3 2 true = baseExpectedTable 3 3 2 true := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
