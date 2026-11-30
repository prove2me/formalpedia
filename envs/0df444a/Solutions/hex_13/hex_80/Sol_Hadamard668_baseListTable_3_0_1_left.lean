-- Prove2me | solution 1 for Hadamard668.baseListTable_3_0_1_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T20:13:07.100707+00:00
-- url     : https://prove2.me/submissions/c6c98c97-806c-4d0b-a338-43b4c2e50c4f

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution :
    baseListTable 3 0 1 false = baseExpectedTable 3 0 1 false := by
  decide
end Hadamard668
