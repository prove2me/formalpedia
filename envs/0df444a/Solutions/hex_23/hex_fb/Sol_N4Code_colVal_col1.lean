-- Prove2me | solution 1 for N4Code.colVal_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:16:31.64141+00:00
-- url     : https://prove2.me/submissions/d027a32e-038e-4c33-b5c2-d5137db70114

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : colVal col1 = 1 := by decide
end N4Code
