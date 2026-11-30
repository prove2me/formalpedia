-- Prove2me | solution 1 for N4Code.swap01_apply2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:19.223993+00:00
-- url     : https://prove2.me/submissions/b4583efb-f5ca-47b5-bc81-b6614acc6543

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swap01 2 = (2 : Fin 4) := by decide
end N4Code
