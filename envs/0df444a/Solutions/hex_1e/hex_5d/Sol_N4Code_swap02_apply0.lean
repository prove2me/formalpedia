-- Prove2me | solution 1 for N4Code.swap02_apply0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:51.931845+00:00
-- url     : https://prove2.me/submissions/1fed8d38-5b43-4121-831d-ce6f3394a86d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swap02 0 = (2 : Fin 4) := by decide
end N4Code
