-- Prove2me | solution 1 for N4Code.col1_bit2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:40.285923+00:00
-- url     : https://prove2.me/submissions/6f52deaa-c233-4990-b187-549d4dd9452e

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : colBit ⟨2, by decide⟩ col1 = false := by decide
end N4Code
