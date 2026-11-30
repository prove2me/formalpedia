-- Prove2me | solution 1 for N4Code.universalStrictBetter_of_better_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:19.220119+00:00
-- url     : https://prove2.me/submissions/7c4c0d36-ca93-4f78-9dab-23ee9d6fca3d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {A B C : Code n}
    (hAB : UniversalStrictBetter A B) (hBC : UniversalBetter B C) :
    UniversalStrictBetter A C := by
  intro ε h0 h1
  exact lt_of_le_of_lt (hBC ε h0 h1) (hAB ε h0 h1)
end N4Code
