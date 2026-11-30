-- Prove2me | solution 1 for N4Code.flip35_involutive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:36.164963+00:00
-- url     : https://prove2.me/submissions/9f1f4831-72b5-4607-8a78-161bb61f0df8

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    flip35 (flip35 y) = y := by
  funext t
  by_cases ht : t.val < n3 + n5 <;> simp [flip35, ht]
end N4Code
