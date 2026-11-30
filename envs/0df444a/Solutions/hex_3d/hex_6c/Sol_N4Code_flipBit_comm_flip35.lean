-- Prove2me | solution 1 for N4Code.flipBit_comm_flip35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:36.717034+00:00
-- url     : https://prove2.me/submissions/7c5967d4-318e-432d-b083-9571f8d26436

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (t : Fin (n3 + n5 + n6))
    (ht : t.val < n3 + n5) (y : Word (n3 + n5 + n6)) :
    flipBit t (flip35 y) = flip35 (flipBit t y) := by
  funext u
  by_cases hu : u = t
  · subst u
    simp [flipBit, flip35, ht]
  · by_cases hu35 : u.val < n3 + n5
    · simp [flipBit, flip35, hu, hu35]
    · simp [flipBit, flip35, hu, hu35]
end N4Code
