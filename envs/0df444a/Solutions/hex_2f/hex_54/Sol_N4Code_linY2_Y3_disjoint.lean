-- Prove2me | solution 1 for N4Code.linY2_Y3_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:11.19202+00:00
-- url     : https://prove2.me/submissions/237fff9c-c571-46d4-bc74-815d62cfc647

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f3.hex_21.Thm_N4Code_gY2_gY3_disjoint

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY2 C t y ∧ linY3 C t y) :=
  gY2_gY3_disjoint (linO C) (linP C) t y
end N4Code
