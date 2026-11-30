-- Prove2me | solution 1 for N4Code.linY1_Y2_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:31.989825+00:00
-- url     : https://prove2.me/submissions/bfdcae84-cfd0-47e0-8220-3e840118cb4e

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b3.hex_2f.Thm_N4Code_gY1_gY2_disjoint

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY1 C t y ∧ linY2 C t y) :=
  gY1_gY2_disjoint (linO C) (linP C) t y
end N4Code
