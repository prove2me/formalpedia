-- Prove2me | solution 1 for N4Code.universalEqual_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:35.443745+00:00
-- url     : https://prove2.me/submissions/956074d5-9cd4-4267-be0c-6926f151b879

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
theorem _root_.solution {n : ℕ} {C₁ C₂ C₃ : Code n} (h12 : UniversalEqual C₁ C₂)
    (h23 : UniversalEqual C₂ C₃) : UniversalEqual C₁ C₃ := by
  intro ε h0 h1
  exact (h12 ε h0 h1).trans (h23 ε h0 h1)
end N4Code
