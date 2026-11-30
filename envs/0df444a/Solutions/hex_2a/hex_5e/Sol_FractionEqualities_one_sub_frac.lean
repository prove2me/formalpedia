-- Prove2me | solution 1 for FractionEqualities.one_sub_frac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:38.36361+00:00
-- url     : https://prove2.me/submissions/c0b9c91a-3ac5-427f-9f55-fc3ba5c30ce4

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities

set_option autoImplicit true
open FractionEqualities
namespace FractionEqualities
theorem _root_.solution {a b : ℝ} (hb : b + 1 ≠ 0) : (1 - (a + 1)/(b+1)) = (b - a) / (b + 1) := by
  field_simp [hb]
  ring
end FractionEqualities
