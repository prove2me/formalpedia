-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:43.227436+00:00
-- url     : https://prove2.me/submissions/449f038d-4fb1-4d2a-b4ff-57919f64d493

import Definitions.hex_1b.hex_0b.Def_Scott1976_DataTypesAsLattices_Computability
import Definitions.hex_13.hex_42.Def_Scott1976_DataTypesAsLattices_Enumeration
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution (v : ℕ → ℕ) (n : ℕ) :
    recNat v n = applyNat (v n) (num (v n)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
