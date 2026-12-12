-- Prove2me | solution 1 for QuditBH.basis_equiv_exponent_cancel
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:16.700645+00:00
-- url     : https://prove2.me/submissions/d4444728-f448-4745-94b2-34d6db49db0d

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (d : Nat) : (d + 1) - d = 1 := by
  omega
