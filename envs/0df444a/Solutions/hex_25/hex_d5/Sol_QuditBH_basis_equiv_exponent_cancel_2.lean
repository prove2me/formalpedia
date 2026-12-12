-- Prove2me | solution 2 for QuditBH.basis_equiv_exponent_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:59:33.550666+00:00
-- url     : https://prove2.me/submissions/d16ca9c1-7326-413e-ad0c-0a27d5023574

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (d : Nat) : (d + 1) - d = 1 := by
  omega
