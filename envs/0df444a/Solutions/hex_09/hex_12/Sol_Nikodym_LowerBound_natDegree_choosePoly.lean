-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_choosePoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:28:01.454108+00:00
-- url     : https://prove2.me/submissions/bc196535-330d-4ad5-b21d-b361985d3ae5

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (d : ℕ) : (choosePoly d).natDegree = d := by
  rw [choosePoly, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr d.factorial_ne_zero)),
    natDegree_comp, ascPochhammer_natDegree, ← C_1, natDegree_X_add_C, mul_one]
end Nikodym.LowerBound
