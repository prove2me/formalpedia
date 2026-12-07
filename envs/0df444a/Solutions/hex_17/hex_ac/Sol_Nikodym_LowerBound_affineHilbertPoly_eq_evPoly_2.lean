-- Prove2me | solution 2 for Nikodym.LowerBound.affineHilbertPoly_eq_evPoly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:20.019578+00:00
-- url     : https://prove2.me/submissions/0bc33ce0-00d1-4087-b54f-6a31372fcb67

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
theorem solution (I : Ideal (MvPolynomial (Fin d) K)) :
    affineHilbertPoly I = evPoly (hilbert I) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
