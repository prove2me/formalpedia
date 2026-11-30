-- Prove2me | solution 1 for Nikodym.LowerBound.affineHilbertPoly_eq_evPoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:03:38.354762+00:00
-- url     : https://prove2.me/submissions/c0f6d1ec-0b3e-4c2d-b837-e297eb73ed92

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    affineHilbertPoly I = evPoly (hilbert I) :=
  rfl
end Nikodym.LowerBound
