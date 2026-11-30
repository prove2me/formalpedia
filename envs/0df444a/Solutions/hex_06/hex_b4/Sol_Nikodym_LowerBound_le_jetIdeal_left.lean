-- Prove2me | solution 1 for Nikodym.LowerBound.le_jetIdeal_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:38.864839+00:00
-- url     : https://prove2.me/submissions/950e1fc9-c843-476b-8196-932fb0a8f719

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution : I ≤ jetIdeal I x r := le_sup_left
end Nikodym.LowerBound
