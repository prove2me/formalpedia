-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:30.876546+00:00
-- url     : https://prove2.me/submissions/c0a66fc3-88ac-4987-b1ce-b6d16bcb149a

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_e0.hex_07.Thm_Nikodym_LowerBound_eval_surjective

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → K) : (pointIdeal x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (eval_surjective x)
end Nikodym.LowerBound
