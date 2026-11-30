-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:37:50.432267+00:00
-- url     : https://prove2.me/submissions/1badda63-85bd-4e68-9936-9a525478d473

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_41.hex_41.Thm_Nikodym_LowerBound_pointIdeal_isMaximal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → K) : (pointIdeal x).IsPrime :=
  (pointIdeal_isMaximal x).isPrime
end Nikodym.LowerBound
