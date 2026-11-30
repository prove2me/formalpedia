-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:08:21.198637+00:00
-- url     : https://prove2.me/submissions/fb50f52c-0e9b-4bf5-a4bc-f4b5fcf6186f

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_41.hex_41.Thm_Nikodym_LowerBound_pointIdeal_isMaximal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → K) : pointIdeal x ≠ ⊤ :=
  (pointIdeal_isMaximal x).ne_top
end Nikodym.LowerBound
