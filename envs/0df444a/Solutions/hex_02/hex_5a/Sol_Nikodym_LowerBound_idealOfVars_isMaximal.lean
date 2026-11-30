-- Prove2me | solution 1 for Nikodym.LowerBound.idealOfVars_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:33:41.079133+00:00
-- url     : https://prove2.me/submissions/0a88706e-a5fa-4ee1-bd30-e0e2e544099f

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_41.hex_41.Thm_Nikodym_LowerBound_pointIdeal_isMaximal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution : (idealOfVars (Fin d) K).IsMaximal :=
  pointIdeal_zero (K := K) (d := d) ▸ pointIdeal_isMaximal 0
end Nikodym.LowerBound
