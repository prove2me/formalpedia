-- Prove2me | solution 1 for Nikodym.LowerBound.idealOfVars_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:40:44.234601+00:00
-- url     : https://prove2.me/submissions/0f364a1a-e7f6-4d75-b807-c56df2deafc5

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_02.hex_5a.Thm_Nikodym_LowerBound_idealOfVars_isMaximal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution : idealOfVars (Fin d) K ≠ ⊤ :=
  idealOfVars_isMaximal.ne_top
end Nikodym.LowerBound
