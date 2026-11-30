-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.coprimeRat_one_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:35:55.103601+00:00
-- url     : https://prove2.me/submissions/185cdeaa-f6ca-44b8-9593-7898ded7abee

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] (ϖ : O)
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution (f : PowerSeries O) : CoprimeRat ϖ f 1 :=
  ⟨0, 0, 1, by simp⟩
end Formalism.ExponentWindows.TwoDown
