-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.frac_of_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:01:54.421974+00:00
-- url     : https://prove2.me/submissions/da2520be-f11a-45f4-a603-cfcf8515deed

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (v : X.Pl) : IsFractionRing X.G.O X.G.Kf := by
  exact (X.G.P.setting v).frac_O
end Formalism.MainNotions.FormalGroupSystem.Pf
