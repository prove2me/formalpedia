-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.lemma4_of_one_sided
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:45.095645+00:00
-- url     : https://prove2.me/submissions/0a62e137-392f-4b80-9db8-8a9c95ec41c9

import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa CD Csz : ℝ) (h : OneSidedLemma4 D CLa CD Csz) : Conclusion6 D CLa CD Csz := by
  intro p n' r K _ _ _ _ O _ _ _ _ S hO hH Fr L₁ N₁ G' hV hT deg a Y c0 c'' cStar Dd hII c' g hg n obd xi dd hxi hdd
    mon hmon hmonT o ho
  refine h p n' r K O S hO hH Fr L₁ N₁ G' hV hT deg a Y c0 c'' cStar Dd hII g hg n obd xi dd hxi ?_ mon hmon hmonT o ho
  intro j hj x hx hw
  have := (abs_le.1 (hdd j hj x hx hw)).2
  linarith
end Formalism.MainNotions.TestSideCounting
