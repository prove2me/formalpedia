-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.wittFpbarToTilde_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:08:53.417481+00:00
-- url     : https://prove2.me/submissions/c0b19a71-d678-4bc4-8a34-e5dd5ab4d99b

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_d9.hex_02.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToB_injective
import Theorems.hex_a2.hex_54.Thm_GroundTheory_PAdicHodge_TeichLift_edagToTilde_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
open PhiGamma EigenWitt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution : Function.Injective (wittFpbarToTilde p) :=
  (𝓣).edagToTilde_injective.comp fun _ _ h => wittFpbarToB_injective (congrArg Subtype.val h)
end GroundTheory.PAdicHodge.WittTilt
