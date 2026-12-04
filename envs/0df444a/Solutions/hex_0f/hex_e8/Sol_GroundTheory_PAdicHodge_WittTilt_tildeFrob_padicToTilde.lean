-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.tildeFrob_padicToTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:52.053913+00:00
-- url     : https://prove2.me/submissions/99e2f240-d8ac-4592-b99a-01725a5840b9

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_e3.hex_50.Thm_GroundTheory_PAdicHodge_WittTilt_tildeFrob_wittFpbarToTilde
import Theorems.hex_06.hex_0f.Thm_GroundTheory_PAdicHodge_WittTilt_frobFrac_padicToWFrac
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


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
theorem _root_.solution (q : ℚ_[p]) :
    (frob ℂ_[p] p).tildeFrob (padicToTilde p q) = padicToTilde p q := by
  rw [padicToTilde, RingHom.comp_apply, tildeFrob_wittFpbarToTilde, frobFrac_padicToWFrac]
end GroundTheory.PAdicHodge.WittTilt
