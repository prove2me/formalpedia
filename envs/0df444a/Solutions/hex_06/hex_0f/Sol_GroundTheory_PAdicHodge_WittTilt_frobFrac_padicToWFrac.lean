-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.frobFrac_padicToWFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:07:22.014505+00:00
-- url     : https://prove2.me/submissions/5beb429c-0deb-4fa9-80b7-7c926c752c8e

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_a2.hex_08.Thm_GroundTheory_PAdicHodge_WittTilt_frobFrac_algebraMap
import Theorems.hex_74.hex_6e.Thm_GroundTheory_PAdicHodge_WittTilt_padicToWFrac_padicInt
import Theorems.hex_62.hex_e0.Thm_GroundTheory_PAdicHodge_EigenWitt_frobenius_padicIntToWittFpbar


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
theorem _root_.solution (q : ℚ_[p]) : frobFrac p (padicToWFrac p q) = padicToWFrac p q := by
  have : (frobFrac p).comp (padicToWFrac p) = padicToWFrac p :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun z => by
      show frobFrac p (padicToWFrac p (algebraMap ℤ_[p] ℚ_[p] z)) =
        padicToWFrac p (algebraMap ℤ_[p] ℚ_[p] z)
      rw [padicToWFrac_padicInt, frobFrac_algebraMap, frobenius_padicIntToWittFpbar])
  exact RingHom.congr_fun this q
end GroundTheory.PAdicHodge.WittTilt
