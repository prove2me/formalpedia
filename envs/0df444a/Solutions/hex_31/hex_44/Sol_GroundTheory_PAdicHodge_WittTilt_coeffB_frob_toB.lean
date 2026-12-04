-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.coeffB_frob_toB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:15:55.004429+00:00
-- url     : https://prove2.me/submissions/df766c0e-5db4-491f-9723-e1a102c9b755

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_6e.hex_b6.Thm_GroundTheory_PAdicHodge_WittTilt_zcoeff_frob
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_d7.hex_e7.Thm_GroundTheory_PAdicHodge_WittTilt_toB_algebraMap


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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (b : (teichLift K p).B) (k : ℤ) :
    (teichLift K p).coeffB ((frob K p).toB b) k = (teichLift K p).coeffB b k ^ p := by
  obtain ⟨N, x, hx⟩ := IsLocalization.Away.surj (teichLift K p).π b
  have h' : (frob K p).toB b * algebraMap _ (teichLift K p).B (teichLift K p).π ^ N =
      algebraMap _ (teichLift K p).B ((frob K p).φ x) := by
    have := congrArg (frob K p).toB hx
    rwa [map_mul, map_pow, TeichLift.TeichFrob.toB_algebraMap, TeichLift.TeichFrob.toB_algebraMap,
      (frob K p).φ_π, frob_u, mul_one] at this
  rw [(teichLift K p).coeffB_eq h', (teichLift K p).coeffB_eq hx]
  exact zcoeff_frob x _
end GroundTheory.PAdicHodge.WittTilt
