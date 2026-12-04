-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.exists_wittFpbarToB_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:05:34.911492+00:00
-- url     : https://prove2.me/submissions/e7f6cea1-e1af-466b-adc3-76fae04d8436

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_4c.hex_d8.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_zpow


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
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (x : WFrac p) (hx : x ≠ 0) :
    ∃ (n : ℤ) (u : W̄ˣ), wittFpbarToB p x = (((𝓣).piB ^ n : ((𝓣).B)ˣ) : (𝓣).B) *
      algebraMap (WC p) (𝓣).B (wittFpbarToWC p u) := by
  obtain ⟨n, u, rfl⟩ := exists_eq_zpow_mul x hx
  refine ⟨n, u, ?_⟩
  have hP : IsUnit (algebraMap W̄ (WFrac p) p) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective W̄ (WFrac p))).2
      (WittVector.irreducible p).ne_zero).isUnit
  have e1 : (algebraMap W̄ (WFrac p) p) ^ n = ((hP.unit ^ n : (WFrac p)ˣ) : WFrac p) := by
    rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
  have e2 : Units.map (wittFpbarToB p : WFrac p →* (𝓣).B) hP.unit = (𝓣).piB := by
    ext
    rw [Units.coe_map, IsUnit.unit_spec, MonoidHom.coe_coe, wittFpbarToB_p, TeichLift.piB_val]
  rw [map_mul, e1, wittFpbarToB_algebraMap, ← e2, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]
end GroundTheory.PAdicHodge.WittTilt
