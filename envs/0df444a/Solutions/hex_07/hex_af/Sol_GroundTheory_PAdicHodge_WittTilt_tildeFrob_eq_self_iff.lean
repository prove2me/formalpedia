-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.tildeFrob_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:38.859029+00:00
-- url     : https://prove2.me/submissions/15c783d5-8d72-4240-aa99-7fa42bdac9e8

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_10.hex_b4.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToTilde_eq_tildeOf
import Theorems.hex_74.hex_6e.Thm_GroundTheory_PAdicHodge_WittTilt_padicToWFrac_padicInt
import Theorems.hex_0f.hex_e8.Thm_GroundTheory_PAdicHodge_WittTilt_tildeFrob_padicToTilde
import Theorems.hex_1d.hex_ea.Thm_GroundTheory_PAdicHodge_WittTilt_exists_padicInt_of_frob_eq
import Theorems.hex_1b.hex_dc.Thm_GroundTheory_PAdicHodge_WittTilt_val_piB_zpow
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_d3.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_eq_zpow_mul_of_fixed
import Theorems.hex_09.hex_de.Thm_GroundTheory_PAdicHodge_TeichLift_tildeOf_congr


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
open PhiGamma EigenWitt Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (x : (𝓣).RobbaTilde) :
    (frob ℂ_[p] p).tildeFrob x = x ↔ ∃ q : ℚ_[p], x = padicToTilde p q := by
  refine ⟨fun hx => ?_, fun ⟨q, hq⟩ => hq ▸ tildeFrob_padicToTilde q⟩
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, map_zero]⟩
  have hzφ : (frob ℂ_[p] p).φ ((𝓣).π * 1) = (𝓣).π * 1 := by
    rw [mul_one, (frob ℂ_[p] p).φ_π, frob_u, mul_one]
  obtain ⟨c, u, -, -, hφu, h, rfl⟩ := (frob ℂ_[p] p).exists_eq_zpow_mul_of_fixed
    (by rw [frob_a]; exact one_pos) (one_mem _) (by rw [map_one, norm_one]) hzφ hx0 hx
  obtain ⟨z, rfl⟩ := exists_padicInt_of_frob_eq hφu
  refine ⟨(p : ℚ_[p]) ^ c * algebraMap ℤ_[p] ℚ_[p] z, ?_⟩
  rw [padicToTilde, RingHom.comp_apply, wittFpbarToTilde_eq_tildeOf]
  apply (𝓣).tildeOf_congr
  rw [map_mul, map_zpow₀, map_natCast, padicToWFrac_padicInt, ← map_natCast (algebraMap W̄ (WFrac p)),
    wittFpbarToB_zpow_mul, val_piB_zpow, map_one, mul_one]
end GroundTheory.PAdicHodge.WittTilt
