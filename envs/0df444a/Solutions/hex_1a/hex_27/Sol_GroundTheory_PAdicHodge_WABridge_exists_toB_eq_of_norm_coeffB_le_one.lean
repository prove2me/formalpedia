-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_toB_eq_of_norm_coeffB_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:10:19.324545+00:00
-- url     : https://prove2.me/submissions/55fdcb6c-4bf1-4b8d-b21d-89d527828701

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_a0.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_eq_zero_of_mul_pow
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_2d.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_num_spec
import Theorems.hex_e6.hex_6f.Thm_GroundTheory_PAdicHodge_WAEval_coe_pUnit
import Theorems.hex_d7.hex_e7.Thm_GroundTheory_PAdicHodge_WittTilt_toB_algebraMap
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {b : (𝓣).B} (hb : ∀ n, ‖(𝓣).coeffB b n‖ ≤ 1) :
    ∃ s : 𝔸, toB ℂ_[p] p s = b := by
  have hnum := (𝓣).num_spec b
  have hcoeff := (𝓣).coeffB_eq hnum
  have hint : (𝓣).num b ∈ (𝓣).int := (𝓣).mem_int_iff.2 fun n => by
    have h := hb ((n : ℤ) - ((𝓣).den b : ℤ))
    rw [hcoeff] at h
    simp only [sub_add_cancel] at h
    simpa [TeichLift.zcoeff] using h
  obtain ⟨x, hx⟩ := hint
  refine ⟨algebraMap _ 𝔸 x * ((pUnit p ^ (-((𝓣).den b : ℤ)) : 𝔸ˣ) : 𝔸), ?_⟩
  have hu : toB ℂ_[p] p ((pUnit p ^ (-((𝓣).den b : ℤ)) : 𝔸ˣ) : 𝔸) *
      algebraMap _ (𝓣).B (𝓣).π ^ (𝓣).den b = 1 := by
    have e : algebraMap _ (𝓣).B (𝓣).π ^ (𝓣).den b =
        toB ℂ_[p] p ((pUnit p ^ (((𝓣).den b : ℕ) : ℤ) : 𝔸ˣ) : 𝔸) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_pUnit, map_pow, toB_algebraMap, map_natCast]
      rfl
    rw [e, ← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
  have h2 : (toB ℂ_[p] p (algebraMap _ 𝔸 x * ((pUnit p ^ (-((𝓣).den b : ℤ)) : 𝔸ˣ) : 𝔸)) - b) *
      algebraMap _ (𝓣).B (𝓣).π ^ (𝓣).den b = 0 := by
    rw [sub_mul, map_mul, mul_assoc, hu, mul_one, hnum, toB_algebraMap, hx, sub_self]
  exact sub_eq_zero.1 ((𝓣).eq_zero_of_mul_pow h2)
end GroundTheory.PAdicHodge.WABridge
