-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.exists_evalB_iota_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:53.254738+00:00
-- url     : https://prove2.me/submissions/101eb353-7448-400e-81ca-b1734f718d86

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_ba.hex_89.Thm_GroundTheory_PAdicHodge_WAEval_exists_evalB_pow_mul_iota_eq
import Theorems.hex_e6.hex_6f.Thm_GroundTheory_PAdicHodge_WAEval_coe_pUnit
import Theorems.hex_47.hex_d6.Thm_GroundTheory_PAdicHodge_WAEval_evalB_iota_awayToExt
import Theorems.hex_ba.hex_48.Thm_GroundTheory_PAdicHodge_WAEval_extNorm_awayToExt_pUnit_zpow
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_1e.hex_90.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_evalB_toBDeRhamPlus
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
set_option maxHeartbeats 2000000
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (hρ : (p : ℝ)⁻¹ < ρ) {w : (𝓣).RobbaExt ρ} {c : ℤ}
    (hw : (𝓣).extNorm ρ (inversePRadius p hρ) w ≤ (p : ℝ) ^ (-c)) (m : ℕ) :
    ∃ y : AInf ℂ_[p] p, evalB ℂ_[p] p (m + 1) (iota p hρ w) =
      Ideal.Quotient.mk _ (((pUnit p ^ (c - m) : 𝔸ˣ) : 𝔸) * algebraMap _ 𝔸 y) := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = awayToExt p ρ ((pUnit p ^ (-c) : 𝔸ˣ) : 𝔸) * w := ⟨_, rfl⟩
  have hw₀n : (𝓣).extNorm ρ (inversePRadius p hρ) w₀ ≤ 1 := by
    rw [hw₀, (𝓣).extNorm_mul, extNorm_awayToExt_pUnit_zpow, neg_neg]
    calc (p : ℝ) ^ c * (𝓣).extNorm ρ (inversePRadius p hρ) w ≤ (p : ℝ) ^ c * (p : ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_left hw (zpow_nonneg hpos.le c)
      _ = 1 := by rw [← zpow_add₀ hpos.ne', add_neg_cancel, zpow_zero]
  obtain ⟨y, hy⟩ := exists_evalB_pow_mul_iota_eq hρ hw₀n m
  refine ⟨y, ?_⟩
  have hw' : w = awayToExt p ρ ((pUnit p ^ c : 𝔸ˣ) : 𝔸) * w₀ := by
    rw [hw₀, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, map_one, one_mul]
  have hpm : (p : 𝔹) ^ m = toBDeRhamPlus (normInteger ℂ_[p]) p ((pUnit p ^ (m : ℤ) : 𝔸ˣ) : 𝔸) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_pUnit]
    simp only [map_pow, map_natCast]
  rw [hpm, map_mul, evalB_toBDeRhamPlus (m + 1) ((pUnit p ^ (m : ℤ) : 𝔸ˣ) : 𝔸)] at hy
  have e : ((pUnit p ^ (c - m) : 𝔸ˣ) : 𝔸) =
      ((pUnit p ^ c : 𝔸ˣ) : 𝔸) * ((pUnit p ^ (-(m : ℤ)) : 𝔸ˣ) : 𝔸) := by
    rw [← Units.val_mul, ← zpow_add, sub_eq_add_neg]
  have hE : evalB ℂ_[p] p (m + 1) (iota p hρ w) =
      Ideal.Quotient.mk (𝔍 ^ (m + 1)) ((pUnit p ^ c : 𝔸ˣ) : 𝔸) *
        evalB ℂ_[p] p (m + 1) (iota p hρ w₀) := by
    rw [hw', map_mul, map_mul, evalB_iota_awayToExt]
  have hu : Ideal.Quotient.mk (𝔍 ^ (m + 1)) ((pUnit p ^ (-(m : ℤ)) : 𝔸ˣ) : 𝔸) *
      Ideal.Quotient.mk (𝔍 ^ (m + 1)) ((pUnit p ^ (m : ℤ) : 𝔸ˣ) : 𝔸) = 1 := by
    rw [← map_mul, zpow_neg, Units.inv_mul, map_one]
  rw [e, map_mul, map_mul, ← hy, hE, ← mul_assoc,
    mul_assoc (Ideal.Quotient.mk (𝔍 ^ (m + 1)) ((pUnit p ^ c : 𝔸ˣ) : 𝔸)), hu, mul_one]
end GroundTheory.PAdicHodge.WAEval
