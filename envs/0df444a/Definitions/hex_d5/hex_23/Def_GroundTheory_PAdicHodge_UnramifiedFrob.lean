-- Prove2me | Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
-- name    : GroundTheory_PAdicHodge_UnramifiedFrob
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T23:55:44.514681+00:00
-- url     : https://prove2.me/theorems/d523ee5f-1d01-5716-a810-dedefc759d87
-- title:
--   Unramified Frob
-- statement:
--   Definitions and structural lemmas for Unramified Frob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean

import Mathlib
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Theorems.hex_50.hex_98.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_exists_norm_eq_zpow
import Theorems.hex_6f.hex_24.Thm_GroundTheory_PAdicHodge_ACris_bCrisPlus_fixed
import Theorems.hex_df.hex_63.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_gal_smul
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_81.hex_66.Thm_GroundTheory_PAdicHodge_ACris_isACrisFraction_of_mem
import Theorems.hex_5f.hex_76.Thm_GroundTheory_PAdicHodge_ACris_norm_p_algCl_lt_one
import Theorems.hex_9b.hex_d4.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_gal_smul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_73.hex_55.Thm_GroundTheory_PAdicHodge_gal_smul_algClToBdR
import Theorems.hex_91.hex_47.Thm_GroundTheory_PAdicHodge_mem_maxUnramified
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
namespace GroundTheory.PAdicHodge
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
local notation "K₀" => maxUnramified p K
theorem gal_smul_algebraMap_maxUnramified (σ : Gal(PadicAlgCl p/K)) (k : K₀) :
    σ • algebraMap K₀ (BCrisPlus ℂ_[p] p) k = algebraMap K₀ (BCrisPlus ℂ_[p] p) k := by
  apply iotaPlus_injective (K := ℂ_[p]) (p := p)
  rw [iotaPlus_gal_smul, iotaPlus_algebraMap_maxUnramified, gal_smul_algClToBdR]
  congr 1
  exact σ.commutes ⟨(k : PadicAlgCl p), (mem_maxUnramified.1 k.2).1⟩
theorem algebraMap_maxUnramified_padic (q : ℚ_[p]) :
    algebraMap K₀ (BCrisPlus ℂ_[p] p) (algebraMap ℚ_[p] K₀ q) =
      algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q := by
  apply iotaPlus_injective (K := ℂ_[p]) (p := p)
  rw [iotaPlus_algebraMap_maxUnramified, iotaPlus_algebraMap_padic, IntermediateField.coe_algebraMap_apply,
    AlgHom.commutes]
theorem algebraMap_maxUnramified_injective :
    Function.Injective (algebraMap K₀ (BCrisPlus ℂ_[p] p)) := by
  intro a b h
  have h' := congrArg (iotaPlus ℂ_[p] p) h
  rw [iotaPlus_algebraMap_maxUnramified, iotaPlus_algebraMap_maxUnramified] at h'
  exact Subtype.ext ((algClToBdR p).injective h')
section Frob
variable [FiniteDimensional ℚ_[p] K]
instance finiteDimensional_padic_maxUnramified : FiniteDimensional ℚ_[p] K₀ :=
  FiniteDimensional.of_injective
    (IntermediateField.inclusion (inf_le_left : maxUnramified p K ≤ K)).toLinearMap
    (IntermediateField.inclusion (inf_le_left : maxUnramified p K ≤ K)).injective
theorem exists_phiPlus_algebraMap_maxUnramified (k : K₀) :
    ∃ k' : K₀, phiPlus ℂ_[p] p (algebraMap K₀ (BCrisPlus ℂ_[p] p) k) =
      algebraMap K₀ (BCrisPlus ℂ_[p] p) k' := by
  obtain ⟨k₁, hk₁, h⟩ := bCrisPlus_fixed (K := K) (phiPlus ℂ_[p] p (algebraMap K₀ _ k)) fun σ => by
    rw [← phiPlus_gal_smul, gal_smul_algebraMap_maxUnramified]
  refine ⟨⟨k₁, hk₁⟩, iotaPlus_injective (K := ℂ_[p]) (p := p) ?_⟩
  rw [h, iotaPlus_algebraMap_maxUnramified]
def maxUnramifiedFrobeniusFun (k : K₀) : K₀ := (exists_phiPlus_algebraMap_maxUnramified K k).choose
theorem phiPlus_algebraMap_maxUnramifiedFrobeniusFun (k : K₀) :
    phiPlus ℂ_[p] p (algebraMap K₀ (BCrisPlus ℂ_[p] p) k) =
      algebraMap K₀ (BCrisPlus ℂ_[p] p) (maxUnramifiedFrobeniusFun K k) :=
  (exists_phiPlus_algebraMap_maxUnramified K k).choose_spec
def maxUnramifiedFrobeniusHom : K₀ →ₐ[ℚ_[p]] K₀ where
  toFun := maxUnramifiedFrobeniusFun K
  map_one' := algebraMap_maxUnramified_injective K (by
    rw [← phiPlus_algebraMap_maxUnramifiedFrobeniusFun]; simp only [map_one])
  map_mul' a b := algebraMap_maxUnramified_injective K (by
    rw [← phiPlus_algebraMap_maxUnramifiedFrobeniusFun, map_mul, map_mul, map_mul, phiPlus_algebraMap_maxUnramifiedFrobeniusFun,
      phiPlus_algebraMap_maxUnramifiedFrobeniusFun])
  map_zero' := algebraMap_maxUnramified_injective K (by
    rw [← phiPlus_algebraMap_maxUnramifiedFrobeniusFun]; simp only [map_zero])
  map_add' a b := algebraMap_maxUnramified_injective K (by
    rw [← phiPlus_algebraMap_maxUnramifiedFrobeniusFun, map_add, map_add, map_add, phiPlus_algebraMap_maxUnramifiedFrobeniusFun,
      phiPlus_algebraMap_maxUnramifiedFrobeniusFun])
  commutes' q := algebraMap_maxUnramified_injective K (by
    rw [← phiPlus_algebraMap_maxUnramifiedFrobeniusFun, algebraMap_maxUnramified_padic, phiPlus_algebraMap_padic])
def maxUnramifiedFrobenius : K₀ ≃ₐ[ℚ_[p]] K₀ :=
  AlgEquiv.ofBijective (maxUnramifiedFrobeniusHom K) (maxUnramifiedFrobeniusHom K).bijective
end Frob
section Valuation
variable {K}
theorem exists_norm_eq_zpow_maxUnramified {x : K₀} (hx : x ≠ 0) :
    ∃ D : ℤ, ‖(x : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p)‖ ^ D :=
  (isACrisFraction_of_mem (mem_maxUnramified.1 x.2).2).exists_norm_eq_zpow
    (by simpa using hx)
theorem norm_p_algCl_pos : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
theorem zpow_norm_p_injective : Function.Injective fun D : ℤ => ‖(p : PadicAlgCl p)‖ ^ D :=
  zpow_right_injective₀ norm_p_algCl_pos (norm_p_algCl_lt_one (p := p)).ne
open Classical in

def maxUnramifiedValFun (x : K₀) : WithTop ℤ :=
  if hx : x = 0 then ⊤ else ((exists_norm_eq_zpow_maxUnramified hx).choose : ℤ)
theorem maxUnramifiedValFun_zero : maxUnramifiedValFun (0 : K₀) = ⊤ := by
  classical
  rw [maxUnramifiedValFun, dif_pos rfl]
theorem maxUnramifiedValFun_eq {x : K₀} (hx : x ≠ 0) {D : ℤ} (h : ‖(x : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p)‖ ^ D) :
    maxUnramifiedValFun x = D := by
  classical
  rw [maxUnramifiedValFun, dif_neg hx]
  congr 1
  exact zpow_norm_p_injective ((exists_norm_eq_zpow_maxUnramified hx).choose_spec.symm.trans h)
theorem maxUnramifiedValFun_add_le (x y : K₀) : min (maxUnramifiedValFun x) (maxUnramifiedValFun y) ≤ maxUnramifiedValFun (x + y) := by
  by_cases hx : x = 0
  · rw [hx, zero_add, maxUnramifiedValFun_zero]; exact min_le_right _ _
  by_cases hy : y = 0
  · rw [hy, add_zero, maxUnramifiedValFun_zero]; exact min_le_left _ _
  by_cases hxy : x + y = 0
  · rw [hxy, maxUnramifiedValFun_zero]; exact le_top
  obtain ⟨D, hD⟩ := exists_norm_eq_zpow_maxUnramified hx
  obtain ⟨E, hE⟩ := exists_norm_eq_zpow_maxUnramified hy
  obtain ⟨F, hF⟩ := exists_norm_eq_zpow_maxUnramified hxy
  rw [maxUnramifiedValFun_eq hx hD, maxUnramifiedValFun_eq hy hE, maxUnramifiedValFun_eq hxy hF, ← WithTop.coe_min, WithTop.coe_le_coe]
  have h := IsUltrametricDist.norm_add_le_max (x : PadicAlgCl p) (y : PadicAlgCl p)
  rw [← IntermediateField.coe_add, hF, hD, hE] at h
  have hp0 := norm_p_algCl_pos (p := p)
  have hp1 := norm_p_algCl_lt_one (p := p)
  rcases le_total D E with hDE | hDE
  · rw [min_eq_left hDE]
    rw [max_eq_left ((zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1).2 hDE)] at h
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1).1 h
  · rw [min_eq_right hDE]
    rw [max_eq_right ((zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1).2 hDE)] at h
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hp0 hp1).1 h
theorem maxUnramifiedValFun_mul (x y : K₀) : maxUnramifiedValFun (x * y) = maxUnramifiedValFun x + maxUnramifiedValFun y := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, maxUnramifiedValFun_zero, WithTop.top_add]
  by_cases hy : y = 0
  · rw [hy, mul_zero, maxUnramifiedValFun_zero, WithTop.add_top]
  obtain ⟨D, hD⟩ := exists_norm_eq_zpow_maxUnramified hx
  obtain ⟨E, hE⟩ := exists_norm_eq_zpow_maxUnramified hy
  rw [maxUnramifiedValFun_eq hx hD, maxUnramifiedValFun_eq hy hE, maxUnramifiedValFun_eq (mul_ne_zero hx hy) (D := D + E), ← WithTop.coe_add]
  rw [IntermediateField.coe_mul, norm_mul, hD, hE, zpow_add₀ norm_p_algCl_pos.ne']
theorem maxUnramifiedValFun_one : maxUnramifiedValFun (1 : K₀) = 0 :=
  maxUnramifiedValFun_eq (one_ne_zero : (1 : K₀) ≠ 0) (D := 0) (by simp)
variable (K) in

def maxUnramifiedValuation : AddValuation K₀ (WithTop ℤ) :=
  AddValuation.of maxUnramifiedValFun maxUnramifiedValFun_zero maxUnramifiedValFun_one maxUnramifiedValFun_add_le maxUnramifiedValFun_mul
end Valuation
section FrobValuation
variable [FiniteDimensional ℚ_[p] K]
end FrobValuation
end ACris
end GroundTheory.PAdicHodge


