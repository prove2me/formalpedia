-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_pair_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T19:06:09.802336+00:00
-- url     : https://prove2.me/submissions/cbb56ee4-dd83-4127-9f38-489d8db9e84a

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Theorems.hex_28.hex_44.Thm_GroundTheory_PAdicHodge_WAFrac_fracMap_algebraMap
import Theorems.hex_43.hex_f3.Thm_GroundTheory_PAdicHodge_WAFrac_fracMap_comp
import Theorems.hex_2c.hex_64.Thm_GroundTheory_PAdicHodge_WAFrac_fracMap_iterate
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_fa.hex_4a.Thm_GroundTheory_PAdicHodge_exists_eq_p_mul_of_sub_eq
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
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
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open ACris
open GroundTheory.PAdicHodge.WAFrac
variable {p : ℕ} [hp : Fact p.Prime]
variable {G R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ_[p] R]
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (φ : R →+* R) (hφ : Function.Injective φ)
    (hφq : ∀ q : ℚ_[p], φ (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q)
    (g : G → R →+* R) (hg : ∀ σ, Function.Injective (g σ))
    (hgq : ∀ σ (q : ℚ_[p]), g σ (algebraMap ℚ_[p] R q) = algebraMap ℚ_[p] R q)
    (hgφ : ∀ σ x, g σ (φ x) = φ (g σ x)) {t : R} (ht : φ t = (p : R) * t)
    (hper : ∀ x : R, (∀ σ, g σ x = x) → ∃ n d, 0 < d ∧ φ^[n + d] x = φ^[n] x)
    (hfix : ∀ x y : R, y ≠ 0 → (∀ σ, g σ x * y = x * g σ y) → ∃ z : R, (∀ σ, g σ z = z) ∧ x = z * y)
    (c : G → ℚ_[p]) {a b : R} (hb : b ≠ 0)
    (hrel : ∀ σ, g σ a * b - a * g σ b = algebraMap ℚ_[p] R (c σ) * t * g σ b * b) :
    ∃ a' b' : R, b' ≠ 0 ∧ φ a' * b' = (p : R) * a' * φ b' ∧
      ∀ σ, g σ a' * b' - a' * g σ b' = algebraMap ℚ_[p] R (c σ) * t * g σ b' * b' := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R _
  have hne : ∀ {x : R}, x ≠ 0 → algebraMap R (FractionRing R) x ≠ 0 := fun hx h =>
    hx (hinj (by rw [h, map_zero]))
  have hιq : ∀ q : ℚ_[p], algebraMap ℚ_[p] (FractionRing R) q =
      algebraMap R (FractionRing R) (algebraMap ℚ_[p] R q) := fun q =>
    IsScalarTower.algebraMap_apply ℚ_[p] R (FractionRing R) q
  have hgz : ∀ σ {z : R}, z ≠ 0 → g σ z ≠ 0 := fun σ z hz h => hz (hg σ (by rw [h, map_zero]))

  have hy : ∀ σ, fracMap (g σ) (hg σ) (algebraMap R _ a / algebraMap R _ b) -
      algebraMap R _ a / algebraMap R _ b = algebraMap ℚ_[p] (FractionRing R) (c σ) * algebraMap R _ t := by
    intro σ
    rw [map_div₀, fracMap_algebraMap, fracMap_algebraMap, hιq, div_sub_div _ _ (hne (hgz σ hb)) (hne hb),
      div_eq_iff (mul_ne_zero (hne (hgz σ hb)) (hne hb))]
    have h := congrArg (algebraMap R (FractionRing R)) (hrel σ)
    simp only [map_sub, map_mul] at h
    linear_combination h

  have hperF : ∀ μ : FractionRing R, (∀ σ, fracMap (g σ) (hg σ) μ = μ) →
      ∃ n d, 0 < d ∧ (fracMap φ hφ)^[n + d] μ = (fracMap φ hφ)^[n] μ := by
    intro μ hμ
    obtain ⟨x, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := R) μ
    have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
    have hcross : ∀ σ, g σ x * z = x * g σ z := by
      intro σ
      have h1 := hμ σ
      rw [map_div₀, fracMap_algebraMap, fracMap_algebraMap, div_eq_div_iff (hne (hgz σ hz0)) (hne hz0)]
        at h1
      apply hinj
      simp only [map_mul]
      exact h1
    obtain ⟨w, hw, rfl⟩ := hfix x z hz0 hcross
    obtain ⟨n, d, hd, hnd⟩ := hper w hw
    refine ⟨n, d, hd, ?_⟩
    have e : algebraMap R (FractionRing R) (w * z) / algebraMap R _ z = algebraMap R _ w := by
      rw [map_mul, mul_div_assoc, div_self (hne hz0), mul_one]
    rw [e, fracMap_iterate, fracMap_iterate, hnd]
  obtain ⟨y', hφy', hgy'⟩ := exists_eq_p_mul_of_sub_eq (fracMap φ hφ)
    (fun q => by rw [hιq, fracMap_algebraMap, hφq]) (fun σ => fracMap (g σ) (hg σ))
    (fun σ q => by rw [hιq, fracMap_algebraMap, hgq])
    (fun σ x => fracMap_comp _ _ _ _ (fun x => hgφ σ x) x)
    (show fracMap φ hφ (algebraMap R _ t) = (p : FractionRing R) * algebraMap R _ t by
      rw [fracMap_algebraMap, ht, map_mul, map_natCast])
    hperF c hy

  obtain ⟨a', b', hb', rfl⟩ := IsFractionRing.div_surjective (A := R) y'
  have hb'0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  have hφb' : φ b' ≠ 0 := fun h => hb'0 (hφ (by rw [h, map_zero]))
  refine ⟨a', b', hb'0, ?_, fun σ => ?_⟩
  · rw [map_div₀, fracMap_algebraMap, fracMap_algebraMap, mul_div_assoc', div_eq_div_iff (hne hφb') (hne hb'0)]
      at hφy'
    apply hinj
    simp only [map_mul, map_natCast]
    linear_combination hφy'
  · have h1 := hgy' σ
    rw [map_div₀, fracMap_algebraMap, fracMap_algebraMap, hιq, div_sub_div _ _ (hne (hgz σ hb'0)) (hne hb'0),
      div_eq_iff (mul_ne_zero (hne (hgz σ hb'0)) (hne hb'0))] at h1
    apply hinj
    simp only [map_mul, map_sub]
    linear_combination h1
end GroundTheory.PAdicHodge.WAFrac
