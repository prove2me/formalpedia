-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_schur_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:00:14.008523+00:00
-- url     : https://prove2.me/submissions/f6211208-a1fc-45ba-8c64-0ebc4d95f7a7

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Theorems.hex_01.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_fct_int_dk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_int_conj
import Theorems.hex_41.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_integrable_conj
import Theorems.hex_9f.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_schur
import Theorems.hex_11.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_S7_muK_univ_pos
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (T : S7.KType ε Λ) (P : T.V →L[ℂ] T.V) :
    ((Module.finrank ℂ T.V : ℂ) / ((S7.muK ε Set.univ).toReal : ℂ)) •
        ∫ k, T.op k * P * T.op k⁻¹ ∂(S7.muK ε) =
      LinearMap.trace ℂ T.V (P : T.V →ₗ[ℂ] T.V) • (1 : T.V →L[ℂ] T.V) := by
  set A : T.V →L[ℂ] T.V := ∫ k, T.op k * P * T.op k⁻¹ ∂(dk ε) with hAdef
  have hcomm : ∀ k, T.op k * A = A * T.op k := by
    intro k
    have h := int_conj T P k
    rw [← hAdef] at h
    calc T.op k * A = T.op k * A * (T.op k⁻¹ * T.op k) := by rw [op_inv_mul, mul_one]
      _ = (T.op k * A * T.op k⁻¹) * T.op k := by simp only [mul_assoc]
      _ = A * T.op k := by rw [h]
  obtain ⟨a, ha⟩ := schur T A hcomm
  let tr : (T.V →L[ℂ] T.V) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℂ T.V ∘ₗ ContinuousLinearMap.coeLM ℂ)
  have htr_apply : ∀ B : T.V →L[ℂ] T.V, tr B = LinearMap.trace ℂ T.V (B : T.V →ₗ[ℂ] T.V) :=
    fun B => rfl
  have htrP : ∀ k, tr (T.op k * P * T.op k⁻¹) = LinearMap.trace ℂ T.V (P : T.V →ₗ[ℂ] T.V) := by
    intro k
    rw [htr_apply, ContinuousLinearMap.toLinearMap_mul, LinearMap.trace_mul_comm,
      ← ContinuousLinearMap.toLinearMap_mul, ← mul_assoc, op_inv_mul, one_mul]
  have htrA : tr A = LinearMap.trace ℂ T.V (P : T.V →ₗ[ℂ] T.V) := by
    rw [hAdef, ← ContinuousLinearMap.integral_comp_comm _ (integrable_conj T _)]
    simp only [htrP, integral_const, probReal_univ, one_smul]
  have hd : (Module.finrank ℂ T.V : ℂ) ≠ 0 := by
    have : Nontrivial T.V := ⟨⟨T.w, 0, fun h => by
      have := T.w_norm; rw [h, norm_zero] at this; exact zero_ne_one this⟩⟩
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := T.V)).ne'
  have htra : tr A = a * (Module.finrank ℂ T.V : ℂ) := by
    rw [ha, map_smul, htr_apply, ContinuousLinearMap.toLinearMap_one, LinearMap.trace_one,
      smul_eq_mul]
  have hvol : ((S7.muK ε Set.univ).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (S7.muK_univ_pos ε).ne'
  have hA : ∫ k, T.op k * P * T.op k⁻¹ ∂(S7.muK ε) = ((S7.muK ε Set.univ).toReal : ℂ) • A := by
    rw [hAdef, fct_int_dk, Complex.coe_smul, smul_smul, mul_inv_cancel₀ (S7.muK_univ_pos ε).ne', one_smul]
  rw [hA, smul_smul, ha, smul_smul]
  congr 1
  have : a = LinearMap.trace ℂ T.V (P : T.V →ₗ[ℂ] T.V) / (Module.finrank ℂ T.V : ℂ) := by
    rw [← htrA, htra]; field_simp
  rw [this]
  field_simp
end ReciprocityTheory.ChartRestriction.DS
