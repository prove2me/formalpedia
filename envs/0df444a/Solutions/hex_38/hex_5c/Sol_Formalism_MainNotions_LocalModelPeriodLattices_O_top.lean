-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.O_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:44:59.393701+00:00
-- url     : https://prove2.me/submissions/f75f7b52-d555-4a70-bf10-bda196212caf

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_83.hex_f0.Thm_Formalism_MainNotions_LocalModelPeriodLattices_isOpen_OF
import Theorems.hex_4b.hex_51.Thm_Formalism_MainNotions_LocalModelPeriodLattices_isCompact_OF
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_LocalModelPeriodLattices_algebraMap_mem_O
import Theorems.hex_4e.hex_ea.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mem_OF_of_mem_O
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_9d.hex_70.Thm_Formalism_MainNotions_LocalModelPeriodLattices_exists_pow_mul_mem
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_LocalModelPeriodLattices_nontrivial_E
import Theorems.hex_7c.hex_c5.Thm_Formalism_MainNotions_LocalModelPeriodLattices_exists_theta
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_16.hex_74.Thm_Formalism_FourierDecayAlt_P_S6x3_exists_theta
import Theorems.hex_1a.hex_bd.Thm_Formalism_FourierDecayAlt_P_S6x4_exists_theta
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
open Polynomial Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution (L : LocE F E) [IsNonarchimedeanLocalField F] [CharZero F] [IsTopologicalRing E] :
    IsOpen (L.O : Set E) ∧ IsCompact (L.O : Set E) ∧
      ∀ π : 𝒪[F], Irreducible π → ∀ x : E, ∃ m : ℕ, ∀ k, m ≤ k → algebraMap F E π ^ k * x ∈ L.O := by
  have := L.top
  have := nontrivial_E L
  obtain ⟨θ, hθO, hθc, D, hD0, hD⟩ := exists_theta L
  let φ : F × F →ₗ[F] E :=
    (LinearMap.toSpanSingleton F E 1).coprod (LinearMap.toSpanSingleton F E θ)
  have hφ : ∀ a b : F, φ (a, b) = algebraMap F E a + algebraMap F E b * θ := by
    intro a b
    simp [φ, Algebra.smul_def]
  have h2D : (2 * (D : F)) ≠ 0 := mul_ne_zero two_ne_zero hD0
  have hinv : ∀ x y : E, algebraMap F E (2 * D) * x = y → x = algebraMap F E (2 * D)⁻¹ * y := by
    intro x y h
    rw [← h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2D, map_one, one_mul]
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨t, c, -, -, h⟩ := decomp L θ hθc D hD x
    refine ⟨((2 * (D : F))⁻¹ * (D * t), (2 * (D : F))⁻¹ * c), ?_⟩
    rw [hφ, hinv x _ h, map_mul, map_mul _ _ c]
    ring
  have hcont : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  have hopenmap : IsOpenMap φ := IsModuleTopology.isOpenMap_of_surjective hsurj
  let S : Set (F × F) := (𝒪[F] : Set F) ×ˢ (𝒪[F] : Set F)
  have hS_open : IsOpen S := isOpen_OF.prod isOpen_OF
  have hS_comp : IsCompact S := isCompact_OF.prod isCompact_OF
  have hsub : φ '' S ⊆ (L.O : Set E) := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    rw [hφ]
    exact L.O.add_mem (algebraMap_mem_O L ⟨a, ha⟩) (L.O.mul_mem (algebraMap_mem_O L ⟨b, hb⟩) hθO)
  have hO_open : IsOpen (L.O : Set E) := by
    have h0 : (L.O.toAddSubgroup : Set E) ∈ 𝓝 (0 : E) :=
      Filter.mem_of_superset ((hopenmap S hS_open).mem_nhds
        ⟨(0, 0), ⟨(𝒪[F]).zero_mem, (𝒪[F]).zero_mem⟩, map_zero φ⟩) hsub
    exact L.O.toAddSubgroup.isOpen_of_mem_nhds h0
  have hO_closed : IsClosed (L.O : Set E) := L.O.toAddSubgroup.isClosed_of_isOpen hO_open
  refine ⟨hO_open, ?_, ?_⟩
  · refine IsCompact.of_isClosed_subset
      ((hS_comp.image hcont).image (continuous_const.mul continuous_id :
        Continuous fun y : E => algebraMap F E (2 * D)⁻¹ * y)) hO_closed ?_
    intro x hx
    obtain ⟨t, c, ht, hc, h⟩ := decomp L θ hθc D hD x
    have htO : t ∈ 𝒪[F] := mem_OF_of_mem_O L t (by rw [ht]; exact L.O.add_mem hx (cj_mem_O L x hx))
    have hcO : c ∈ 𝒪[F] := mem_OF_of_mem_O L c (by
      rw [hc]; exact L.O.mul_mem (L.O.sub_mem hx (cj_mem_O L x hx)) hθO)
    refine ⟨_, ⟨((D : F) * t, c), ⟨(𝒪[F]).mul_mem D.2 htO, hcO⟩, rfl⟩, ?_⟩
    rw [hφ]
    exact (hinv x _ h).symm
  · intro π hπ x
    obtain ⟨⟨a, b⟩, rfl⟩ := hsurj x
    obtain ⟨m₁, h₁⟩ := exists_pow_mul_mem π hπ a
    obtain ⟨m₂, h₂⟩ := exists_pow_mul_mem π hπ b
    refine ⟨max m₁ m₂, fun k hk => ?_⟩
    have e : algebraMap F E π ^ k * φ (a, b) =
        algebraMap F E ((π : F) ^ k * a) + algebraMap F E ((π : F) ^ k * b) * θ := by
      rw [hφ, map_mul, map_mul, map_pow]; ring
    rw [e]
    exact L.O.add_mem (algebraMap_mem_O L ⟨_, h₁ k (le_trans (le_max_left _ _) hk)⟩)
      (L.O.mul_mem (algebraMap_mem_O L ⟨_, h₂ k (le_trans (le_max_right _ _) hk)⟩) hθO)
end Formalism.MainNotions.LocalModelPeriodLattices
