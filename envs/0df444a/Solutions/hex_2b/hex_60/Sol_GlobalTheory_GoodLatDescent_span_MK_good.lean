-- Prove2me | solution 1 for GlobalTheory.GoodLatDescent.span_MK_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:12:34.051582+00:00
-- url     : https://prove2.me/submissions/ff168c55-fb52-4194-a182-384a67d71b6d

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidualCharacterDetValuesMemCoeffField
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanGoodEqMj
import Theorems.hex_77.hex_f8.Thm_GlobalTheory_GoodLatDescent_coordMap_smul
import Theorems.hex_f2.hex_75.Thm_GlobalTheory_GoodLatDescent_coordMap_comm
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
noncomputable section
open NumberField IsDedekindDomain Module
namespace GlobalTheory.GoodLatDescent
section General
variable {K L V : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module L V] [Module K V]
  [IsScalarTower K L V] {ι : Type} [Fintype ι]
end General
section Forms
open Formalism.IndefR.Arith
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G0 : Type} [Group G0] [Fintype G0]
variable (A : FormsL LL Ks WL W G0)
private theorem coordMap_mem_Wgood (hρ : ∀ g, ∀ f ∈ A.WK, A.ρ g f ∈ A.WK) (hχ : A.ChiKs)
    (J0 : Subgroup G0) (lam0 : J0 →* LLˣ) (eC : G0 → LL)
    (hl : ∀ p, ((lam0 p : LLˣ) : LL) ∈ (algebraMap Ks LL).range) (he : ∀ g, eC g ∈ (algebraMap Ks LL).range)
    {n : ℕ} (B : Basis (Fin n) LL WL) (hWK : Submodule.span Ks (Set.range B) = A.WK)
    (φ : LL →ₗ[Ks] Ks) (y : WL) (hy : y ∈ A.Wgood J0 lam0 eC) : coordMap B φ y ∈ A.Wgood J0 lam0 eC := by
  have smulK : ∀ (c : Ks) (y : WL),
      coordMap B φ (algebraMap Ks LL c • y) = algebraMap Ks LL c • coordMap B φ y := by
    intro c y
    rw [algebraMap_smul, algebraMap_smul, LinearMap.map_smul]
  have hT : ∀ T : WL →ₗ[LL] WL, (∀ w ∈ A.WK, T w ∈ A.WK) →
      ∀ w ∈ Submodule.span Ks (Set.range B), T w ∈ Submodule.span Ks (Set.range B) := by
    intro T hT w hw
    rw [hWK] at hw ⊢
    exact hT w hw
  have hE : ∀ w ∈ A.WK, A.eOp eC w ∈ A.WK := by
    intro w hw
    show (∑ g, (eC g * ((A.chi g)⁻¹ : LLˣ)) • A.ρ g) w ∈ A.WK
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun g _ => ?_
    obtain ⟨c1, hc1⟩ := he g
    obtain ⟨c2, hc2⟩ := hχ g
    have : (eC g * ((A.chi g)⁻¹ : LLˣ)) = algebraMap Ks LL (c1 * c2⁻¹) := by
      rw [map_mul, map_inv₀, hc1, hc2, Units.val_inv_eq_inv_val]
    rw [LinearMap.smul_apply, this, algebraMap_smul]
    exact Submodule.smul_mem _ _ (hρ g w hw)
  obtain ⟨hy1, z, hz⟩ := hy
  refine ⟨?_, coordMap B φ z, ?_⟩
  · intro p
    have hp : ∀ q : J0, (y : WL) ∈ A.typeP J0 lam0 → A.ρ q y = ((A.chi q * lam0 q : LLˣ) : LL) • y := fun q h => h q
    obtain ⟨c1, hc1⟩ := hχ p
    obtain ⟨c2, hc2⟩ := (RingHom.mem_range).1 (hl p)
    have hc : ((A.chi p * lam0 p : LLˣ) : LL) = algebraMap Ks LL (c1 * c2) := by
      rw [Units.val_mul, map_mul, hc1, hc2]
    rw [coordMap_comm B φ (A.ρ p) (hT _ (hρ p)), hp p hy1, hc, smulK]
  · rw [← hz]
    exact coordMap_comm B φ (A.eOp eC) (hT _ hE) z
variable [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
end Forms
section Record
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Record
end GlobalTheory.GoodLatDescent
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.GoodLatDescent
open Formalism.IndefR.Arith
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G0 : Type} [Group G0] [Fintype G0]
variable (A : FormsL LL Ks WL W G0)
variable [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
namespace GlobalTheory.GoodLatDescent
theorem _root_.solution (hK : A.IsKsForm) (hρ : ∀ g, ∀ f ∈ A.WK, A.ρ g f ∈ A.WK) (hχ : A.ChiKs)
    (J0 : Subgroup G0) (lam0 : J0 →* LLˣ) (eC : G0 → LL)
    (hl : ∀ p, ((lam0 p : LLˣ) : LL) ∈ (algebraMap Ks LL).range) (he : ∀ g, eC g ∈ (algebraMap Ks LL).range) :
    Submodule.span (𝓞 LL) {y | y ∈ A.MK ∧ y ∈ A.Wgood J0 lam0 eC} = A.Mj J0 lam0 eC := by
  obtain ⟨n, b, -, -, hspK, hbL, hspL⟩ := hK
  let B : Basis (Fin n) LL WL := Basis.mk hbL (by rw [hspL])
  have hB : (B : Fin n → WL) = b := Basis.coe_mk _ _
  have hWK : Submodule.span Ks (Set.range B) = A.WK := by rw [hB, hspK]
  have hMW : ∀ m ∈ A.MK, m ∈ A.WK := by
    intro m hm
    obtain ⟨h, -⟩ := hm
    exact h
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨hyM, hyT, hyG⟩
    exact ⟨⟨Submodule.subset_span hyM, hyT⟩, hyG⟩
  rintro z ⟨⟨hzM, hzT⟩, hzG⟩
  have hzW : z ∈ A.Wgood J0 lam0 eC := ⟨hzT, hzG⟩
  obtain ⟨r, a, g, rfl⟩ := (Submodule.mem_span_set').1 hzM

  have sOL : ∀ (c : 𝓞 LL) (w : WL), c • w = (c : LL) • w := fun c w => (algebraMap_smul LL c w).symm
  have sOK : ∀ (c : 𝓞 Ks) (w : WL), c • w = algebraMap Ks LL (c : Ks) • w := by
    intro c w
    rw [algebraMap_smul LL (c : Ks) w]
    exact (algebraMap_smul Ks c w).symm
  have sOKL : ∀ (c : 𝓞 Ks) (x : LL), c • x = algebraMap Ks LL (c : Ks) * x := by
    intro c x
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 Ks) Ks LL]
  haveI : Module.Finite Ks LL := Module.Finite.of_restrictScalars_finite ℚ Ks LL
  haveI : Module.Finite LL WL := Module.Finite.of_basis B
  haveI : Module.Finite Ks WL := Module.Finite.trans LL WL
  set Wg : Submodule Ks WL := (A.Wgood J0 lam0 eC).restrictScalars Ks with hWg
  set v := Module.finBasis Ks (WL ⧸ Wg) with hv
  set l := Module.finBasis Ks LL with hl'
  set m : Fin r → WL := fun j => (g j : WL) with hm
  have hmW : ∀ j, m j ∈ A.WK := fun j => hMW _ (g j).2
  set q : Fin r → Fin (Module.finrank Ks (WL ⧸ Wg)) → Ks := fun j t => v.repr (Wg.mkQ (m j)) t with hq

  have hrel : ∀ t, ∑ j, q j t • (a j : LL) = 0 := by
    intro t
    refine l.ext_elem fun k => ?_
    have hc := coordMap_mem_Wgood A hρ hχ J0 lam0 eC hl he B hWK (l.coord k) _ hzW
    have hc' : coordMap B (l.coord k) (∑ j, a j • m j) = ∑ j, l.coord k (a j : LL) • m j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sOL, coordMap_smul B (l.coord k) (by rw [hWK]; exact hmW j)]
    rw [hc'] at hc
    have h0 : Wg.mkQ (∑ j, l.coord k (a j : LL) • m j) = 0 := (Submodule.Quotient.mk_eq_zero Wg).2 hc
    have h1 := congrArg (fun u => v.repr u t) h0
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      map_zero, Finsupp.coe_zero, Pi.zero_apply, Basis.coord_apply] at h1 ⊢
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 Ks))
    (fun p : Fin r × Fin (Module.finrank Ks (WL ⧸ Wg)) => q p.1 p.2)
  have hd' : ∀ p : Fin r × Fin (Module.finrank Ks (WL ⧸ Wg)),
      ∃ c : 𝓞 Ks, algebraMap (𝓞 Ks) Ks c = (d : 𝓞 Ks) • q p.1 p.2 := fun p => hd p
  choose rr hrr using hd'
  have hd0 : algebraMap (𝓞 Ks) Ks d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 Ks) Ks)).2 (nonZeroDivisors.coe_ne_zero d)
  have hr : ∀ j t, algebraMap (𝓞 Ks) Ks (rr (j, t)) = algebraMap (𝓞 Ks) Ks d * q j t := by
    intro j t
    rw [hrr (j, t), Algebra.smul_def]

  let I : Submodule (𝓞 Ks) LL := Submodule.span (𝓞 Ks) (Set.range (fun c : 𝓞 LL => (c : LL)))
  have hI : ∀ x ∈ I, IsIntegral ℤ x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact RingOfIntegers.isIntegral_coe c
    | zero => exact isIntegral_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx =>
      rw [sOKL]
      exact ((RingOfIntegers.isIntegral_coe c).algebraMap).mul hx
  haveI : Module.IsTorsionFree (𝓞 Ks) I := ⟨fun c hc x y hxy => by
    have hc0 : algebraMap (𝓞 Ks) Ks c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 Ks) Ks)).2 hc.ne_zero
    apply Subtype.ext
    have h2 := congrArg Subtype.val hxy
    simp only [Submodule.coe_smul, sOKL] at h2
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap Ks LL).injective).2 hc0) h2⟩
  let aI : Fin r → I := fun j => ⟨(a j : LL), Submodule.subset_span ⟨a j, rfl⟩⟩
  let X : (Fin r →₀ 𝓞 Ks) →ₗ[𝓞 Ks] I := Finsupp.linearCombination (𝓞 Ks) aI
  let F : (Fin (Module.finrank Ks (WL ⧸ Wg)) →₀ 𝓞 Ks) →ₗ[𝓞 Ks] (Fin r →₀ 𝓞 Ks) :=
    Finsupp.linearCombination (𝓞 Ks) (fun t => ∑ j, rr (j, t) • Finsupp.single j (1 : 𝓞 Ks))
  have hsum : ∀ t, ∑ j, rr (j, t) • aI j = 0 := by
    intro t
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    simp only [Submodule.coe_smul, sOKL, aI]
    have h3 := congrArg (fun u => algebraMap Ks LL (algebraMap (𝓞 Ks) Ks d) * u) (hrel t)
    simp only [mul_zero, Finset.mul_sum, Algebra.smul_def] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← map_mul, ← hr j t]
  have hXF : X ∘ₗ F = 0 := by
    apply Finsupp.lhom_ext
    intro t c
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, F, X, Finsupp.linearCombination_single, map_smul,
      map_sum, one_smul]
    rw [hsum t, smul_zero]
  obtain ⟨k, Am, Y, hXY, hAF⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hXF
  let Aj : Fin r → Fin k → 𝓞 Ks := fun j κ => Am (Finsupp.single j 1) κ
  let yy : Fin k → 𝓞 LL := fun κ => ⟨(Y (Finsupp.single κ 1) : LL), hI _ (Y _).2⟩
  let w : Fin k → WL := fun κ => ∑ j, Aj j κ • m j
  have ha : ∀ j, (a j : LL) = ∑ κ, Aj j κ • (Y (Finsupp.single κ 1) : LL) := by
    intro j
    have h1 : X (Finsupp.single j 1) = Y (Am (Finsupp.single j 1)) := LinearMap.congr_fun hXY _
    have h2 : (X (Finsupp.single j 1) : LL) = (a j : LL) := by simp [X, aI]
    rw [← h2, h1]
    conv_lhs => rw [← Finsupp.univ_sum_single (Am (Finsupp.single j 1))]
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [show Finsupp.single κ (Am (Finsupp.single j 1) κ) = Am (Finsupp.single j 1) κ • Finsupp.single κ 1 by simp,
      map_smul, Submodule.coe_smul]
  have hA : ∀ t κ, ∑ j, algebraMap (𝓞 Ks) Ks (Aj j κ) * q j t = 0 := by
    intro t κ
    have h1 := congrArg (fun u => algebraMap (𝓞 Ks) Ks (u κ)) (LinearMap.congr_fun hAF (Finsupp.single t 1))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, F, Finsupp.linearCombination_single, one_smul, map_sum,
      map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply, map_zero, map_mul, hr] at h1
    have h2 : algebraMap (𝓞 Ks) Ks d * ∑ j, algebraMap (𝓞 Ks) Ks (Aj j κ) * q j t = 0 := by
      rw [Finset.mul_sum, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Aj]
      ring
    exact (mul_eq_zero.1 h2).resolve_left hd0
  have sKs : ∀ (c : 𝓞 Ks) (u : WL), c • u = algebraMap (𝓞 Ks) Ks c • u := fun c u => (algebraMap_smul Ks c u).symm
  have hwG : ∀ κ, w κ ∈ A.Wgood J0 lam0 eC := by
    intro κ
    have h0 : Wg.mkQ (w κ) = 0 := by
      refine v.repr.injective (Finsupp.ext fun t => ?_)
      simp only [w, map_sum, sKs, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact hA t κ
    exact (Submodule.Quotient.mk_eq_zero Wg).1 h0
  have hz : ∑ j, a j • m j = ∑ κ, yy κ • w κ := by
    simp only [w, Finset.smul_sum, sOL, sOK]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha j, Finset.sum_smul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [sOKL, smul_smul, mul_comm]
    rfl
  rw [hz]
  refine Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, hwG κ⟩)
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (g j).2
end GlobalTheory.GoodLatDescent
