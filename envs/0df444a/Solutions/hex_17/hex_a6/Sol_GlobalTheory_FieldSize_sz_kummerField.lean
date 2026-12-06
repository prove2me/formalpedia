-- Prove2me | solution 1 for GlobalTheory.FieldSize.sz_kummerField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:17.990213+00:00
-- url     : https://prove2.me/submissions/4adf7afb-95bb-4e59-81bd-fbfe105c206b

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAdd
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_c3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzAdjoinRootOfUnity
import Definitions.hex_1b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzFieldRangeEmbedding
import Definitions.hex_ea.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRoot
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal
import Definitions.hex_21.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardFilterLeLogClassNumber
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeRootDiscrBoundKummerFieldOfPowerIdealRoots
import Theorems.hex_12.hex_d2.Thm_GlobalTheory_FieldSize_KummerSize_sz_adjoin_roots
import Theorems.hex_bd.hex_a5.Thm_GlobalTheory_FieldSize_KummerSize_exists_decomp
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_99.hex_76.Thm_GlobalTheory_FieldSize_sz_adjoin_rootOfUnity
import Theorems.hex_a9.hex_3f.Thm_GlobalTheory_FieldSize_sz_fieldRange_embedding
import Theorems.hex_b4.hex_b2.Thm_GlobalTheory_FieldSize_sz_mono_and_of_le
import Theorems.hex_af.hex_bc.Thm_GlobalTheory_FieldSize_sz_sup
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_45.hex_21.Thm_GlobalTheory_Mem_Fld_kummerField_le_iff
import Theorems.hex_ce.hex_5f.Thm_GlobalTheory_Mem_Fld_prod_orderOf_le_card_of_indep
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_SelfDualGenus_exists_generator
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize
open GlobalTheory.FieldSize.KummerSize GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis
namespace GlobalTheory.FieldSize
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (φ : E →+* ℂ) (h : ℕ), 0 < h →
    Sz (kummerField φ h) (Real.log (Module.finrank ℚ E) + ((NumberField.Units.rank E + 2) * Real.log h +
      Real.log (classNumber E))) (Real.log |((discr E : ℤ) : ℝ)| / Module.finrank ℚ E +
      ((NumberField.Units.rank E + 2) * Real.log h + Real.log (classNumber E))) := by
  intro E _ _ φ h hh
  classical

  let b : ClassBasis E := Classical.arbitrary _
  choose J hJ using fun i => ClassGroup.mk0_surjective (ClassGroup.mk E (b.c i))
  have hprin : ∀ i, ((J i : Ideal (𝓞 E)) ^ b.h i).IsPrincipal := fun i => by
    have hmem : (J i : Ideal (𝓞 E)) ^ b.h i ∈ (Ideal (𝓞 E))⁰ := pow_mem (J i).2 _
    rw [← ClassGroup.mk0_eq_one_iff hmem]
    have : (⟨_, hmem⟩ : (Ideal (𝓞 E))⁰) = J i ^ b.h i := rfl
    rw [this, map_pow, hJ]
    exact pow_orderOf_eq_one _
  choose γ hγ using fun i => (hprin i).principal
  have hγ' : ∀ i, (J i : Ideal (𝓞 E)) ^ b.h i = Ideal.span {γ i} := fun i => by
    rw [hγ i, Ideal.submodule_span_eq]
  have hγ0 : ∀ i, γ i ≠ 0 := fun i h0 => by
    have h1 := hγ' i
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl] at h1
    exact nonZeroDivisors.coe_ne_zero (J i ^ b.h i) h1

  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion E)
  let uγ : Option (Fin (NumberField.Units.rank E)) → (𝓞 E)ˣ :=
    fun o => o.elim (g : (𝓞 E)ˣ) (NumberField.Units.fundSystem E)
  have huJ : ∀ o, (⊤ : Ideal (𝓞 E)) ^ h = Ideal.span {((uγ o : (𝓞 E)ˣ) : 𝓞 E)} := fun o => by
    rw [Ideal.top_pow, eq_comm, Ideal.span_singleton_eq_top]
    exact (uγ o).isUnit
  have hu0 : ∀ o, ((uγ o : (𝓞 E)ˣ) : 𝓞 E) ≠ 0 := fun o => (uγ o).ne_zero

  choose ρ hρ using fun o => IsAlgClosed.exists_pow_nat_eq (φ (((uγ o : (𝓞 E)ˣ) : 𝓞 E) : E)) hh
  choose β hβ using fun i => IsAlgClosed.exists_pow_nat_eq (φ ((γ i : 𝓞 E) : E)) (b.h_pos i)

  have hF1 : Sz (imField φ ⊔ cycField h) (Real.log (Module.finrank ℚ E) + Real.log h)
      (Real.log |((discr E : ℤ) : ℝ)| / Module.finrank ℚ E + Real.log h) :=
    sz_sup _ _ _ _ _ _ (sz_fieldRange_embedding E φ) (sz_adjoin_rootOfUnity h hh)
  have hφ1 : ∀ x, φ x ∈ imField φ ⊔ cycField h := fun x => (le_sup_left : imField φ ≤ _) ⟨x, rfl⟩
  have hF2 := sz_adjoin_roots φ _ _ _ hF1 hφ1 (fun _ => h) (fun _ => hh) (fun _ => ⊤)
    (fun o => ((uγ o : (𝓞 E)ˣ) : 𝓞 E)) hu0 huJ ρ hρ Finset.univ
  set F2 := imField φ ⊔ cycField h ⊔ IntermediateField.adjoin ℚ (ρ '' ↑(Finset.univ : Finset (Option (Fin (NumberField.Units.rank E))))) with hF2def
  have hφ2 : ∀ x, φ x ∈ F2 := fun x => (le_sup_left : _ ≤ F2) (hφ1 x)
  have hF3 := sz_adjoin_roots φ _ _ _ hF2 hφ2 b.h b.h_pos (fun i => (J i : Ideal (𝓞 E))) γ hγ0 hγ' β hβ Finset.univ
  set F3 := F2 ⊔ IntermediateField.adjoin ℚ (β '' ↑(Finset.univ : Finset (Fin b.k))) with hF3def
  have hsum1 : ∑ _o ∈ (Finset.univ : Finset (Option (Fin (NumberField.Units.rank E)))), Real.log (h : ℕ) =
      (NumberField.Units.rank E + 1) * Real.log h := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  have hsum2 : ∑ i ∈ (Finset.univ : Finset (Fin b.k)), Real.log (b.h i) ≤ Real.log (classNumber E) := by
    have h1 : ∏ i, b.h i ≤ classNumber E := prod_orderOf_le_card_of_indep _ b.indep
    rw [← Real.log_prod (fun i _ => by exact_mod_cast (b.h_pos i).ne')]
    refine Real.log_le_log (Finset.prod_pos fun i _ => by exact_mod_cast b.h_pos i) ?_
    exact_mod_cast h1
  have hF3' := (sz_mono_and_of_le.1 F3 _ _ _ _ hF3 (by rw [hsum1] at *; linarith) (by rw [hsum1] at *; linarith) :
    Sz F3 (Real.log (Module.finrank ℚ E) + ((NumberField.Units.rank E + 2) * Real.log h +
      Real.log (classNumber E))) (Real.log |((discr E : ℤ) : ℝ)| / Module.finrank ℚ E +
      ((NumberField.Units.rank E + 2) * Real.log h + Real.log (classNumber E))))
  refine sz_mono_and_of_le.2 _ _ _ _ ?_ hF3'

  have h23 : F2 ≤ F3 := le_sup_left
  have h13 : imField φ ⊔ cycField h ≤ F3 := le_sup_left.trans h23
  have hρF : ∀ o, ρ o ∈ F3 := fun o => h23 ((le_sup_right : _ ≤ F2)
    (IntermediateField.subset_adjoin ℚ _ ⟨o, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩))
  have hβF : ∀ i, β i ∈ F3 := fun i => (le_sup_right : _ ≤ F3)
    (IntermediateField.subset_adjoin ℚ _ ⟨i, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩)
  refine (kummerField_le_iff φ).2 ⟨fun x => h13 (hφ1 x), h13 ((le_sup_right : cycField h ≤ _)
    (IntermediateField.mem_adjoin_simple_self ℚ _)), fun y hy z hz => ?_⟩
  have hy0 : y ≠ 0 := hy.1
  obtain ⟨u, t, a, m, hm, rfl⟩ := exists_decomp b J hJ γ hγ0 hγ' hh hy
  obtain ⟨⟨ζ, e⟩, hζe, -⟩ := NumberField.Units.exist_unique_eq_mul_prod E u
  obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.1 (hg ζ)
  let Φ : (𝓞 E)ˣ →* ℂˣ := Units.map ((φ.comp (algebraMap (𝓞 E) E)) : 𝓞 E →* ℂ)
  have hΦ : ∀ v : (𝓞 E)ˣ, ((Φ v : ℂˣ) : ℂ) = φ ((v : 𝓞 E) : E) := fun v => rfl
  set w : ℂ := ρ none ^ c * (∏ j, ρ (some j) ^ e j) * φ (t : E) * ∏ i, β i ^ a i with hw
  have hwF : w ∈ F3 := mul_mem (mul_mem (mul_mem (zpow_mem (hρF none) _)
    (prod_mem fun j _ => zpow_mem (hρF (some j)) _)) (h13 (hφ1 _))) (prod_mem fun i _ => zpow_mem (hβF i) _)
  have hA : ∀ o (k : ℤ), (ρ o ^ k) ^ h = ((Φ (uγ o) ^ k : ℂˣ) : ℂ) := fun o k => by
    rw [Units.val_zpow_eq_zpow_val, hΦ, ← hρ o, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hB : ∀ i, (β i ^ a i) ^ h = φ ((γ i : 𝓞 E) : E) ^ m i := fun i => by
    rw [← hβ i, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (a i), hm i]
  have hu : φ ((u : 𝓞 E) : E) = ((Φ (uγ none) ^ c : ℂˣ) : ℂ) * ∏ j, ((Φ (uγ (some j)) ^ e j : ℂˣ) : ℂ) := by
    rw [← hΦ, hζe, ← hc, map_mul, Units.val_mul, map_prod, Units.coe_prod]
    congr 1
    · rw [Subgroup.coe_zpow, map_zpow]; rfl
    · exact Finset.prod_congr rfl fun j _ => by rw [map_zpow]; rfl
  have hwh : w ^ h = φ ((u : E) * (t : E) ^ h * ∏ i, ((γ i : 𝓞 E) : E) ^ m i) := by
    rw [hw, mul_pow, mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, hA]
    simp only [hA, hB]
    rw [map_mul, map_mul, map_pow, map_prod, hu]
    simp only [map_zpow₀]
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow hh.ne', eq_comm, map_eq_zero] at hwh
    exact hy0 hwh
  have hzw : z / w ∈ cycField h := mem_cycField hh.ne' (by rw [div_pow, hz, ← hwh, div_self (pow_ne_zero _ hw0)])
  have := mul_mem (h13 ((le_sup_right : cycField h ≤ _) hzw)) hwF
  rwa [div_mul_cancel₀ _ hw0] at this
end GlobalTheory.FieldSize
