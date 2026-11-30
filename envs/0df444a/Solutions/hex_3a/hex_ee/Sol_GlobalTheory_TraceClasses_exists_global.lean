-- Prove2me | solution 1 for GlobalTheory.TraceClasses.exists_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:15.551072+00:00
-- url     : https://prove2.me/submissions/3bcb4cd7-44ba-4274-936d-9a5cfad30b54

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_37.hex_54.Thm_GlobalTheory_TraceClasses_finite_fibre
import Theorems.hex_2a.hex_30.Thm_GlobalTheory_TraceClasses_exists_finite_decomp
import Theorems.hex_55.hex_4f.Thm_GlobalTheory_TraceClasses_exists_infinite_decomp
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_TraceClasses_form_iff
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_TraceClasses_eta_norm_eq_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_98.hex_64.Thm_GlobalTheory_QuadSymbol_eta_eq_of_div_mem
import Theorems.hex_f2.hex_0f.Thm_GlobalTheory_QuadSymbol_eta_eq_one_iff
import Theorems.hex_1b.hex_62.Thm_GlobalTheory_QuadSymbol_exists_everywhereNorm_div_of_etaProd_eq_one
import Theorems.hex_48.hex_e1.Thm_GlobalTheory_QuadSymbol_localCharacters
import Theorems.hex_93.hex_35.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff_form
import Theorems.hex_cd.hex_66.Thm_GlobalTheory_QuadSymbol_productFormula
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceClasses
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable {F K}
variable {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (e : Module.Basis (Fin 2) K L) (h0 : e 0 = 1) {d : K} (h1 : e 1 * e 1 = algebraMap K L d)
include h0 h1
namespace GlobalTheory.TraceClasses
theorem _root_.solution {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F K L] [IsScalarTower F E L] [Algebra.IsQuadraticExtension F E]
    (hadj : Algebra.adjoin K (Set.range (algebraMap E L)) = ⊤)
    (x : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F ⊗[F] K)ˣ)
    (y : ∀ v : InfinitePlace F, (v.Completion ⊗[F] K)ˣ)
    (hx : {v | ¬ IsValue (1 ⊗ₜ d) (x v : v.adicCompletion F ⊗[F] K)}.Finite) (δ : Fˣ)
    (hf : ∀ v, Units.map (Algebra.norm (v.adicCompletion F) : _ →* _) (x v) / QuadSymbol.toUnits F _ δ ∈
      normGroup F E (v.adicCompletion F))
    (hi : ∀ v, Units.map (Algebra.norm v.Completion : _ →* _) (y v) / QuadSymbol.toUnits F _ δ ∈
      normGroup F E v.Completion) :
    ∃ t : Kˣ, (∀ v, IsValue (1 ⊗ₜ d) ((x v : v.adicCompletion F ⊗[F] K) * (1 ⊗ₜ (t⁻¹ : K)))) ∧
      ∀ v, IsValue (1 ⊗ₜ d) ((y v : v.Completion ⊗[F] K) * (1 ⊗ₜ (t⁻¹ : K))) := by
  classical
  obtain ⟨ψ, g1, gb, -⟩ := exists_finite_decomp F K
  obtain ⟨χ, k1, kb⟩ := exists_infinite_decomp F K
  obtain ⟨bf, bi⟩ := baseChange F E K L hadj
  obtain ⟨mf, mi⟩ := localCharacters F E
  let X : FinFam K := fun w => Units.map (ψ _ ⟨w, rfl⟩ : _ →* _) (x (w.under (𝓞 F)))
  let Y : InfFam K := fun w => Units.map (χ _ ⟨w, rfl⟩ : _ →* _) (y (w.comap (algebraMap F K)))
  have hT : ((fun w : HeightOneSpectrum (𝓞 K) => w.under (𝓞 F)) ⁻¹' hx.toFinset).Finite :=
    hx.toFinset.finite_toSet.preimage' fun v _ => finite_fibre F K v
  have hX : ∀ w, w.under (𝓞 F) ∉ hx.toFinset → X w ∈ normGroup K L _ := fun w hw =>
    (mem_normGroup_iff_form e h0 h1).2 ((form_iff (ψ _) (g1 _) (gb _) d _).1 (by simpa using hw) ⟨w, rfl⟩)
  have hA : AlmostNorm K L X := hT.subset fun w hw => by
    by_contra h
    exact hw (hX w h)
  have hfib : ∀ v, eta F E _ (finDiag F δ v) =
      ∏ w ∈ (finite_fibre F K v).toFinset, eta K L _ (X w) := fun v => by
    haveI : Fintype {w : HeightOneSpectrum (𝓞 K) // w.under (𝓞 F) = v} := (finite_fibre F K v).fintype
    rw [Finset.prod_subtype (p := fun w => w.under (𝓞 F) = v) _ (by simp)]
    refine (eta_eq_of_div_mem (hf v)).symm.trans
      ((eta_norm_eq_prod (ψ v) (g1 v) (gb v) (bf v) (mf v) (x v)).trans ?_)
    refine Finset.prod_congr rfl ?_
    rintro ⟨w, rfl⟩ _
    rfl
  have p1 : ∏ᶠ w, eta K L _ (X w) = ∏ᶠ v, eta F E _ (finDiag F δ v) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := hT.toFinset) _ (fun w hw => by
        by_contra h
        exact hw (eta_eq_one_iff.2 (hX w (by simpa using h)))),
      finprod_eq_prod_of_mulSupport_subset (s := hx.toFinset) _ (fun v hv => by
        by_contra h
        refine hv ((hfib v).trans (Finset.prod_eq_one fun w hw => eta_eq_one_iff.2 (hX w ?_)))
        rwa [(Set.Finite.mem_toFinset _).1 hw]),
      ← Finset.prod_fiberwise_of_maps_to (t := hx.toFinset) (g := fun w => w.under (𝓞 F))
        (fun w hw => hT.mem_toFinset.1 hw)]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [hfib]
    refine Finset.prod_congr (Finset.ext fun w => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
  have p2 : ∏ w, eta K L _ (Y w) = ∏ v, eta F E _ (infDiag F δ v) := by
    rw [← Finset.prod_fiberwise (g := fun w : InfinitePlace K => w.comap (algebraMap F K))]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_subtype (p := fun w : InfinitePlace K => w.comap (algebraMap F K) = v) _ (by simp)]
    refine Eq.trans ?_ ((eta_norm_eq_prod (χ v) (k1 v) (kb v) (bi v) (mi v) (y v)).symm.trans
      (eta_eq_of_div_mem (hi v)))
    refine Finset.prod_congr rfl ?_
    rintro ⟨w, rfl⟩ _
    rfl
  obtain ⟨t, tf, ti⟩ := exists_everywhereNorm_div_of_etaProd_eq_one K L X Y hA (by
    rw [etaProd, p1, p2]
    exact (productFormula F E δ).2)
  refine ⟨t, fun v => (form_iff (ψ v) (g1 v) (gb v) d _).2 ?_,
    fun v => (form_iff (χ v) (k1 v) (kb v) d _).2 ?_⟩
  · rintro ⟨w, rfl⟩
    have := (mem_normGroup_iff_form e h0 h1).1 (tf w)
    simpa [X, finDiag, QuadSymbol.toUnits, g1, div_eq_mul_inv, IsValue] using this
  · rintro ⟨w, rfl⟩
    have := (mem_normGroup_iff_form e h0 h1).1 (ti w)
    simpa [Y, infDiag, QuadSymbol.toUnits, k1, div_eq_mul_inv, IsValue] using this
end GlobalTheory.TraceClasses
