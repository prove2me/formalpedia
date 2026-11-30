-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.NGOrbit0_of_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:15:51.755581+00:00
-- url     : https://prove2.me/submissions/72bfb7d8-8a93-40ce-9a31-61e8fe413ef3

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_94.hex_60.Thm_Formalism_MainNotions_KappaEndpoints_ng_row_coef
import Theorems.hex_f0.hex_7c.Thm_Formalism_MainNotions_KappaEndpoints_ng_span_frame
import Theorems.hex_f1.hex_65.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_span
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_KappaEndpoints_NgmLow_mul
import Theorems.hex_a3.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_NgmUp_mul
import Theorems.hex_d8.hex_29.Thm_Formalism_MainNotions_KappaEndpoints_NgmInt_mul
import Theorems.hex_46.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_NgmLP_mul
import Theorems.hex_2a.hex_72.Thm_Formalism_MainNotions_KappaEndpoints_NgmUP_mul__2a7299
import Theorems.hex_6c.hex_89.Thm_Formalism_MainNotions_KappaEndpoints_ngs_dec
import Theorems.hex_82.hex_b0.Thm_Formalism_MainNotions_KappaEndpoints_ngs_glue
import Theorems.hex_bf.hex_5c.Thm_Formalism_MainNotions_KappaEndpoints_ngs_low_mul
import Theorems.hex_a5.hex_c8.Thm_Formalism_MainNotions_KappaEndpoints_ngs_comb
import Theorems.hex_05.hex_7d.Thm_Formalism_MainNotions_KappaEndpoints_ngs_back
import Theorems.hex_25.hex_5c.Thm_Formalism_MainNotions_KappaEndpoints_ngs_inj
import Theorems.hex_c6.hex_6b.Thm_Formalism_MainNotions_KappaEndpoints_ngs_same
import Theorems.hex_e5.hex_d7.Thm_Formalism_MainNotions_KappaEndpoints_ngs_mem_NSet
import Theorems.hex_14.hex_43.Thm_Formalism_MainNotions_KappaEndpoints_ngs_Dm_last
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_52.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_NSet_inv
import Theorems.hex_39.hex_0b.Thm_Formalism_MainNotions_BridgeLemma_NSet_mul
import Theorems.hex_ea.hex_67.Thm_Formalism_MainNotions_BridgeLemma_N_row
import Theorems.hex_c0.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_h_sum_left
import Theorems.hex_f9.hex_5b.Thm_Formalism_MainNotions_BridgeLemma_h_sum_right
import Theorems.hex_72.hex_db.Thm_Formalism_MainNotions_BridgeLemma_mem_NSet_of_mem_N
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable {P : FPair H r}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hR : P.RelG (theta M)) (hMat : NGMat P) : NGOrbit0 P := by
  classical
  intro n hn n' hn' hint
  have hnS := mem_NSet_of_mem_N P.A hn
  have hnS' := mem_NSet_of_mem_N P.B hn'
  choose R hR1 hR2 hR3 using N_row P.A hnS
  choose R' hR1' hR2' hR3' using N_row P.B hnS'
  have hRl : NgLow (Matrix.of R) := ⟨fun a b h => hR1 a b h, hR2⟩
  have hRl' : NgLow (Matrix.of R') := ⟨fun a b h => hR1' a b h, hR2'⟩
  have hLo : NgLow ((Matrix.of R).map M.L.cj) :=
    ⟨fun a b h => by rw [Matrix.map_apply, Matrix.of_apply, hR1 a b h, map_zero],
      fun a => by rw [Matrix.map_apply, Matrix.of_apply, hR2 a, map_one]⟩
  have hUp : NgUp (Matrix.of R').transpose := ⟨fun a b h => hR1' b a h, fun a => hR2' a⟩
  have hZ : ∀ a b, ((Matrix.of R).map M.L.cj * H.Zhat P.A.f P.B.f * (Matrix.of R').transpose) a b =
      H.h (n' (P.B.f b)) (n (P.A.f a)) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply, HermSp.Zhat]
    rw [hR3 a, hR3' b, h_sum_left]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [h_sum_right, mul_comm]
  obtain ⟨A, A', hA, hA', hAi, hAi', hEq⟩ := hMat _ _ hLo hUp (fun a b => by rw [hZ]; exact hint a b)
  generalize hZm : (Matrix.of R).map M.L.cj * H.Zhat P.A.f P.B.f * (Matrix.of R').transpose = Zm at hZ hEq
  have hAc : NgLow (A.map M.L.cj) :=
    ⟨fun a b h => by rw [Matrix.map_apply, hA.1 a b h, map_zero], fun a => by rw [Matrix.map_apply, hA.2 a, map_one]⟩
  have hAt : NgLow A'.transpose := ⟨fun a b h => hA'.1 b a h, fun a => hA'.2 a⟩
  have hC := ngs_low_mul _ _ hAc hRl
  have hC' := ngs_low_mul _ _ hAt hRl'
  set C := A.map M.L.cj * Matrix.of R with hCdef
  set C' := A'.transpose * Matrix.of R' with hCdef'
  have hgn : ∀ a, ∑ c, C a c • P.A.f c = ∑ c, M.L.cj (A a c) • n (P.A.f c) := by
    intro a
    rw [hCdef, ← ngs_comb]
    exact Finset.sum_congr rfl (fun c _ => by rw [hR3 c]; rfl)
  have hgn' : ∀ b, ∑ d, C' b d • P.B.f d = ∑ d, A' d b • n' (P.B.f d) := by
    intro b
    rw [hCdef', ← ngs_comb]
    exact Finset.sum_congr rfl (fun d _ => by rw [hR3' d]; rfl)
  have hpair : ∀ a b, H.h (∑ d, C' b d • P.B.f d) (∑ c, C a c • P.A.f c) = H.h (P.B.f b) (P.A.f a) := by
    intro a b
    have e := congrFun (congrFun hEq a) b
    simp only [Matrix.mul_apply] at e
    rw [hgn, hgn', h_sum_left]
    simp only [h_sum_right, ← hZ, M.L.cj_cj]
    rw [show H.h (P.B.f b) (P.A.f a) = H.Zhat P.A.f P.B.f a b from rfl, ← e]
    exact Finset.sum_congr rfl (fun d _ => mul_comm _ _)
  have hgram : H.gram (Sum.elim (fun a => ∑ c, C a c • P.A.f c) (fun b => ∑ d, C' b d • P.B.f d)) =
      H.gram (Sum.elim P.A.f P.B.f) := by
    ext x y
    simp only [HermSp.gram, Matrix.of_apply]
    rcases x with a | a <;> rcases y with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact ngs_same P.A C hC b a
    · exact hpair a b
    · rw [H.h_herm _ (∑ c, C b c • P.A.f c), hpair b a, ← H.h_herm]
    · exact ngs_same P.B C' hC' b a
  have hu : IsUnit (H.gram (Sum.elim P.A.f P.B.f)).det := by
    rw [ng_gram_base]
    exact ((isUnit_one.neg).pow _).mul (ng_G_unit hR.2.2.1)
  have hl : Submodule.span E (Set.range P.A.f) ≤ Submodule.span E (Set.range (Sum.elim P.A.f P.B.f)) :=
    Submodule.span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨Sum.inl c, rfl⟩)
  have hr : Submodule.span E (Set.range P.B.f) ≤ Submodule.span E (Set.range (Sum.elim P.A.f P.B.f)) :=
    Submodule.span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨Sum.inr c, rfl⟩)
  have hgA : ∀ a, ∑ c, C a c • P.A.f c ∈ Submodule.span E (Set.range P.A.f) := fun a =>
    Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))
  have hgB : ∀ b, ∑ d, C' b d • P.B.f d ∈ Submodule.span E (Set.range P.B.f) := fun b =>
    Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))
  obtain ⟨s, hsU, hsm, hsk⟩ := ngs_glue (Sum.elim P.A.f P.B.f)
    (Sum.elim (fun a => ∑ c, C a c • P.A.f c) (fun b => ∑ d, C' b d • P.B.f d)) hu hgram
    (by
      rintro (a | b)
      · exact hl (hgA a)
      · exact hr (hgB b))
    (by
      rintro (a | b)
      · exact Submodule.span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨Sum.inl c, rfl⟩)
          (ngs_back C hC P.A.f _ (fun _ => rfl) a)
      · exact Submodule.span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨Sum.inr c, rfl⟩)
          (ngs_back C' hC' P.B.f _ (fun _ => rfl) b))
  have hsA : ∀ a, s (P.A.f a) = ∑ c, C a c • P.A.f c := fun a => hsm (Sum.inl a)
  have hsB : ∀ b, s (P.B.f b) = ∑ d, C' b d • P.B.f d := fun b => hsm (Sum.inr b)
  have hdetZ : IsUnit (H.Zhat P.A.f P.B.f).det := by rw [← ngs_Dm_last]; exact hR.2.1
  have hdec : ∀ v : V, ∃ μ ∈ Submodule.span E (Set.range P.A.f), ∃ μ' ∈ Submodule.span E (Set.range P.B.f),
      ∀ j, H.h (v - (μ + μ')) (Sum.elim P.A.f P.B.f j) = 0 := by
    intro v
    obtain ⟨p, hp, hk⟩ := ngs_dec (Sum.elim P.A.f P.B.f) hu v
    rw [Set.Sum.elim_range, Submodule.span_union] at hp
    obtain ⟨μ, hμ, μ', hμ', rfl⟩ := Submodule.mem_sup.1 hp
    exact ⟨μ, hμ, μ', hμ', hk⟩
  have hsNA : s ∈ P.A.NSet := by
    refine ngs_mem_NSet P.A P.B.f s hsU C hC hsA (fun b => by rw [hsB]; exact hgB b) (fun γ hγ => ?_) (fun v => ?_)
    · refine ngs_inj _ hdetZ γ (funext fun a => ?_)
      have h0 := hγ a
      simp only [Matrix.mulVec, dotProduct, HermSp.Zhat, Matrix.of_apply, Pi.zero_apply]
      rw [← h0]
      exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
    · obtain ⟨μ, hμ, μ', hμ', hk⟩ := hdec v
      exact ⟨μ, hμ, μ', hμ', v - (μ + μ'), by abel, fun b => hk (Sum.inl b), hsk _ hk⟩
  have hsNB : s ∈ P.B.NSet := by
    refine ngs_mem_NSet P.B P.A.f s hsU C' hC' hsB (fun a => by rw [hsA]; exact hgA a) (fun γ hγ => ?_) (fun v => ?_)
    · have hz : (fun b => M.L.cj (γ b)) = 0 := by
        refine ngs_inj (H.Zhat P.A.f P.B.f).transpose (by rw [Matrix.det_transpose]; exact hdetZ) _ (funext fun a => ?_)
        have h0 := congrArg M.L.cj (hγ a)
        rw [map_sum, map_zero] at h0
        simp only [Matrix.mulVec, dotProduct, HermSp.Zhat, Matrix.of_apply, Matrix.transpose_apply, Pi.zero_apply]
        rw [← h0]
        exact Finset.sum_congr rfl (fun b _ => by rw [map_mul, ← H.h_herm, mul_comm])
      funext b
      have h1 := congrFun hz b
      have h2 := congrArg M.L.cj h1
      rwa [M.L.cj_cj, Pi.zero_apply, map_zero] at h2
    · obtain ⟨μ, hμ, μ', hμ', hk⟩ := hdec v
      exact ⟨μ', hμ', μ, hμ, v - (μ + μ'), by abel, fun b => hk (Sum.inr b), hsk _ hk⟩
  refine ⟨s, ⟨Subgroup.subset_closure hsNA, Subgroup.subset_closure hsNB⟩, ?_, ?_⟩
  · have hm : n⁻¹ * s ∈ P.A.NSet := NSet_mul P.A (NSet_inv P.A hnS) hsNA
    have e : ∀ b, (n⁻¹ * s) (P.A.f b) = ∑ c, M.L.cj (A b c) • P.A.f c := by
      intro b
      show n.symm (s (P.A.f b)) = _
      rw [hsA, hgn, map_sum]
      exact Finset.sum_congr rfl (fun c _ => by rw [map_smul, LinearEquiv.symm_apply_apply])
    have h0 := ng_span_frame P.A hm (fun a b => by
      rw [ng_row_coef P.A (e b) a]; exact Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O M.L _ (hAi _ _))
    have h1 := congrArg (img n) h0
    rw [ng_img_span, ng_img_span] at h1
    have e2 : (fun b => n ((n⁻¹ * s) (P.A.f b))) = fun b => s (P.A.f b) := by
      funext b
      show n (n.symm (s (P.A.f b))) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [e2] at h1
    exact h1
  · have hm : n'⁻¹ * s ∈ P.B.NSet := NSet_mul P.B (NSet_inv P.B hnS') hsNB
    have e : ∀ b, (n'⁻¹ * s) (P.B.f b) = ∑ d, A' d b • P.B.f d := by
      intro b
      show n'.symm (s (P.B.f b)) = _
      rw [hsB, hgn', map_sum]
      exact Finset.sum_congr rfl (fun c _ => by rw [map_smul, LinearEquiv.symm_apply_apply])
    have h0 := ng_span_frame P.B hm (fun a b => by
      rw [ng_row_coef P.B (e b) a]; exact hAi' _ _)
    have h1 := congrArg (img n') h0
    rw [ng_img_span, ng_img_span] at h1
    have e2 : (fun b => n' ((n'⁻¹ * s) (P.B.f b))) = fun b => s (P.B.f b) := by
      funext b
      show n' (n'.symm (s (P.B.f b))) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [e2] at h1
    exact h1
end Formalism.MainNotions.KappaEndpoints
