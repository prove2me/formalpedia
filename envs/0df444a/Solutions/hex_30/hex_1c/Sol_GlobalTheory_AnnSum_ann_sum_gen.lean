-- Prove2me | solution 1 for GlobalTheory.AnnSum.ann_sum_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:33:19.172425+00:00
-- url     : https://prove2.me/submissions/03532987-c5a0-4652-aab1-3499605d54ad

import Mathlib
import Definitions.hex_1a.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsCoreLat
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_a0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplOSmulHalf
import Definitions.hex_af.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DivisiblePontryaginAnnihilatorDuality
import Definitions.hex_0f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardLatticeHalfEqDoubleAnnihilator
import Definitions.hex_f9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteQuotientAnnihilatorStandardLatticeConjHalf
import Definitions.hex_4d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteRepsHalfStandardHomModNsmul
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_dc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNsmulMemStdHom
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_70.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfPointMemSumTranslateOfAnnihilator
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AnnSum_exists_div_half
import Theorems.hex_44.hex_61.Thm_P2M_GlobalTheory_AnnSum_nsmul_smul_comm__ececcfd8dfe8
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_28.hex_d1.Thm_GlobalTheory_AnnConjHalf_ann_conj_half_finite
import Theorems.hex_25.hex_53.Thm_GlobalTheory_AnnConjHalf_half_nsmul
import Theorems.hex_16.hex_92.Thm_GlobalTheory_AnnConjHalf_nsmul_eq_zero_WO
import Theorems.hex_3a.hex_7f.Thm_GlobalTheory_CosDual_actO_add
import Theorems.hex_de.hex_b4.Thm_GlobalTheory_CosDual_half_actO
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_c3.hex_49.Thm_GlobalTheory_DualTransfer_mem_of_double_annihilator
import Theorems.hex_55.hex_67.Thm_GlobalTheory_HalfDoubleAnn_mem_of_ann_ann
import Theorems.hex_95.hex_ac.Thm_GlobalTheory_HalfStdFin_exists_reps_half_stdHom
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_4d.hex_0e.Thm_GlobalTheory_PlaceModel_IsBichar_nsmul
import Theorems.hex_35.hex_2d.Thm_GlobalTheory_PlaceModel_isBichar_symplO
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ce.hex_11.Thm_GlobalTheory_WeilVacMove_actO_add
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows GlobalTheory.CoreOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped ComplexConjugate TensorProduct
open Matrix
open GlobalTheory GlobalTheory.AnnSum
variable {D : D7}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.AnnSum
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (S T : HSp D)
    (Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D) (he : IsIdemSum e Q) (g : GA D T) (Mh : AddSubgroup (WO S T))
    (NA NB NC : ℕ) (hNA : 0 < NA) (hNB : 0 < NB) (hNC : 0 < NC)
    (hA : ∀ u ∈ GlobalTheory.AdForm.stdHom S T, IsHalf e u → NA • u ∈ Mh)
    (hB : ∀ v ∈ Mh, NB • v ∈ GlobalTheory.AdForm.stdHom S T)
    (hC : ∀ u ∈ GlobalTheory.AdForm.stdHom S T, NC • actO S T 1 g u ∈ GlobalTheory.AdForm.stdHom S T)
    (Z : WO S T) (hZ : IsHalf e Z)
    (hyp : ∀ y : WO S T, IsHalf (cA D e) y → (∀ v ∈ Mh, ψ (symplO S T (e • v) y) = 1) →
      (∀ v ∈ Mh, ψ (symplO S T (actO S T 1 g (e • v)) y) = 1) → ψ (symplO S T Z y) = 1) :
    ∃ a ∈ Mh, ∃ b ∈ Mh, Z = e • a + actO S T 1 g (e • b) := by
  classical
  have hee : e * e = e := GlobalTheory.PlaceVec.idemSum_mul_self he
  have hχ := GlobalTheory.PlaceModel.isBichar_symplO S T ψ
  let f1 : WO S T →+ WO S T := AddMonoidHom.mk' (fun v => e • v) (fun a b => smul_add e a b)
  let f2 : WO S T →+ WO S T := AddMonoidHom.mk' (fun v => actO S T 1 g (e • v))
    (fun a b => by rw [smul_add, GlobalTheory.CosDual.actO_add])
  let Lsum : AddSubgroup (WO S T) := Mh.map f1 ⊔ Mh.map f2
  have he_half : ∀ v : WO S T, IsHalf e (e • v) := fun v a b => by
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hee]
  have heint : ∀ u ∈ GlobalTheory.AdForm.stdHom S T, e • u ∈ GlobalTheory.AdForm.stdHom S T := fun u hu =>
    GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ e
      (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← map_mul, hee])) _ hu
  have hN : 0 < NA * (NB * NC) := Nat.mul_pos hNA (Nat.mul_pos hNB hNC)
  have hNL : ∀ u ∈ GlobalTheory.AnnConjHalf.stdHalf S T e, (NA * (NB * NC)) • u ∈ Lsum := by
    intro u hu
    have h1 : NA • u ∈ Lsum := by
      refine AddSubgroup.mem_sup_left ⟨NA • u, hA u hu.1 hu.2, ?_⟩
      change e • (NA • u) = NA • u
      rw [← nsmul_smul_comm']
      congr 1
      exact Matrix.ext fun a b => hu.2 a b
    rw [mul_nsmul]
    exact AddSubgroup.nsmul_mem _ h1 _
  have hLN : ∀ u ∈ Lsum, (NA * (NB * NC)) • u ∈ GlobalTheory.AnnConjHalf.stdHalf S T e := by
    intro u hu
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hu
    obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.1 hy
    obtain ⟨b, hb, rfl⟩ := AddSubgroup.mem_map.1 hz
    refine ⟨?_, ?_⟩
    · rw [smul_add]
      refine add_mem ?_ ?_
      · have h1 : NB • (e • a) ∈ GlobalTheory.AdForm.stdHom S T := by
          rw [nsmul_smul_comm']; exact heint _ (hB a ha)
        have e1 : (NA * (NB * NC)) • f1 a = (NA * NC) • (NB • (e • a)) := by
          rw [← mul_nsmul']; congr 1; ring
        rw [e1]
        exact AddSubgroup.nsmul_mem _ h1 _
      · have h1 : NC • f2 (NB • b) ∈ GlobalTheory.AdForm.stdHom S T := hC _ (heint _ (hB b hb))
        rw [map_nsmul, ← mul_nsmul'] at h1
        have e1 : (NA * (NB * NC)) • f2 b = NA • ((NC * NB) • f2 b) := by
          rw [← mul_nsmul']; congr 1; ring
        rw [e1]
        exact AddSubgroup.nsmul_mem _ h1 _
    · refine GlobalTheory.AnnConjHalf.half_nsmul ?_ _
      intro a' b'
      rw [Matrix.add_apply, mul_add]
      congr 1
      · exact he_half a a' b'
      · exact GlobalTheory.CosDual.half_actO S T e g (e • b) (he_half b) a' b'
  have h2 : ∀ x ∈ halfSub (m := T.rank) (n := S.rank) e, (∀ y ∈ GlobalTheory.AnnConjHalf.annHalf ψ S T e,
      ψ (symplO S T x y) = 1) → x ∈ GlobalTheory.AnnConjHalf.stdHalf S T e := fun x hx H =>
    ⟨GlobalTheory.HalfDoubleAnn.mem_of_ann_ann D ψ hψ S T Q e he x hx (fun y hy hann => H y ⟨hy, hann⟩), hx⟩
  have hann : ∀ y ∈ halfSub (m := T.rank) (n := S.rank) (cA D e), (∀ u ∈ Lsum, ψ (symplO S T u y) = 1) →
      ψ (symplO S T Z y) = 1 := fun y hy h =>
    hyp y hy (fun v hv => h _ (AddSubgroup.mem_sup_left ⟨v, hv, rfl⟩))
      (fun v hv => h _ (AddSubgroup.mem_sup_right ⟨v, hv, rfl⟩))
  have hNx : (NA * (NB * NC)) • Z ∈ GlobalTheory.AnnConjHalf.stdHalf S T e := by
    refine h2 _ (GlobalTheory.AnnConjHalf.half_nsmul hZ _) fun y hy => ?_
    rw [hχ.nsmul]
    refine hann _ (GlobalTheory.AnnConjHalf.half_nsmul hy.1 _) fun u hu => ?_
    rw [← hχ.nsmul]
    have h := hLN u hu
    exact hy.2 _ h.1 h.2
  have key : Z ∈ Lsum := GlobalTheory.DualTransfer.mem_of_double_annihilator (fun x y => ψ (symplO S T x y)) hχ
    (halfSub e) (halfSub (cA D e)) (GlobalTheory.AnnConjHalf.stdHalf S T e) (GlobalTheory.AnnConjHalf.annHalf ψ S T e) Lsum
    (fun u hu => hu.2) (fun u hu => hu.1)
    (sup_le (by rintro _ ⟨v, -, rfl⟩; exact he_half v)
      (by rintro _ ⟨v, -, rfl⟩; exact GlobalTheory.CosDual.half_actO S T e g (e • v) (he_half v)))
    (fun u hu y hy => hy.2 u hu.1 hu.2) h2
    (fun y hy H => ⟨hy, fun x hx hxh => H x ⟨hx, hxh⟩⟩)
    (fun k hk x hx => exists_div_half e k hk x hx)
    (fun k hk y hy => exists_div_half (cA D e) k hk y hy)
    (fun k hk a b hab => by
      have h0 : k • (a - b) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hab
      exact sub_eq_zero.1 (GlobalTheory.AnnConjHalf.nsmul_eq_zero_WO S T hk _ h0))
    (fun k hk => by
      obtain ⟨R, hR⟩ := GlobalTheory.HalfStdFin.exists_reps_half_stdHom D S T Q e he k hk
      refine ⟨(R : Set (WO S T)), R.finite_toSet, fun t ht => ?_⟩
      obtain ⟨r, hr, v, hv, hvh, htv⟩ := hR t ht.1 ht.2
      exact ⟨r, hr, v, ⟨hv, hvh⟩, htv⟩)
    (fun k hk => by
      obtain ⟨R, hR⟩ := GlobalTheory.AnnConjHalf.ann_conj_half_finite D ψ hψ S T Q e he k hk
      refine ⟨(R : Set (WO S T)), R.finite_toSet, fun t ht => ?_⟩
      obtain ⟨r, hr, v, hvh, hv, htv⟩ := hR t ht.1 ht.2
      exact ⟨r, hr, v, ⟨hvh, hv⟩, htv⟩)
    _ hN hNL hLN Z hZ hNx hann
  obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.1 key
  obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.1 hy
  obtain ⟨b, hb, rfl⟩ := AddSubgroup.mem_map.1 hz
  exact ⟨a, ha, b, hb, hyz.symm⟩
end GlobalTheory.AnnSum
