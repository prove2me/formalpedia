-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.JB.jEigFin_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:13:06.225859+00:00
-- url     : https://prove2.me/submissions/54fd4f4b-3899-430d-ae46-4728770928ab

import Definitions.hex_0b.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PairDoubleCosetFiniteSupport
import Definitions.hex_e3.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_RunFinOf
import Definitions.hex_1e.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdIrrEquivOfOrdered
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_12.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PJEigB
import Theorems.hex_87.hex_37.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_key_mem
import Theorems.hex_5c.hex_19.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_zs_finite
import Theorems.hex_aa.hex_6d.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_step
import Theorems.hex_54.hex_7f.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_mem_zs
import Theorems.hex_b0.hex_8e.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_ms_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_03.hex_bc.Thm_GlobalTheory_CompanionTheory_TwContraction_step
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_GLq_Opp_step
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_60.hex_f1.Thm_GlobalTheory_HullClasses_key
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_9d.hex_e1.Thm_GlobalTheory_PositiveFormRecursion_step
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6d.hex_e5.Thm_GlobalTheory_UnitaryTransvection_step
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_7c.hex_d3.Thm_PI_UnitaryGroupMassFormula_LCG_DIdx_step
import Theorems.hex_f5.hex_c9.Thm_PI_UnitaryGroupMassFormula_QmMove_step
import Theorems.hex_ef.hex_b3.Thm_PI_WAU_B_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.JB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.Tail.JB
theorem _root_.solution (Pa : Pre E a) (Pb : Pre E b) (w : Pl E) (ϖ : (w.adicCompletion E)ˣ) :
    ∃ (Z : Set ((Fin a → ℂˣ) × (Fin b → ℂˣ))) (m : ℕ), Z.Finite ∧ ∀ (Pa' : Pre E a) (Pb' : Pre E b),
      PreEquiv Pa Pa' → PreEquiv Pb Pb' →
      Module.finrank ℂ (GlobalTheory.PRep.fixed (pairAt Pa' Pb' w) (I2 a b w)) ≤ m ∧
        ∀ ξa ξb, JEig Pa' Pb' w ϖ ξa ξb → (ξa, ξb) ∈ Z := by
  let KS : Set ((Fin Pa.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E)) × (Fin Pb.c → GlobalTheory.LocGL.IrrGL (w.adicCompletion E))) :=
    (Set.univ.pi fun _ => Set.range fun i => Pa.cls i w) ×ˢ (Set.univ.pi fun _ => Set.range fun i => Pb.cls i w)
  have hKS : KS.Finite :=
    (Set.Finite.pi fun _ => Set.finite_range _).prod (Set.Finite.pi fun _ => Set.finite_range _)
  refine ⟨⋃ κ ∈ KS, ZS Pa Pb w ϖ κ, ∑ κ ∈ hKS.toFinset, MS Pa Pb w κ,
    hKS.biUnion fun κ _ => zs_finite Pa Pb w ϖ κ, fun Pa' Pb' ha hb => ?_⟩
  have hκS : (key Pa w Pa', key Pb w Pb') ∈ KS := ⟨key_mem Pa Pa' w ha, key_mem Pb Pb' w hb⟩
  have h : ∃ p, Good Pa Pb w (key Pa w Pa', key Pb w Pb') p := ⟨(Pa', Pb'), ha, hb, rfl, rfl⟩
  have hG : Good Pa Pb w (key Pa w Pa', key Pb w Pb') h.choose := h.choose_spec
  have hs := step Pa Pb w ϖ Pa' h.choose.1 Pb' h.choose.2 ha hb hG.1 hG.2.1 hG.2.2.1 hG.2.2.2
  exact ⟨show fr w (Pa', Pb') ≤ _ from (hs.1.trans (ms_eq Pa Pb w _ h).symm).trans_le
      (Finset.single_le_sum (f := MS Pa Pb w) (fun _ _ => Nat.zero_le _) (hKS.mem_toFinset.2 hκS)),
    fun ξa ξb hJ => Set.mem_biUnion hκS (mem_zs Pa Pb w ϖ _ h (ξa, ξb) (hs.2 ξa ξb hJ))⟩
end PositivityTheory.Rg.BcB.F.Tail.JB
