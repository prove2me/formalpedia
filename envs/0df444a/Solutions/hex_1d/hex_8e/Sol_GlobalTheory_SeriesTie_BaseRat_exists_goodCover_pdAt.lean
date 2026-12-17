-- Prove2me | solution 1 for GlobalTheory.SeriesTie.BaseRat.exists_goodCover_pdAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:01:37.262959+00:00
-- url     : https://prove2.me/submissions/2b8f673a-4820-44de-9f36-e4d6287b5372

import Mathlib
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_39.hex_02.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRatScalarMulIff
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_b2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyAlgHomOfIsIntegral
import Definitions.hex_0b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalPhaseThetaSeriesExpandsCuspFormsSmallFie
import Definitions.hex_42.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodCoverLevelOneOverSmallField
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelDatumReferenceTupleSmallField
import Definitions.hex_96.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DictionaryCharacterRightInvariantCoreLevel
import Definitions.hex_9f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePlaceResidueCharactersValuesMemSmallFieldStatement
import Definitions.hex_91.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSelfDualLatticeIffIntegralFrameMatricesHalf
import Definitions.hex_01.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSelfDualLatticeIffIntegralFrameMatricesHalfStatement
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLevelTypeFormsOfUniversalCoeffReading
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHalfOfAuxiliarySplitLevel
import Definitions.hex_eb.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootInRayClassFieldNatModulus
import Definitions.hex_29.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePlacesTwistPlacesGoodPosition
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodBaseDataWeightEqLiftCoeffModuleWeight
import Definitions.hex_c3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HolomorphicSectionsSpanRestriction
import Definitions.hex_ab.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompatStatement
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_0f.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteReal_FWCentral
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_3e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaPrimeIsAuxiliarySplitSquarefreeLevel
import Theorems.hex_78.hex_b9.Thm_GlobalTheory_SeriesTie_BaseRat_deltaPrime_isAuxiliarySplitSquarefreeLevel
import Theorems.hex_80.hex_b7.Thm_GlobalTheory_SeriesTie_BaseRat_zeta_mem_of_rayIn
import Theorems.hex_f2.hex_7a.Thm_GlobalTheory_SeriesTie_BaseRat_RayIn_mono
import Theorems.hex_92.hex_76.Thm_GlobalTheory_SeriesTie_BaseRat_valuesIn_of_le
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_07.hex_9c.Thm_Formalism_HC_Der_splitK
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_dd.hex_c9.Thm_Formalism_IndefR_FWT_RootC_ne_zero
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_a6.hex_b0.Thm_GlobalTheory_CoverGalois_exists_goodCover_galois
import Theorems.hex_f5.hex_13.Thm_GlobalTheory_CoverSmall_core_le_small
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_CoverSmall_rayIn_of_dvd
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_HalfCharacter_exists_half_of_auxiliary_split_level
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_07.hex_dc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SublevelSplitting_IsAdReps_pos
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_57.hex_3a.Thm_GlobalTheory_LevelEquivCompare_inR
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_d4.hex_1a.Thm_GlobalTheory_TwistField_OneMapOverL_pins
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.IndefR.Links IsDedekindDomain NumberField GlobalTheory.ExportSeries Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels GlobalTheory.ConjTwist
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.SeriesTie GlobalTheory.SeriesTie.BaseRat
variable {D : D7}
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {Rl : RealDat3 D A3 T.Q.c.F} {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd}
  {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S) {κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)}
  {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec}
include YS
namespace GlobalTheory.SeriesTie.BaseRat
theorem _root_.solution (hRF : GlobalTheory.NT.RayField) (hT : LawsJ T) (ha : AlgTie T) (hval : Formalism.L2.Host.ValLL0 D Rl.C)
    (hray : RayIn D (D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde') (embLL0 D).fieldRange)
    (hsp : D.host.cls D.host.pde = PrimeClass.splitK ∧ D.host.cls D.host.pde' = PrimeClass.splitK) (l : ℕ) (j : Fin D.R.m) (n : ℕ)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [Normal ℚ L] (hL : GlobalTheory.CoverSmall.smallF D ≤ L) :
    ∃ C : Cover T ((j : ℕ) + 1) T.σ₀, C.d.pd = pdAt D l ∧ C.σ₂.fieldRange = L.toSubfield ∧ GoodCover T Rl.toRealDat j C n := by
  have hMg : T.Q.l.M = D.host.g 0 * D.host.g 1 := hT.toLawsM.pins.2.1.1
  have haux : IsAuxiliarySplitSquarefreeLevel D T.Q.l.M (pdAt D l) := hMg ▸ deltaPrime_isAuxiliarySplitSquarefreeLevel hsp l
  obtain ⟨I, hK, hprod, hsup⟩ := GlobalTheory.HalfCharacter.exists_half_of_auxiliary_split_level D T hT _ haux
  have hLL : (embLL0 D).fieldRange ≤ L.toSubfield := fun z hz => hL hz
  have h0 := (D.host.g_prime 0).ne_zero
  have h1 := (D.host.g_prime 1).ne_zero
  have h2 := D.host.pde_prime.ne_zero
  have h3 := D.host.pde'_prime.ne_zero
  have hN : T.Q.l.M * pdAt D l ≠ 0 := mul_ne_zero (by rw [hMg]; positivity) haux.1.pos.ne'
  have hray' : RayIn D (T.Q.l.M * pdAt D l) L.toSubfield := by
    refine RayIn_mono hLL (GlobalTheory.CoverSmall.rayIn_of_dvd hRF D hN (by positivity) ?_ hray)
    rw [hMg]
    unfold pdAt
    split_ifs
    · exact ⟨D.host.pde, by ring⟩
    · exact ⟨D.host.pde', rfl⟩
  have hLv : (embLL0 D).fieldRange ≤ (L.val : L →+* ℂ).fieldRange := fun z hz => ⟨⟨z, hLL hz⟩, rfl⟩
  obtain ⟨C, hpd, -, hfr, hG⟩ := GlobalTheory.CoverGalois.exists_goodCover_galois D T Rl.toRealDat hT j (inR j) n _ I haux hK hprod hsup L
    ((GlobalTheory.CoverSmall.core_le_small T Rl cG S YS hT ha j).trans hL) (zeta_mem_of_rayIn hN hray')
    ⟨valuesIn_of_le (hval.mu0 j) hLv, valuesIn_of_le hval.eta hLv⟩ hray'
  exact ⟨C, hpd, hfr, hG⟩
end GlobalTheory.SeriesTie.BaseRat
