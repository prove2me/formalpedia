-- Prove2me | solution 1 for GlobalTheory.SquareIdent.realB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:03:47.710921+00:00
-- url     : https://prove2.me/submissions/a788505c-c269-4d37-86b4-bfb12eb48034

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigThetaKernelIntegrable
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigRouteKernelIntegrableOnUnitaryQuotientStatement
import Definitions.hex_4c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleHypothesesOfStandingStatement
import Definitions.hex_b1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolIntegrableOnIff
import Definitions.hex_62.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRelOfLocalMatching
import Definitions.hex_0e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSBOfIsNatDatum
import Definitions.hex_40.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Zact
import Definitions.hex_4f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularisedComparison
import Definitions.hex_c0.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelLeftInvariantRationalUnitary
import Definitions.hex_7c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameBaseExists
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameCompatibility
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawFramesWeilEquivalence
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFrames
import Definitions.hex_4d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeMemFockAlgebraicThetaVectors
import Definitions.hex_a1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAlgebraicVectorThetaTransformHeisenbergDer
import Definitions.hex_be.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAddEquivSymplecticCoordsOrientedModel
import Definitions.hex_a0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTransformGaussianVacuumIsFiniteDatumStatement
import Definitions.hex_33.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeRealPlacePureDatumStatement
import Definitions.hex_ac.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergDerivativeArchimedeanDirectionStatement
import Definitions.hex_11.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanPreimageRealPlaceLineStatement
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaTripleProportionalToNonzero
import Definitions.hex_e7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFrames
import Definitions.hex_0a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDatumLinear
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompat
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPolynomialVectorReachedByRealDatum
import Definitions.hex_56.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorProductMulPolynomials
import Theorems.hex_39.hex_78.Thm_GlobalTheory_SquareIdent_fockVector_product_mul_polynomials
import Theorems.hex_d1.hex_3d.Thm_GlobalTheory_SquareIdent_ptF_sum
import Theorems.hex_8d.hex_c2.Thm_GlobalTheory_SquareIdent_exists_rd_equiv
import Theorems.hex_63.hex_d5.Thm_GlobalTheory_SquareIdent_exists_iota
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_SquareIdent_sum_tens
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_df.hex_59.Thm_Formalism_ELL_CubeThreeAlt_pair
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx1_ec
import Theorems.hex_42.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx2_ec
import Theorems.hex_38.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx4_ec
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e9.hex_4b.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_sum_tens
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_84.hex_ed.Thm_GlobalTheory_CharPair_SDown_key
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_65.hex_9d.Thm_GlobalTheory_FockHol_CoeffDiff_fock
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_f1.Thm_GlobalTheory_SquareDict_AlgSmall_frSgn_false_cart
import Theorems.hex_4c.hex_58.Thm_GlobalTheory_SquareDict_AlgSmall_isThetaFunction_externalProductOnHermitianSum
import Theorems.hex_35.hex_15.Thm_GlobalTheory_SquareDict_AlgSmall_negFr_cart
import Theorems.hex_70.hex_5a.Thm_GlobalTheory_SquareDict_AlgSmall_rd_theta
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_4a.hex_32.Thm_GlobalTheory_UnipotentCongruenceInverse_key
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_UnitarySwap_SelfDual_pair
import Theorems.hex_36.hex_02.Thm_GlobalTheory_VecTheta_isThetaFunO_of_thetaAt
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.ChainFr Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.SquareIdent
open GlobalTheory.FockAdjoint GlobalTheory.RouteSeesaw GlobalTheory.SquareDict.AlgSmall
namespace GlobalTheory.SquareIdent
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T}, L.Is μ₀ → ∀ (W : G.Weil) (i j : Fin D.R.m)
    (A₁ : Fr (G.V (.grid ↑i ↑j))) (AV : Fr (G.V (.grid ↑i (↑j + 1)))) (AV₁ : Fr (G.V (.grid (↑i + 1) ↑j))),
    GlobalTheory.SquareDict.IsGridFr W _ A₁ → GlobalTheory.SquareDict.IsGridFr W _ AV → GlobalTheory.SquareDict.IsGridFr W _ AV₁ →
    ∃ ι : PolRoute G (.grid i (j + 1)) (.grid i j) (.grid (i + 1) j) →ₗ[ℂ] PolF D (GlobalTheory.Doubling.hsum (G.V (.grid ↑i (↑j + 1))) (G.V (.grid (↑i + 1) ↑j))).rank (G.V (.grid ↑i ↑j)).rank,
      Function.Surjective ι ∧ ∀ (t : T) (B : Frames G) (ρ : RealMatch W) n Φ τ (τ' : TotT G (routeSmall t i j)), HasFlip B t ρ i j n Φ τ τ' →
        ∀ b : PolT G (routeSmall t i j) →₀ ℂ, GlobalTheory.SquareDict.datumB W (tensT W b τ') =
          GlobalTheory.SquareComm.fockF W.ψ W.θ false A₁ (GlobalTheory.SquareComm.frSum AV AV₁) (GlobalTheory.SquareDict.datumB W τ') (ι (toTens b)) := by
  intro D T L sc G μ₀ _ W i j A₁ AV AV₁ h₁ hV hV₁
  obtain ⟨J, hJ, hJ'⟩ := exists_rd_equiv W.ψ_std W.θ_is A₁ AV₁
  obtain ⟨ι, hι, hι'⟩ := exists_iota (G.V (.grid ↑i ↑j)) (G.V (.grid ↑i (↑j + 1))) (G.V (.grid (↑i + 1) ↑j)) J hJ
  refine ⟨ι, hι, fun t B ρ n Φ τ τ' hF a => ?_⟩
  obtain ⟨e, he, ⟨φ₁, φ₂, hφ, -⟩, -⟩ := hF
  have v₁ := ρ.vT_is t i j i.2.le j.2
  have v₂ := ρ.vX_is i j i.2 j.2.le
  have t₁ := fun d hd => GlobalTheory.VecTheta.isThetaFunO_of_thetaAt W.ψ_std W.θ_is (hφ d hd).1.2 v₁.2.theta
  have t₂ := fun d hd => GlobalTheory.VecTheta.isThetaFunO_of_thetaAt W.ψ_std W.θ_is (hφ d hd).2.2 v₂.2.theta
  have c₁ : A₁.cart = W.cart _ := funext fun s => (h₁ s).2
  have cV : AV.cart = W.cart _ := funext fun s => (hV s).2
  have cV₁ : (negFr AV₁).cart = fun s => -W.cart (.grid (i + 1) j) s := funext fun s => by rw [negFr_cart, (hV₁ s).2]
  have o₁ : A₁.onb = W.onb _ := funext fun s => (h₁ s).1
  have oV : AV.onb = W.onb _ := funext fun s => (hV s).1
  have oV₁ : (negFr AV₁).onb = W.onb (.grid (i + 1) j) := funext fun s => (hV₁ s).1
  have ec : (GlobalTheory.SquareComm.frSgn false A₁).cart = A₁.cart := funext (frSgn_false_cart A₁)
  have t₃ := fun d hd => rd_theta W.ψ_std (t₂ d hd)
  refine sum_tens (Z := PureT G (routeSmall t i j)) (fun d (P : PolT G (routeSmall t i j)) =>
      Path.Fam.zip (fun a (f : Sch G a) Q => W.fock a.pair f Q) d P)
    (fun d => box2 (S := (G.V (.grid ↑i ↑j))) (A := (G.V (.grid ↑i (↑j + 1)))) (B := (G.V (.grid (↑i + 1) ↑j))) d.1.2 fun y => d.2 (adjM (G.V (.grid ↑i ↑j)) (negSp (G.V (.grid (↑i + 1) ↑j))) y)) ι
    (GlobalTheory.SquareComm.fockF W.ψ W.θ false A₁ (GlobalTheory.SquareComm.frSum AV AV₁) (GlobalTheory.SquareDict.datumB W τ')) τ' (fun P => ?_) a
  have ef : ∀ f Q, GlobalTheory.SquareComm.fockF W.ψ W.θ false A₁ (GlobalTheory.SquareComm.frSum AV AV₁) f Q =
      ptF W.ψ W.θ A₁ (GlobalTheory.SquareComm.frSum AV AV₁) f Q := fun f Q => by
    unfold GlobalTheory.SquareComm.fockF
    rw [ec]; rfl
  rw [hι', ef]
  refine (ptF_sum W.ψ_std W.θ_is A₁ (GlobalTheory.SquareComm.frSum AV AV₁) τ'.support τ' _
    (fun d hd => isThetaFunction_externalProductOnHermitianSum (t₁ d hd) (t₃ d hd)) _).2.trans (Finset.sum_congr rfl fun d hd => ?_)
  have key := fockVector_product_mul_polynomials W.ψ_std W.θ_is A₁ AV AV₁ (t₁ d hd) (t₃ d hd) P.1.2 (J P.2)
  rw [← hJ' _ (t₂ d hd)] at key
  refine congrArg (τ' d • ·) (key.symm.trans ?_)
  unfold ptF
  rw [c₁, cV, cV₁, o₁, oV, oV₁]
  rfl
end GlobalTheory.SquareIdent
