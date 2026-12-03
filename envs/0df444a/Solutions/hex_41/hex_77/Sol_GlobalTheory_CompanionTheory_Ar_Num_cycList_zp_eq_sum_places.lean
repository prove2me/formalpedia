-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.cycList_zp_eq_sum_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:27:42.160774+00:00
-- url     : https://prove2.me/submissions/94882172-e19f-4f98-a73b-461689b9c079

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivCycleMapLocalisation
import Definitions.hex_fd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberZeroOfHorizontalStatement
import Definitions.hex_b9.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberLocalCycleStatement
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_cf.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamily
import Theorems.hex_e3.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_map_map_cast
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_comap_cast_eq
import Theorems.hex_24.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_comap_pointIdeal
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_mem_of_divCycle_ne_zero
import Theorems.hex_df.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_isRelevant_comap
import Theorems.hex_03.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_isRelevant_of_comap
import Theorems.hex_7e.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_isMultiHomog_map
import Theorems.hex_bd.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_eq_of_comap_eq
import Theorems.hex_15.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_exists_prime_of_comap_C
import Theorems.hex_85.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_comap_C_comap_eq
import Theorems.hex_15.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_maximal_le_of_C_mem
import Theorems.hex_f3.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_C_uniformiser_notMem
import Theorems.hex_1d.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Num_divCycle_map_localisation
import Theorems.hex_93.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Num_isMultiHomog_map
import Theorems.hex_8e.hex_6d.Thm_GlobalTheory_T_localization_model_over_place
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_T_point_ideal_comap_prime_lift
import Theorems.hex_f5.hex_ea.Thm_GlobalTheory_T_residue_model_at_prime
import Theorems.hex_1b.hex_e5.Thm_GlobalTheory_T_vertical_number_local_cycle
import Theorems.hex_4f.hex_ac.Thm_GlobalTheory_T_vertical_number_zero_of_horizontal
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_ff.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_full_5416d4f8697b
import Theorems.hex_56.hex_65.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_full_27b78af63e63
import Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpModel_full_8b291331d559
import Theorems.hex_a5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_full_3c31a3970a42
import Theorems.hex_fa.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_full_b510e8e83b66
import Theorems.hex_8a.hex_33.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_full_ee704963d4c9
import Theorems.hex_50.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_full_0c66abb922ae
import Theorems.hex_74.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_full_9be0f785df3c
import Theorems.hex_58.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_full_387bac3abff8
import Theorems.hex_cf.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_full_76382d88c543
import Theorems.hex_53.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_full_d76226a470e7
import Theorems.hex_4b.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_full_6946d5894041
import Theorems.hex_48.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_full_79815419df15
import Theorems.hex_bc.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequalityOneGenerator_full_2e439ceebee9
import Theorems.hex_cb.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequality_full_a7632a1120d1
import Theorems.hex_01.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_full_d6a4a54ce7a1
import Theorems.hex_91.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_full_367751a6f20c
import Theorems.hex_a4.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveShift_full_223a2e4caf0f
import Theorems.hex_ee.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_full_1343954b1686
import Theorems.hex_b9.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_full_2b57b4d2e6f6
import Theorems.hex_36.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_full_d5706813b6b6
import Theorems.hex_6d.hex_91.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_full_22d79644875a
import Theorems.hex_e8.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_full_7918bed01704
import Theorems.hex_82.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_full_66d217133ee1
import Theorems.hex_23.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_full_d5874b23092e
import Theorems.hex_88.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_full_cc691bbcb599
import Theorems.hex_cf.hex_27.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_full_7edb3c42e515
import Theorems.hex_a6.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_full_691111804308
import Theorems.hex_98.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_full_f4fcd26110e0
import Theorems.hex_bb.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_full_2dc75e0b6f64
import Theorems.hex_6a.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_full_7b3fe873157e
import Theorems.hex_7e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_full_e4a37910a9db
import Theorems.hex_cb.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_full_168c8be204f7
import Theorems.hex_1c.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_full_2a840cdbfb6a
import Theorems.hex_61.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_full_f637d4f2f285
import Theorems.hex_ba.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_full_5c18f995faa6
import Theorems.hex_b6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_full_5651e788a99f
import Theorems.hex_61.hex_59.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_full_a6913b264424
import Theorems.hex_5b.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_full_79502d829842
import Theorems.hex_bf.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialDimensionInequality_full_3cc0f9177f7f
import Theorems.hex_84.hex_39.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_full_2db4fff2cfec
import Theorems.hex_62.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ReesAlgebraDim_full_2e5d789dbb84
import Theorems.hex_5b.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_full_9f97c7a61be3
import Theorems.hex_b3.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_full_84d682538147
import Theorems.hex_3b.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ShiftByUniformiser_full_80ad0f2a9b70
import Theorems.hex_ff.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_full_8fe07c1aa7fb
import Theorems.hex_db.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_full_e8abe55b867c
import Theorems.hex_d7.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_full_47011ebc762b
import Theorems.hex_0c.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_full_2811bc85ebb5
import Theorems.hex_36.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_full_77390cb64252
import Theorems.hex_d3.hex_94.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_full_bee9ac9009be
import Theorems.hex_96.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_full_07a10348de93
import Theorems.hex_e8.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_full_95b03c96e5cd
import Theorems.hex_82.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_full_d040b0af54bf
import Theorems.hex_b8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_full_dd96a1e44d7a
import Theorems.hex_8b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_full_e63a9be032be
import Theorems.hex_5e.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_of_divCycle_ne_zero_c222af189275
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (A : Type) [CommRing A] [Algebra A Ω] [IsDedekindDomain A] [Module.Finite ℤ A], Function.Injective (algebraMap A Ω) → HasConstants ℤ A y → ∀ D : ℕ, IsArithVar (mCoordIdeal y) (D + 1) → ∀ (p : Nat.Primes) (Λ : Type) [Fintype Λ] (m : Λ → Ideal A) [∀ l, (m l).IsPrime], Function.Injective m → (∀ n : Ideal A, n.IsPrime → (((p : ℕ) : A) ∈ n ↔ n ∈ Set.range m)) → ∀ (O : Λ → Type) [∀ l, CommRing (O l)] [∀ l, IsDomain (O l)] [∀ l, IsDiscreteValuationRing (O l)] [∀ l, Algebra A (O l)] [∀ l, IsLocalization.AtPrime (O l) (m l)] [∀ l, Algebra (O l) Ω] [∀ l, IsScalarTower A (O l) Ω], ∀ fd : Λ → ℕ, (∀ l, Nat.card (A ⧸ m l) = (p : ℕ) ^ fd l) → ∀ (a : K → ℕ) (f : MRing ι ℤ), IsMultiHomog f a → f ∉ mCoordIdeal y → ∀ L : List (K → ℤ), L.length = D → cycList (divCycle (extTo (ZP p) (mCoordIdeal y)) (MvPolynomial.map (Int.castRingHom (ZP p)) f)) L = ∑ l, (fd l : ℤ) * cycList (divCycle (pointIdeal (O l) y) (MvPolynomial.map (Int.castRingHom (O l)) f)) L := by
  intro K _ _ ι _ Ω _ y A _ _ _ _ hinj hconst D hP p Λ _ m _ hminj hm O _ _ _ _ _ _ _ fd hfd a f hf hfP L hL
  classical
  haveI hpf : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨hcomapA, hlift, hdiv⟩ := GlobalTheory.T.point_ideal_comap_prime_lift K ι Ω y A hconst
  have hmod := fun l => GlobalTheory.T.localization_model_over_place K ι Ω y A hinj hconst D hP (m l) (O l)

  have hcomapO : ∀ l, (pointIdeal (O l) y : Ideal (MRing ι (O l))).comap
      (MvPolynomial.map (Int.castRingHom (O l))) = mCoordIdeal y := fun l => by
    rw [Places.comap_cast_eq (A := A), Places.comap_pointIdeal, hcomapA]
  have hfO : ∀ l, MvPolynomial.map (Int.castRingHom (O l)) f ∉ pointIdeal (O l) y := fun l h =>
    hfP (by rw [← hcomapO l]; exact h)
  have hpm : ∀ l, ((p : ℕ) : A) ∈ m l := fun l => (hm (m l) inferInstance).2 ⟨l, rfl⟩
  have hpmax : ∀ l, ((p : ℕ) : O l) ∈ IsLocalRing.maximalIdeal (O l) := fun l => by
    have e : (IsLocalRing.maximalIdeal (O l)).comap (algebraMap A (O l)) = m l :=
      IsLocalization.AtPrime.comap_maximalIdeal (O l) (m l)
    have h : ((p : ℕ) : A) ∈ (IsLocalRing.maximalIdeal (O l)).comap (algebraMap A (O l)) := by
      rw [e]
      exact hpm l
    simpa [Ideal.mem_comap] using h
  have hp0 : ∀ l, ((p : ℕ) : O l) ≠ 0 := fun l h0 => by
    have h1 : (C (((p : ℕ) : ℤ)) : MRing ι ℤ) ∈ mCoordIdeal y := by
      rw [← hcomapO l, Ideal.mem_comap, MvPolynomial.map_C]
      simp [h0]
    have h2 : ((p : ℕ) : ℤ) ∈ (mCoordIdeal y).comap (C : ℤ →+* MRing ι ℤ) := h1
    rw [hP.2.2.1, Ideal.mem_bot] at h2
    exact p.2.ne_zero (by exact_mod_cast h2)

  have hfacts : ∀ l (W : Ideal (MRing ι (O l))),
      divCycle (pointIdeal (O l) y) (MvPolynomial.map (Int.castRingHom (O l)) f) W ≠ 0 →
      W.IsPrime ∧ IsRelevant W ∧ pointIdeal (O l) y ≤ W ∧ IsMultiHomogIdeal W := fun l W h => by
    obtain ⟨hmin, hrel⟩ := Places.mem_of_divCycle_ne_zero h
    exact ⟨hmin.1.1, hrel, le_sup_left.trans hmin.1.2,
      MinimalPrimeMultiHomog.full (O l) K ι _ W
        (SupSpanMultiHomog.full (O l) K ι _ _ a (hmod l).2.1.multiProj.multiHomog
          (Places.isMultiHomog_map _ hf)) hmin⟩

  have hmult : ∀ l (W : Ideal (MRing ι (O l))), W.IsPrime → IsRelevant W → pointIdeal (O l) y ≤ W →
      divCycle (pointIdeal (O l) y) (MvPolynomial.map (Int.castRingHom (O l)) f) W =
        divCycle (mCoordIdeal y) f (W.comap (MvPolynomial.map (Int.castRingHom (O l)))) := fun l W hW hrel hle => by
    have h1 := GlobalTheory.CompanionTheory.Ar.Num.divCycle_map_localisation K ι A (O l) (m l).primeCompl (pointIdeal A y)
      (MvPolynomial.map (Int.castRingHom A) f) W hW
    rw [Places.map_map_cast, ← (hmod l).1] at h1
    rw [h1, Places.comap_cast_eq (A := A)]
    refine hdiv f _ (Ideal.comap_isPrime _ W) (Places.isRelevant_comap _ hrel) ?_
    rw [← Places.comap_pointIdeal (O := O l)]
    exact Ideal.comap_mono hle
  have hCp : ∀ l (W : Ideal (MRing ι (O l))),
      (C (((p : ℕ) : ℤ)) : MRing ι ℤ) ∈ W.comap (MvPolynomial.map (Int.castRingHom (O l))) ↔
        (C ((p : ℕ) : O l) : MRing ι (O l)) ∈ W := fun l W => by
    rw [Ideal.mem_comap, MvPolynomial.map_C]
    simp
  have hfinZ := DivCycleFiniteSupport.full ℤ K ι (mCoordIdeal y) f
  have hfinl := fun l => DivCycleFiniteSupport.full (O l) K ι (pointIdeal (O l) y)
    (MvPolynomial.map (Int.castRingHom (O l)) f)
  let T : Finset (Ideal (MRing ι ℤ)) :=
    hfinZ.toFinset.filter fun W => (C (((p : ℕ) : ℤ)) : MRing ι ℤ) ∈ W
  let Tl : ∀ l, Finset (Ideal (MRing ι (O l))) := fun l =>
    (hfinl l).toFinset.filter fun W => (C ((p : ℕ) : O l) : MRing ι (O l)) ∈ W
  have hLeft : cycList (divCycle (extTo (ZP p) (mCoordIdeal y))
      (MvPolynomial.map (Int.castRingHom (ZP p)) f)) L =
      ∑ W ∈ T, divCycle (mCoordIdeal y) f W * intNumL (ZMod p) (extTo (ZMod p) W) L := by
    rw [← GlobalTheory.T.vertical_number_local_cycle K ι _ D hP p a f hf hfP L hL]
    unfold vertAt cycEval
    rw [finsum_eq_sum_of_support_subset (s := T)]
    · refine Finset.sum_congr rfl fun W hW => ?_
      beta_reduce
      rw [if_pos (Finset.mem_filter.mp hW).2]
    · intro W hW
      rw [Function.mem_support] at hW
      have h1 := left_ne_zero_of_mul hW
      have h2 := right_ne_zero_of_mul hW
      by_cases hc : (C (((p : ℕ) : ℤ)) : MRing ι ℤ) ∈ W
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfinZ.mem_toFinset.mpr h1, hc⟩)
      · beta_reduce at h2
        rw [if_neg hc] at h2
        exact absurd rfl h2
  have hRight : ∀ l, cycList (divCycle (pointIdeal (O l) y) (MvPolynomial.map (Int.castRingHom (O l)) f)) L =
      ∑ W ∈ Tl l, divCycle (pointIdeal (O l) y) (MvPolynomial.map (Int.castRingHom (O l)) f) W * vNumL W L := fun l => by
    unfold cycList cycEval
    rw [finsum_eq_sum_of_support_subset (s := Tl l)]
    intro W hW
    rw [Function.mem_support] at hW
    have h1 := left_ne_zero_of_mul hW
    have h2 := right_ne_zero_of_mul hW
    have hc : (C ((p : ℕ) : O l) : MRing ι (O l)) ∈ W := by
      by_contra hc
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (O l)
      exact h2 (GlobalTheory.T.vertical_number_zero_of_horizontal (O l) ϖ hϖ K ι _ D (hmod l).2.1 a _ (Places.isMultiHomog_map _ hf) (hfO l) W h1
        (Places.C_uniformiser_notMem (hpmax l) hϖ hc) L hL)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hfinl l).mem_toFinset.mpr h1, hc⟩)
  have hsum : ∑ l, (fd l : ℤ) * cycList (divCycle (pointIdeal (O l) y) (MvPolynomial.map (Int.castRingHom (O l)) f)) L =
      ∑ l, ∑ W ∈ Tl l, (fd l : ℤ) * (divCycle (pointIdeal (O l) y) (MvPolynomial.map (Int.castRingHom (O l)) f) W * vNumL W L) :=
    Finset.sum_congr rfl fun l _ => by rw [hRight l, Finset.mul_sum]

  have hmem : ∀ l (W : Ideal (MRing ι (O l))), W ∈ Tl l →
      divCycle (pointIdeal (O l) y) (MvPolynomial.map (Int.castRingHom (O l)) f) W ≠ 0 ∧
      (C ((p : ℕ) : O l) : MRing ι (O l)) ∈ W := fun l W h => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact ⟨(hfinl l).mem_toFinset.mp h1, h2⟩
  rw [hLeft, hsum, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.2.comap (MvPolynomial.map (Int.castRingHom (O x.1)))) ?_ ?_ ?_ ?_
  · rintro ⟨l, W⟩ hx
    obtain ⟨hne, hc⟩ := hmem l W (Finset.mem_sigma.mp hx).2
    obtain ⟨hWp, hrel, hle, -⟩ := hfacts l W hne
    refine Finset.mem_filter.mpr ⟨hfinZ.mem_toFinset.mpr ?_, (hCp l W).2 hc⟩
    rw [Function.mem_support, ← hmult l W hWp hrel hle]
    exact hne
  · rintro ⟨l₁, W₁⟩ hx₁ ⟨l₂, W₂⟩ hx₂ heq
    obtain ⟨hne₁, hc₁⟩ := hmem l₁ W₁ (Finset.mem_sigma.mp hx₁).2
    obtain ⟨hne₂, hc₂⟩ := hmem l₂ W₂ (Finset.mem_sigma.mp hx₂).2
    obtain ⟨hp₁, hrel₁, hle₁, -⟩ := hfacts l₁ W₁ hne₁
    obtain ⟨hp₂, hrel₂, hle₂, -⟩ := hfacts l₂ W₂ hne₂
    have heq' : W₁.comap (MvPolynomial.map (Int.castRingHom (O l₁))) =
        W₂.comap (MvPolynomial.map (Int.castRingHom (O l₂))) := heq
    have hA : ∀ l (W : Ideal (MRing ι (O l))), pointIdeal (O l) y ≤ W →
        pointIdeal A y ≤ W.comap (MvPolynomial.map (algebraMap A (O l))) := fun l W h => by
      rw [← Places.comap_pointIdeal (O := O l)]
      exact Ideal.comap_mono h
    have hlow : mCoordIdeal y ≤ W₁.comap (MvPolynomial.map (Int.castRingHom (O l₁))) := by
      rw [← hcomapO l₁]
      exact Ideal.comap_mono hle₁
    have hWA : W₁.comap (MvPolynomial.map (algebraMap A (O l₁))) =
        W₂.comap (MvPolynomial.map (algebraMap A (O l₂))) :=
      (hlift _ (Ideal.comap_isPrime _ W₁) (Places.isRelevant_comap _ hrel₁) hlow).unique
        ⟨Ideal.comap_isPrime _ W₁, hA l₁ W₁ hle₁, (Places.comap_cast_eq W₁).symm⟩
        ⟨Ideal.comap_isPrime _ W₂, hA l₂ W₂ hle₂, by rw [heq']; exact (Places.comap_cast_eq W₂).symm⟩
    have hm₁ := Places.comap_C_comap_eq (O := O l₁) (m l₁) hp₁
      (Places.maximal_le_of_C_mem (hp0 l₁) hp₁ hc₁)
    have hm₂ := Places.comap_C_comap_eq (O := O l₂) (m l₂) hp₂
      (Places.maximal_le_of_C_mem (hp0 l₂) hp₂ hc₂)
    have hl : l₁ = l₂ := hminj (by rw [← hm₁, ← hm₂, hWA])
    subst hl
    have := Places.eq_of_comap_eq (O := O l₁) (m l₁) hWA
    subst this
    rfl
  · intro W hW
    obtain ⟨hfin, hc⟩ := Finset.mem_filter.mp hW
    have hne : divCycle (mCoordIdeal y) f W ≠ 0 := hfinZ.mem_toFinset.mp hfin
    obtain ⟨hmin, hrel⟩ := Places.mem_of_divCycle_ne_zero hne
    have hWp : W.IsPrime := hmin.1.1
    obtain ⟨WA, ⟨hWAp, hWAle, hWAc⟩, -⟩ := hlift W hWp hrel (le_sup_left.trans hmin.1.2)
    have hpn : ((p : ℕ) : A) ∈ WA.comap (C : A →+* MRing ι A) := by
      rw [← hWAc, Ideal.mem_comap, MvPolynomial.map_C] at hc
      simpa [Ideal.mem_comap] using hc
    obtain ⟨l, hl⟩ := (hm _ (Ideal.comap_isPrime _ WA)).1 hpn
    obtain ⟨W', hW'p, hW'c⟩ := Places.exists_prime_of_comap_C (O := O l) (m l) hWAp hl.symm
    have hcomp : W'.comap (MvPolynomial.map (Int.castRingHom (O l))) = W := by
      rw [Places.comap_cast_eq (A := A), hW'c, hWAc]
    have hrel' : IsRelevant W' := Places.isRelevant_of_comap (Int.castRingHom (O l)) (hcomp ▸ hrel)
    have hle' : pointIdeal (O l) y ≤ W' := by
      rw [(hmod l).1]
      exact Ideal.map_le_iff_le_comap.mpr (hW'c ▸ hWAle)
    refine ⟨⟨l, W'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨(hfinl l).mem_toFinset.mpr ?_, (hCp l W').1 (hcomp ▸ hc)⟩⟩, hcomp⟩
    rw [Function.mem_support, hmult l W' hW'p hrel' hle', hcomp]
    exact hne
  · rintro ⟨l, W⟩ hx
    obtain ⟨hne, hc⟩ := hmem l W (Finset.mem_sigma.mp hx).2
    obtain ⟨hWp, hrel, hle, hmh⟩ := hfacts l W hne
    dsimp only
    rw [hmult l W hWp hrel hle, GlobalTheory.T.residue_model_at_prime K ι Ω y A hconst (p : ℕ) (m l) (O l) (hpm l) (fd l) (hfd l) W
      hWp hmh hle (Places.maximal_le_of_C_mem (hp0 l) hWp hc) L]
    ring
end GlobalTheory.CompanionTheory.Ar.Num
