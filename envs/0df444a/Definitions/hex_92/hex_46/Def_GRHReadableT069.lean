-- Prove2me | Definitions.hex_92.hex_46.Def_GRHReadableT069
-- name    : GRHReadableT069
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:24:24.924707+00:00
-- url     : https://prove2.me/theorems/9246b2c9-e813-56cf-b8ab-5be5ff435a57
-- title:
--   Definitions bundle GRHReadableT069 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 62 declarations of that development: 19 definitions, 1 inductive type or structure, 1 instance and 41 theorems. The definitions and types are `GRHReadable.New.Variety.IsTodaCancellation`, `GRHReadable.New.Variety.PerfectLine.discTwist`, `GRHReadable.New.Variety.PerfectLine.glueLinear`, `GRHReadable.New.Variety.PerfectLine.gluing`, `GRHReadable.New.Variety.PerfectLine.oneSub`, `GRHReadable.New.Variety.PerfectLine.origin`, `GRHReadable.New.Variety.PerfectLine.pairProj`, `GRHReadable.New.Variety.PerfectLine.pointOrTorus`, `GRHReadable.New.Variety.PerfectLine.pointOrTorusTwist`, `GRHReadable.New.Variety.PerfectLine.projFirst`, `GRHReadable.New.Variety.PerfectLine.twoDiscs`, `GRHReadable.New.Variety.TestOver.ofSelf`, `GRHReadable.New.Variety.TestOver.restrictScalars`, `GRHReadable.New.Variety.TestOver.structurePt`, `GRHReadable.New.Variety.algToBaseChange`, `GRHReadable.New.Variety.etaOneClass`, `GRHReadable.New.Variety.multihomFamily`, `GRHReadable.New.Variety.multihomogeneousIdeal`, `GRHReadable.New.Variety.projSpace.affinePoint`, `GRHReadable.New.Variety.projSpace.mk`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.PointClass.ProjectiveSpace`, `Lib.Cohomology.ProjectiveLine.ConstantLineFormula`, `Lib.Cohomology.ProjectiveLine.PerfectLine`, `Lib.Cohomology.ProjectiveLine.TiltedLineFormula`, `Lib.Cohomology.SmoothBaseChange`, `Lib.General.Algebra.PerfectAlgebras`, `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.Descent.AlmostDescent`, `Lib.PadicComparison.Duality.GoodPairs`.
--
--   **Imports.** It imports the bundles `GRHReadableT048`, `GRHReadableT053`, `GRHReadableT054`, `GRHReadableT055` and `GRHReadableT057` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT085`, `GRHReadableT086` and `GRHReadableT088`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_15.hex_35.Def_GRHReadableT053
import Definitions.hex_65.hex_de.Def_GRHReadableT054
import Definitions.hex_79.hex_da.Def_GRHReadableT055
import Definitions.hex_f2.hex_8b.Def_GRHReadableT057

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Perfect algebras, étale algebras over perfect rings, and constant Laurent polynomials

Fix a prime p (the class `ThePrime p`). An algebra is perfect when x ↦ x^p is bijective; for hp :
p = 0, `frobPow hp 1` is this map x ↦ x^p as a ring endomorphism, and O♭ denotes the tilt of the
ring of integers of ℂ_p. The file constructs perfections of quotients and perfected blow-up charts,
and it shows that étale algebras lift along surjections and are perfect over a perfect base in which
p = 0. It also proves that a Laurent polynomial that is a polynomial both in T and in T⁻¹ is
constant.

## Main definitions and results

* `New.Variety.perfectRing_monoidAlgebra`: O♭[G] is perfect when G is a module over the non-negative
  rationals.
* `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape`,
  `New.Variety.perfectRing_tensor`: if p = 0 in S, perfect S-algebras are closed under wide
  pushouts, so, for perfect S, under tensor products.
* `New.Variety.exists_perfection_quotient`: the perfection of B/t, for p = 0 in the base.
* `New.Variety.exists_perfect_blowup_charts`: for f, g in a perfect algebra B over a perfect ring
  with p = 0, perfected charts B₁ (where g ∣ f) and B₂ (where f ∣ g) form an exact sequence
  B → B₁ × B₂ → B₀ → 0; the proof splits Laurent polynomials by
  `New.Variety.surjective_toLaurent_add_invert`.
* `New.Variety.exists_etale_lift`: an étale algebra over a quotient of C lifts to an étale algebra
  over C.
* `New.Variety.perfectRing_of_etale`: an étale algebra over a perfect ring in which p = 0 is
  perfect.

Notions from other files:
* `New.Variety.PadicTest.tilt`: The functor from p-adic tests to commutative O^♭-algebras sending a
  test S to its tilt S^♭.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.AlmostDescent` for sources.
-/

noncomputable section

/-! ## Constant Laurent polynomials -/

namespace New.Variety

variable {p : ℕ}
/-!
## Perfect algebras, tensor products and blow-up charts

The category `New.Variety.PerfectAlg S` of perfect S-algebras, mostly for a ring S with p = 0. The
tilt of a p-adic test (`New.Variety.PadicTest`) is a perfect O♭-algebra.
-/

section PerfectAlgebras

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.PerfectClosure _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.AlgHom _root_.Polynomial _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Period _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.Algebra.TensorProduct _root_.CategoryTheory.ObjectProperty _root_.CharP

/-! ### Perfect algebras and Frobenius -/

variable {S : Type} [CommRing S] [ThePrime p]

open _root_.AddMonoidAlgebra in
/-- For a commutative additive monoid G that is a module over the non-negative rationals, the
monoid algebra O♭[G] is perfect: x ↦ x^p is bijective on it. Here p is the fixed prime and
O♭ = `OFlat` is the tilt of the ring of integers of ℂ_p, a perfect ring of characteristic p. -/
lemma perfectRing_monoidAlgebra (G : Type) [AddCommMonoid G] [Module ℚ≥0 G] :
    PerfectRing OFlat[G] p := by
  -- Frobenius is the composite of two ring isomorphisms: multiplication by `p` on the exponents
  -- and Frobenius on the coefficients.
  let e : OFlat[G] ≃+* OFlat[G] :=
    mapDomainRingEquiv _ (DistribMulAction.toAddEquiv₀ G (p : ℚ≥0) (NeZero.ne _)) *
      mapRingEquiv G (frobeniusEquiv OFlat p)
  have he : e.toRingHom = frobPow natCast_eq_zero_of_algebra_oFlat 1 := by
    ext
    · simp [e, frobenius_def]
    · simp [e, ← Nat.cast_smul_eq_nsmul ℚ≥0, DistribMulAction.toAddEquiv₀]
  refine perfectRing_of_bijective_frobPow natCast_eq_zero_of_algebra_oFlat ?_
  simpa [← he] using e.bijective

open _root_.LaurentPolynomial hiding C

/-! ### Algebras over a ring with p = 0: colimits and perfection -/

/-- If p = 0 in S, a wide pushout (indexed by any type J) of perfect S-algebras is perfect. -/
lemma PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape (hp : (p : S) = 0) (J : Type*) :
    IsClosedUnderColimitsOfShape (fun A : CommAlg S ↦ PerfectRing A p) (WidePushoutShape J) := by
  -- Frobenius is a natural endomorphism `τ` of the forgetful functor to rings, invertible on the
  -- diagram. The functor preserves connected colimits, so `τ` is invertible at the colimit too.
  refine ⟨fun A ⟨c⟩ ↦ ?_⟩
  have hp_alg (B : CommAlg S) : (p : B) = 0 := natCast_eq_zero_of_algebra hp B
  let F : CommAlg S ⥤ CommRingCat := (commAlgCatEquivUnder (.of S)).functor ⋙ Under.forget _
  let τ : F ⟶ F :=
    { app B := CommRingCat.ofHom (frobPow (hp_alg B) 1)
      naturality := by aesop_cat (add simp [F, commAlgCatEquivUnder]) }
  have (j : WidePushoutShape J) : PerfectRing (c.diag.obj j) p := c.prop_diag_obj j
  have : IsIso (c.diag.whiskerLeft τ) :=
    (isoOfAppBijective _ fun j ↦ bijective_frobPow_one (hp_alg (c.diag.obj j))).isIso_hom
  have : IsIso (τ.app A) := isIso_app_coconePt_of_preservesColimit _ τ _ c.isColimit
  exact perfectRing_of_bijective_frobPow (hp_alg A) (ConcreteCategory.bijective_of_isIso (τ.app A))

/-! ### Tensor products and blow-up charts -/

lemma perfectRing_tensor (hp : (p : S) = 0) [PerfectRing S p] (B D : PerfectAlg S) :
    PerfectRing (B.obj ⊗[S] D.obj) p := by
  -- The tensor product is the pushout of `B` and `D` over `S`, and all three rings are perfect.
  have h_pushout :=
    IsPushout.of_is_coproduct (B.obj.binaryCofanIsColimit D.obj) CommAlgCat.isInitialSelf
  refine (PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape hp
    WalkingPair).colimitsOfShape_le _
    ⟨{ diag := _, ι := _, isColimit := h_pushout.isColimit, prop_diag_obj := ?_ }⟩
  -- The vertices of the span are `S`, `B` and `D`.
  rintro (_ | _ | _)
  exacts [inferInstanceAs (PerfectRing S p), B.property, D.property]

/-- Let S be perfect with p = 0 and i a map from a perfect S-algebra B to an S-algebra A. Suppose
that for every field k and every map a : B → k some injective map η from k to a perfect S-algebra
makes η ∘ a factor through i. Then i is injective after tensoring with any perfect S-algebra. -/
lemma injective_rTensor_of_field_maps_factor (hp : (p : S) = 0) [PerfectRing S p]
    (B : PerfectAlg S) {A : Type} [CommRing A] [Algebra S A] (i : B.obj →ₐ[S] A)
    (h_factor : ∀ (k : Type) [Field k] [Algebra S k] (a : B.obj →ₐ[S] k),
      ∃ (K : PerfectAlg S) (η : k →ₐ[S] K.obj) (ψ : A →ₐ[S] K.obj),
        Injective η ∧ ψ.comp i = η.comp a)
    (D : PerfectAlg S) : Injective (i.toLinearMap.rTensor D.obj) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  -- `B ⊗ D` is perfect, so reduced; it suffices that `x` lies in every prime `J`.
  have : IsReduced (B.obj ⊗[S] D.obj) := isReduced_of_perfectRing (perfectRing_tensor hp B D)
  refine IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 fun J _ ↦ ?_)
  let φ := IsScalarTower.toAlgHom S (B.obj ⊗[S] D.obj) J.ResidueField
  obtain ⟨K, η, ψ, h_inj, hψ⟩ := h_factor _ (φ.comp includeLeft)
  -- `η ∘ φ` factors through `A ⊗ D`, so it kills `x`.
  have factor (u : B.obj ⊗[S] D.obj) : η (φ u) =
      productMap ψ (η.comp (φ.comp includeRight)) (i.toLinearMap.rTensor D.obj u) := by
    induction u with
    | tmul b d =>
      have hb : ψ (i b) = η (φ (b ⊗ₜ 1)) := AlgHom.congr_fun hψ b
      simp [hb, ← map_mul]
    | add u v hu hv => simp [hu, hv]
  simpa [φ] using show φ x = 0 from h_inj (by simp [factor, hx])

end PerfectAlgebras

/-! ## Étale algebras over quotients and over perfect rings -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.AlmostDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HasBaseChange end GRHReadable.New.Variety.HasBaseChange
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Almost coefficients, v-descent for perfect algebras and acyclicity of tilt points

The tilt O♭ (`New.Period.OFlat`) has maximal ideal 𝔪 (`New.Variety.MaxIdealFlat`) and contains p♭
(`New.Variety.pFlat`); N is an O♭-module killed by p♭. The coefficient functor
`New.Variety.almostCoeff N` sends an O♭-algebra b to b ⊗ N ⊗ 𝔪, a case of
`New.Variety.tensorCoeff`.
For these coefficients, a map of perfect O♭-algebras that is onto on points in tilts of tests is a
cover. By Čech descent, the points of a perfect algebra in tilts are acyclic. Auxiliary results
treat 𝔪² = 𝔪 and Witt vectors of O♭-algebras.

## Main definitions and results

* `New.Variety.isCover_of_points`: if p^♭ kills N, a map b → b' of perfect O^♭-algebras that is onto
  on points with values in tilts of tests is a cover (`New.Variety.IsCover`) for the coefficients
  D ↦ D ⊗ N ⊗ 𝔪.
* `New.Variety.isAcyclicAt_perfectTilt`: for N killed by p♭, the points of a perfect O♭-algebra in
  tilts of tests are acyclic (`New.Variety.IsAcyclicAt`) for the coefficients b ↦ b ⊗ N ⊗ 𝔪. This
  holds on the category of perfect O♭-algebras.
* `New.Variety.isAcyclicOnPerfect_almostCoeff`: the same on all O♭-algebras, for b perfect.

Notions from other files:
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.
* `New.Variety.moduleCoeff`, `New.Variety.tensorWith`: A functor Φ to S-modules regarded as
  coefficients for cohomology, and M ⊗_S Φ for an S-module M.
* `New.Variety.pFlat`: The element p^♭ = ξ mod p of O^♭ = A_inf/p, the zeroth Witt coefficient of
  the generator ξ of the kernel of θ.
* `New.Variety.PadicTest`: A non-empty family of cells (`New.Variety.IsCell`) with a ring map from
  O_C = `New.OC` to their product; `TiltRing` is the tilt of the product.

## Relation to the literature

Known result: Almost acyclicity of the structure sheaf for the v-topology. The statement holds for
any perfect algebra over the tilt of O_C, as cohomology on products of complete absolutely
integrally closed valuation rings modulo p♭, with the maximal ideal put into the coefficients so
that the result is exact. The proof passes to a valuation ring. Source: P. Scholze, Étale cohomology
of diamonds, arXiv 1709.07343 (2017), Theorem 8.7, Proposition 8.8; for perfect rings B. Bhatt, P.
Scholze, Projectivity of the Witt vector affine Grassmannian, Invent. Math. 209 (2017), Theorem 4.1;
points argument O. Gabber, S. Kelly, Points in algebraic geometry, J. Pure Appl. Algebra 219 (2015),
Theorem 2.3.
-/

noncomputable section

namespace New.Variety

/-!
## Almost coefficient functors and idempotence of 𝔪

`New.Variety.MaxIdealFlat.exists_smul_eq` is a sharp form of 𝔪² = 𝔪: every element of 𝔪 is s • k
with k in 𝔪 and s nilpotent modulo a given t ≠ 0.
-/

/-!
## The zeroth Witt coefficient and p-torsion-freeness

An O^♭-algebra b is an algebra over A_inf = W(O^♭) through the zeroth Witt coefficient.
-/

/-!
## v-descent for almost coefficients

* Suppose a relative class z with coefficients E ⊗ D ⊗ N ⊗ 𝔪 is nonzero, of least degree. It is
  pushed along maps E → E' (`New.Variety.tensorPush`) and stays nonzero up to a valuation ring V
  (`New.Variety.exists_maximal_tensorPush_ne_zero`,
  `New.Variety.exists_perfect_valuationRing_factor`);
* `New.Variety.exists_faithfullyFlat_padicTest`, `New.Variety.tensorPush_quotient_ne_zero`: to a
  quotient of V over which the tilt of a test is faithfully flat;
* `New.Variety.faithfullyFlat_descent`: there it vanishes, as this point of b lifts to b'.

`New.Variety.PerfectAlg` S is the category of perfect S-algebras, `New.Variety.H` K F n is Ext^n(K,
F) for functors to abelian groups, and `New.Variety.relFreeAb` U = ℤ[Y]/ℤ[U], for a subfunctor U of
Y, gives relative cohomology. For an object X, h_X = Hom(X, −).
-/

section VDescent

open _root_.RingHom hiding mk
open _root_.LinearMap hiding lTensor rTensor mk ker rTensor_tensor
open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period _root_.ValuationRing _root_.Module _root_.NeZero _root_.Algebra _root_.TensorProduct.Algebra _root_.Ideal.Algebra _root_.ULift _root_.IsLocalRing _root_.Module.IsLocalRing _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.TensorProduct.AlgebraTensorModule _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.HasBaseChange _root_.Filter _root_.Localization _root_.CategoryTheory.Localization _root_.CategoryTheory.MonoidalCategory _root_.Module.Flat _root_.WittVector _root_.AlgHom
open _root_.ModuleCat hiding ofHom

variable {p : ℕ} [ThePrime p] {S M : Type}
  {M' M'' V A : Type _} [CommRing S] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [CommRing V] [CommRing A]
  (N : Type) [AddCommGroup N] [Module OFlat N] [Algebra OFlat S] [Module S M] [Module S M']
  [Module S M''] {a b d : PerfectAlg S} (φ : b ⟶ d) {C : Type 1} [Category C]
  {K : AbFunctor C} {n : ℕ} {Φ : C ⥤ ModuleCat S} {z : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n}
  {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}

/-! ### Two facts of commutative algebra over O^♭ -/

attribute [local instance] GRHReadable.New.Variety.instIsScalarTower_solutions
open _root_.CategoryTheory.Limits.WidePushout in
/-- Let S be an O^♭-algebra and φ: b → d a map of perfect S-algebras. On perfect S-algebras, the
(m+1)-fold fibre power of h_d over h_b (`New.Variety.cech`) is representable: there are a perfect
S-algebra D and a point z of the fibre power at D such that, for every A, the map h_D(A) → fibre
power at A induced by z is bijective. -/
lemma exists_repr_cech (m : ℕ) :
    ∃ (D : PerfectAlg S) (z : cech (reprMap φ) m D),
      AllBijective fun A : PerfectAlg S ↦ pointMap z A := by
  -- The representing object is the wide pushout `d ⊗_b ⋯ ⊗_b d` of `m + 1` copies of `φ`, which
  -- exists among perfect algebras; the universal point is the family of its coprojections.
  have h_closed (J : Type) :
      IsClosedUnderColimitsOfShape (fun A : CommAlg S ↦ PerfectRing A p) (WidePushoutShape J) :=
    PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape (S := S)
      natCast_eq_zero_of_algebra_oFlat J
  have : HasColimitsOfShape (WidePushoutShape (Fin (m + 1))) (PerfectAlg S) := inferInstance
  refine ⟨widePushout b (fun _ : Fin (m + 1) ↦ d) fun _ ↦ φ, ⟨fun i ↦ ⟨ι (fun _ ↦ φ) i⟩, ?_⟩,
    fun A ↦ bijective_iff_has_inverse.mpr ?_⟩
  · simp [reprMap, reprFunctor, DFunLike.coe, arrow_ι fun _ ↦ φ]
  -- The inverse glues `m + 1` maps `d ⟶ A` that agree on `b` to one map out of the pushout.
  refine ⟨fun e ↦ ⟨desc (φ ≫ (e.val 0).down) (fun i ↦ (e.val i).down)
      fun i ↦ congrArg ULift.down (e.property i 0)⟩, fun g ↦ ?_, fun e ↦ ?_⟩
  · -- A map out of the pushout is determined by its composites with the coprojections.
    refine ULift.down_injective (.symm ?_)
    apply eq_desc_of_comp_eq
    exacts [fun _ ↦ rfl, (arrow_ι_assoc _ 0 g.down).symm]
  · -- The glued map, composed with the `i`-th coprojection, is the `i`-th map.
    exact Subtype.ext (funext fun i ↦ ULift.down_injective (ι_desc (fun _ ↦ φ) ..))

/-! ### Reduction to valuation rings -/

end VDescent

/-!
## Acyclicity of points in tilts

`New.Variety.IsAcyclicAt φ F B` says that the functor Hom(B, φ –) with coefficients F∘φ has
cohomology F(B), in degree 0. `New.Variety.IsAcyclicOnPerfect F` says this for the tilt functor and
every perfect O♭-algebra B.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Projective space as a functor, and injective pull-back along Noether normalisation

Projective space `ℙ^d` over a field `k` is defined as a functor on `k`-algebras. It is the test
variety on which the Hodge–Tate map is shown not to kill the class of a point.

## Main definitions and results

* `New.Variety.projSpace`: `A ↦` unimodular vectors in `A ^ (d + 1)` modulo units of `A`.
* `New.Variety.projSpace.stdChart`, `New.Variety.projSpace.hasAtlas`: the `d + 1` standard charts
  form an atlas.
* `New.Variety.projSpace.lineProductMap`: a map `ℙ^d × ℙ¹ → ℙ^(d+1)`, used for induction on the
  dimension; `New.Variety.projSpace.isUnit_mul_sum_of_mul_eq_zero` and
  `New.Variety.projSpace.exists_eq_map_affinePoint_of_mul_eq_zero` describe the points where all
  its coordinates but the first vanish.
* `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective`: pull-back along the
  projection to `ℙ^d` of a subfunctor of `Y × ℙ^d` that contains the graph of a Noether
  normalisation is injective on cohomology of `p`-adic tests.

Notions from other files:
* `New.Variety.unimodular`: the subfunctor of affine `d`-space of vectors whose entries generate
  the unit ideal.
* `New.Variety.IsCoordsWithUnit L x v`: `v` is a vector of homogeneous coordinates, for the line
  bundle `L`, of the point `x` of `Y`, and some entry of `v` is a unit.
* `New.Variety.CutsOutLocus.IsHomogeneousSolution k g v`: every homogeneous polynomial over `k` that
  vanishes at `g` vanishes at `v`.
* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the values at `g` of the linear forms
  `Λ 0, …, Λ d` satisfy no non-zero homogeneous relation, and the cone of `g` is integral over them.
* `New.Variety.IsTest`: a test ring: reduced, absolutely integrally closed, and any `a`, `b`
  admit an idempotent `e` with `a ∣ e * b` and `b ∣ (1 - e) * a`.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

/-! ## Projective space as a functor, standard charts and a product map -/

section ProjectiveSpace

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.Fin _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalRing _root_.MvPolynomial _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.Set _root_.Set

variable (k : Type) [Field k] (d : ℕ)

/-! ### Points of projective space -/

namespace New.Variety.projSpace

variable {k d} {A : CommAlg k} {v w : Fin (d + 1) → A} (i : Fin (d + 1))

/-- For `v` in `A ^ (d + 1)` whose entries generate the unit ideal (`h`), the point
`[v 0 : … : v d]` of projective `d`-space. -/
def mk (v : Fin (d + 1) → A) (h : span (Set.range v) = ⊤) : projSpace k d A :=
  Quot.mk _ ⟨{ down := v }, h⟩

/-- For `v` in `A ^ d`, the point of projective `d`-space with coordinate `1` in place `i` and the
entries of `v` in the other places. -/
abbrev affinePoint (v : Fin d → A) : projSpace k d A :=
  mk (i.insertNth 1 v) (span_eq_top_of_isUnit i (by simp))

/-! ### The map `ℙ^d × ℙ¹ → ℙ^(d+1)` -/

end New.Variety.projSpace

end ProjectiveSpace

/-!
## Injectivity of pull-back along a Noether normalisation

The proof of `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective` is a transfer
argument (`New.Variety.exists_transfer_map`) over the Galois hull
`New.Variety.CutsOutLocus.IsNoetherNormalization.exists_galois_closure`; its two density conditions
are checked near each maximal ideal of a test ring.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.PerfectLine
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The perfect projective line glued from two perfect discs has the cohomology of a point

The perfect projective line on p-adic tests S is a model on which classes on ℙ¹ are computed. Its
two discs are represented in the tilt S^♭ by O^♭[ℚ≥0], and its torus by O^♭[ℚ].

* `New.Variety.PerfectLine.gluing`: the gluing map ℤ[torus ⊔ point] → ℤ[two discs]; it is injective
  (a monomorphism). Its cokernel plays the role of the perfect line with the point ∞ killed.
* `New.Variety.PerfectLine.oneSub_comp_gluing`: the operators 1 − (T^s ↦ χ(s) T^s) commute with the
  gluing map.
* `New.Variety.PerfectLine.isCohomEquiv_gluing_tilt`,
  `New.Variety.PerfectLine.isCohomEquiv_gluing_generic`: over each test c the gluing map induces
  bijections on cohomology. This holds for coefficients G(S^♭), where G is built from an O^♭-module
  N and is assumed acyclic on perfect rings. It also holds for S[1/p].
* `New.Variety.PerfectLine.subsingleton_H_cokernel_gluing`: then M ⊗ cokernel has no cohomology, for
  every M with flat values.

Idea: all cohomology is in degree 0, where the map is the splitting of a Laurent polynomial into two
parts according to the sign of the exponent. `New.Period.OFlat` is O^♭, the tilt of the ring of
integers O_C of ℂ_p.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A). ℤ[Y] has flat base change (`HasFlatBaseChange`) when tensoring by a
  flat module M commutes with its cohomology with module coefficients.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` for sources.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.AddMonoidAlgebra _root_.GRHReadable.New.Period _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.Variety.PadicTest _root_.NNRat
open _root_.CommAlgCat hiding of

namespace PerfectLine

variable {p : ℕ} [ThePrime p]
  (χ : Multiplicative ℚ →* OFlat) {S : Type} [AddCommMonoid S]
  (f : S →+ ℚ) (g : ℚ≥0 →+ ℚ) {b b' : CommAlg OFlat} (a : ULift.{1} Bool)
  (X : PadicTest ⥤ Type 1 := onePointFunctor PadicTest)

/-! ### The discs, the torus and the gluing map -/

variable (B : ULift.{1} Bool → CommAlg OFlat)
  (ψ : CommAlg OFlat ⥤ CommAlg OFlat := 𝟭 (CommAlg OFlat))

/-- The family of two `O^♭`-algebras: the ring `O^♭[ℚ]` of the perfect torus at the index `true`,
and the ring `O^♭` of a point at the index `false`. -/
def pointOrTorus : ULift.{1} Bool → CommAlg OFlat
  | ⟨true⟩ => monoidAlg ℚ
  | ⟨false⟩ => CommAlgCat.of OFlat OFlat

lemma pointOrTorus_true : pointOrTorus ⟨true⟩ = monoidAlg ℚ := rfl

lemma pointOrTorus_false : pointOrTorus ⟨false⟩ = CommAlgCat.of OFlat OFlat := rfl

/-- Two affine lines with all roots of the coordinate: for an endofunctor ψ of O^♭-algebras (default
the identity), the disjoint union of two copies of the functor of points of ψ(O^♭[ℚ_{≥0}]) in the
tilts of p-adic tests. -/
abbrev twoDiscs : PadicTest ⥤ Type 1 := tiltPointsSum (fun _ ↦ monoidAlg ℚ≥0) ψ

/-- The map ℤ[torus ⊔ point] → ℤ[two discs] sending a point t of the torus to t⁻¹ in the disc
`false` minus t in the disc `true`, and the point to the origin of the disc `false`. -/
abbrev gluing : freeAb (tiltPointsSum pointOrTorus ψ) ⟶ freeAb (twoDiscs ψ) :=
  freeAb.desc
    (fun
      | _, ⟨⟨true⟩, t⟩ =>
        .of ⟨⟨false⟩, ⟨ψ.map (discToTorus (-coeHom)) ≫ t.1⟩⟩ -
          .of ⟨⟨true⟩, ⟨ψ.map (discToTorus coeHom) ≫ t.1⟩⟩
      | _, ⟨⟨false⟩, t⟩ =>
        FreeAbelianGroup.of ⟨⟨false⟩, ⟨ψ.map (evalZero (pointOrTorus { down := false })) ≫ t.1⟩⟩)
    (by bound)

variable {B : ULift.{1} Bool → CommAlg OFlat} (Δ : ∀ b : ULift.{1, 0} Bool, B b ⟶ B b)
  {N : ModuleCat OFlat}

/-! ### Origins, the operator 1 − Δ, and injectivity of the gluing map -/

/-- For a set-valued functor X on p-adic tests (by default the point), the morphism
ℤ[X] → ℤ[two discs] sending every point to the origin T = 0 of the disc with index a. -/
abbrev origin : freeAb X ⟶ freeAb twoDiscs :=
  freeAb.desc (fun _ _ ↦ FreeAbelianGroup.of ⟨a, ⟨evalZero _⟩⟩) fun _ _ _ _ ↦ by
    congr
    simp

/-- The map ℤ[Hom(B_true, S^♭) ⊔ Hom(B_false, S^♭)] → ℤ[Hom(B_true, S^♭)] that keeps the points
of the first part and sends those of the second to 0. -/
abbrev projFirst : freeAb (tiltPointsSum B) ⟶ freeAb (tilt ⋙ reprBy (B ⟨true⟩)) :=
  freeAb.desc (fun | _, ⟨⟨true⟩, t⟩ => FreeAbelianGroup.of t | _, ⟨⟨false⟩, _⟩ => 0) (by bound)

/-- For endomorphisms Δ_b of the O^♭-algebras B_b, the endomorphism 1 − Δ of the functor S ↦
ℤ[⊔_b Hom(B_b, S^♭)], sending [x] to [x] − [x∘Δ_b]. -/
abbrev oneSub : freeAb (tiltPointsSum B) ⟶ freeAb (tiltPointsSum B) :=
  freeAb.desc (fun _ x ↦ .of x - .of ⟨x.fst, ⟨Δ x.fst ≫ x.2.down⟩⟩) (by bound)

/-- The endomorphism `T^s ↦ χ(s) T^s` of the ring of the torus, and the identity of the ring of
the point. -/
def pointOrTorusTwist : ∀ i : ULift.{1} Bool, pointOrTorus i ⟶ pointOrTorus i
  | ⟨true⟩ => charTwist χ (AddMonoidHom.id ℚ)
  | ⟨false⟩ => 𝟙 (pointOrTorus ⟨false⟩)

/-- The endomorphism `T^s ↦ χ(s) T^s` of the ring of the disc `true`, and `T^s ↦ χ(-s) T^s` of
the ring of the disc `false`. -/
def discTwist : ULift.{1} Bool → (monoidAlg ℚ≥0 ⟶ monoidAlg ℚ≥0)
  | ⟨true⟩ => charTwist χ coeHom
  | ⟨false⟩ => charTwist χ (-coeHom)

/-- The twist of either disc fixes the evaluation at `T = 0`. -/
lemma discTwist_comp_evalZero : discTwist χ a ≫ evalZero b = evalZero b := by
  rcases a with ⟨_ | _⟩ <;> simp only [discTwist, charTwist_comp_evalZero]

/-- The gluing map commutes with the operators `1 - Δ`, where `Δ` is the twist by `χ` on the
torus and on the two discs, and the identity on the point. -/
lemma oneSub_comp_gluing :
    oneSub (pointOrTorusTwist χ) ≫ gluing = gluing ≫ oneSub (discTwist χ) := by
  -- Check on generators: `charTwist` fixes evaluation at `0` (the point) and is compatible with the
  -- inclusions of the rings of the two discs in the ring of the torus.
  refine freeAb.hom_ext ?_
  rintro _ ⟨⟨_ | _⟩, t⟩
  · simp [pointOrTorusTwist, evalZero_comp, discTwist_comp_evalZero]
  · -- On a point of the torus both sides are the same four terms, grouped in two ways.
    simp [pointOrTorusTwist, discTwist, charTwist_comp_discToTorus_assoc, sub_sub_sub_comm]

/-- In `O^♭[ℚ]`, the monomial of the absolute value `mabs s` is `T^t` for the rational
`t = s.nnabs`. -/
lemma of_mabs_eq_single_nnabs (s : Multiplicative ℚ) :
    of OFlat ℚ (mabs s) = single ((s.nnabs : ℚ≥0) : ℚ) (1 : OFlat) :=
  rfl

/-- The gluing map is a monomorphism: on each test it has a retraction. -/
instance instMonoFunctorPadicTestAbGluingIdCommAlgOFlat : Mono gluing := by
  -- Two maps out of the ring of the torus that agree on `T ^ |s|` agree on `T ^ s`: the exponents
  -- where they agree form a subgroup.
  have h_epi : Epi (discToTorus coeHom) := by
    refine ⟨fun x y h_comp ↦ hom_ext (algHom_ext' (MonoidHom.ext fun s ↦ ?_) (by ext))⟩
    refine mabs_mem_iff (H := MonoidHom.eqLocus ..).mp ?_
    show x (of OFlat ℚ (mabs s)) = y (of OFlat ℚ (mabs s))
    rw [of_mabs_eq_single_nnabs]
    simpa using congrArg (fun φ ↦ φ (single s.nnabs (1 : OFlat))) h_comp
  -- On each test `gluing` has a retraction: a point of the disc `false` goes to the point `∗`; a
  -- point of the disc `true` goes to `∗ - t` if it comes from a point `t` of the torus (unique by
  -- `h_epi`), and to `∗` otherwise.
  refine (NatTrans.mono_iff_mono_app _).mpr fun c ↦ SplitMono.mono
    ⟨AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun ⟨⟨b⟩, ⟨t⟩⟩ ↦
      .of ⟨⟨false⟩, ⟨structureMap⟩⟩ -
        cond b (extend (fun s ↦ discToTorus coeHom ≫ s) (fun s ↦ .of ⟨⟨true⟩, ⟨s⟩⟩) 0 t) 0), ?_⟩
  dsimp [freeAb, AddCommGrpCat.free]
  ext ⟨⟨_ | _⟩, ⟨t⟩⟩
  · -- Over the point, a point is an algebra map out of `O^♭`, so it is the structure map.
    simp [freeAb.desc, freeAb]
    rcongr
  · simp [freeAb.desc, freeAb, Injective.extend_apply h_epi.left_cancellation]

open _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.LinearEquiv _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison

/-- For a test `c` and a perfect `O^♭`-algebra `b`, the algebra `c^♭ ⊗ b` is a perfect ring. -/
lemma perfectRing_tensorLeft_tilt (c : PadicTest) (b : CommAlg OFlat) (hb : PerfectRing b p) :
    PerfectRing ((tensorLeft (tilt c)) b) p :=
  perfectRing_tensor natCast_eq_zero_of_algebra_oFlat ⟨tilt c, c.isPerfectTorsionFree_tilt.1⟩
    ⟨b, hb⟩

/-- If the coefficient functor `G = – ⊗ N` is acyclic on perfect `O^♭`-algebras (for b perfect,
Hom(b, –^♭) has cohomology G(b) in degree 0 and none above), then `ℤ[⊔_b Hom(ψ(B_b), –^♭)]` has no
cohomology in positive degree with coefficients in `S ↦ G(S^♭)`, for `O^♭`-algebras `B_b` indexed by
`Bool` and an endofunctor `ψ` with the `ψ(B_b)` perfect. -/
lemma subsingleton_H_freeAb_tiltPointsSum
    (h_acyclic : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff N)))
    (B : ULift.{1} Bool → CommAlg OFlat) (ψ : CommAlg OFlat ⥤ CommAlg OFlat)
    (h_perf : ∀ b : ULift.{1} Bool, PerfectRing (ψ (B b)) p) (n : ℕ) :
    Subsingleton (H (freeAb (tiltPointsSum B ψ)) (tilt ⋙ moduleCoeff (tensorCoeff N)) (n + 1)) := by
  -- Each part has no cohomology in positive degree, and cohomology turns the disjoint union into a
  -- product.
  have h_part (b : ULift.{1} Bool) (m : ℕ) :
      Subsingleton (H (freeAb (tilt ⋙ reprBy (ψ (B b))))
        (tilt ⋙ moduleCoeff (tensorCoeff N)) (m + 1)) :=
    (isBijective_reprBy_iff.1 (h_acyclic (ψ (B b)))).2 m
  exact (sigma_bijective ..).injective.subsingleton

/-- For `O^♭`-algebras `B_b` indexed by `Bool` and an endofunctor `ψ` of `O^♭`-algebras such that
the `ψ(B_b)` are perfect rings, the functor `ℤ[⊔_b Hom(ψ(B_b), –^♭)]` has flat base change. -/
lemma hasFlatBaseChange_freeAb_tiltPointsSum (B : ULift.{1} Bool → CommAlg OFlat)
    (ψ : CommAlg OFlat ⥤ CommAlg OFlat) (h_perf : ∀ b : ULift.{1} Bool, PerfectRing (ψ (B b)) p) :
    HasFlatBaseChange (freeAb (tiltPointsSum B ψ)) := by
  -- `M ⊗ –` commutes with the finite product, and each part is representable by a perfect
  -- algebra, so it has flat base change.
  intro S T M instS instT instAlg instM instSM instTM instTower instFlat Φ n
  let e : M ⊗[S] H (freeAb (tiltPointsSum B ψ)) (moduleCoeff Φ) n ≃ₗ[S]
      ∀ b : ULift.{1} Bool, M ⊗[S] H (freeAb (tilt ⋙ reprBy (ψ (B b)))) (moduleCoeff Φ) n :=
    (ofBijective (.pi fun _ ↦ mapₗ ..) (sigma_bijective ..)).lTensor M ≪≫ₗ piRight ..
  refine (bijective_iff_of_comm_sq (fun x ↦ ?_) e.bijective (sigma_bijective ..)).2
    (.piMap fun _ ↦ hasFlatBaseChange_of_iso_reprBy homTiltIso.symm ..)
  induction x with
  | tmul m y => simp [e, mapₗ, map_push, funext_iff]
  | add x y hx hy => simp_all [e, mapₗ, funext_iff]

/-- The projection of a pair `(y₀, y₁)` of elements of `O^♭[ℚ≥0]` to `y₀` (for `false`) or to
`y₁` (for `true`). -/
def pairProj (b : Bool) :
    ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0) ⟶ ModuleCat.of OFlat (monoidAlg ℚ≥0) :=
  ModuleCat.ofHom (cond b (.snd ..) (.fst ..))

/-- The `O^♭`-linear maps that describe the gluing map in degree `0`. A pair `(y₀, y₁)` of
elements of `O^♭[ℚ≥0]` goes to the value `y₀(0)` in the ring `O^♭` of the point, and to
`y₀(T⁻¹) - y₁(T)` in the ring `O^♭[ℚ]` of the torus. -/
def glueLinear : ∀ b : ULift.{1} Bool,
    ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0) ⟶
      (asModules (𝟭 (CommAlg OFlat))) (pointOrTorus b)
  | ⟨false⟩ => pairProj false ≫ (asModules (𝟭 (CommAlg OFlat))).map (evalZero _)
  | ⟨true⟩ =>
    pairProj false ≫ (asModules (𝟭 (CommAlg OFlat))).map (discToTorus (-coeHom)) -
      pairProj true ≫ (asModules (𝟭 (CommAlg OFlat))).map (discToTorus coeHom)

/-- The map `(y₀, y₁) ↦ (y₀(0), y₀(T⁻¹) - y₁(T))` from pairs of elements of `O^♭[ℚ≥0]` to pairs
in `O^♭ × O^♭[ℚ]` is bijective. -/
lemma bijective_glueLinear :
    Bijective fun x : monoidAlg ℚ≥0 × monoidAlg ℚ≥0 ↦
      (glueLinear ⟨false⟩ x, glueLinear ⟨true⟩ x) := by
  -- The inverse sends `(a, w)` to `(a + w₋, a - w₊)`, where `w₊` and `w₋(T⁻¹)` are the parts of
  -- `w` of exponent `≥ 0` and `< 0`.
  have {B : Type} [CommRing B] [Algebra OFlat B] :
      ZeroHomClass (OFlat[ℚ≥0] →ₐ[OFlat] B) OFlat[ℚ≥0] B :=
    RingHomClass.toAddMonoidHomClass.toZeroHomClass
  let split : (ℚ →₀ OFlat) →ₗ[OFlat] OFlat[ℚ≥0] × OFlat[ℚ≥0] :=
    Finsupp.linearCombination OFlat fun t : ℚ ↦
      if 0 ≤ t then (0, -single t.toNNRat 1) else (single (-t).toNNRat 1, 0)
  let glueInv : OFlat × OFlat[ℚ] →ₗ[OFlat] OFlat[ℚ≥0] × OFlat[ℚ≥0] :=
    .coprod (Algebra.linearMap OFlat _) (split ∘ₗ (coeffLinearEquiv OFlat).toLinearMap)
  refine (ofLinearMap (.prod (glueLinear ⟨false⟩).hom (glueLinear ⟨true⟩).hom) glueInv
    ?glue_comp_inv ?inv_comp_glue : (OFlat[ℚ≥0] × OFlat[ℚ≥0]) ≃ₗ[OFlat] OFlat × OFlat[ℚ]).bijective
  · -- The gluing maps after the inverse are the identity of `O^♭ × O^♭[ℚ]`: check it on `1` and on
    -- the monomials `T^t`, whose image under the inverse depends on the sign of `t`.
    dsimp +zetaDelta [glueLinear, pairProj, pointOrTorus, Bool.cond_true, Bool.cond_false]
    ext : 3
    · simp
    · simp
    · simp
      split_ifs with h_nonneg
      · simp_all [Rat.coe_toNNRat, ← single_neg]
      · simp_all [le_of_lt, Rat.coe_toNNRat]
  · -- The inverse after the gluing maps is the identity of `O^♭[ℚ≥0] × O^♭[ℚ≥0]`: check it on the
    -- monomials of each factor; for `T^a` in the first factor the case `a = 0` is done separately.
    dsimp +zetaDelta [glueLinear, pairProj, pointOrTorus, Bool.cond_true, Bool.cond_false]
    ext : 3
    · simp
      split_ifs with h_zero
      · simp_all [← one_def, Prod.ext_iff]
      · simp_all
    · simp

lemma perfectRing_monoidAlg_nnrat : PerfectRing (monoidAlg ℚ≥0) p := by
  simp [perfectRing_monoidAlgebra]

lemma perfectRing_pointOrTorus (b : ULift.{1} Bool) : PerfectRing (pointOrTorus b) p := by
  rcases b with ⟨_ | _⟩
  · simp [pointOrTorus_false, instPerfectRingOFlat]
  · simp [pointOrTorus_true, perfectRing_monoidAlgebra]

/-- For a test `c`, the target `ℤ[two discs]` of the gluing map formed with the algebras `c^♭ ⊗ B`
has flat base change. -/
lemma hasFlatBaseChange_freeAb_twoDiscs (c : PadicTest) :
    HasFlatBaseChange (freeAb (twoDiscs (tensorLeft (tilt c)))) :=
  hasFlatBaseChange_freeAb_tiltPointsSum _ _ fun _ ↦
    perfectRing_tensorLeft_tilt c _ perfectRing_monoidAlg_nnrat

/-- For a test `c`, the source `ℤ[torus ⊔ point]` of the gluing map formed with the algebras
`c^♭ ⊗ B` has flat base change. -/
lemma hasFlatBaseChange_freeAb_tiltPointsSum_pointOrTorus (c : PadicTest) :
    HasFlatBaseChange (freeAb (tiltPointsSum pointOrTorus (tensorLeft (tilt c)))) :=
  hasFlatBaseChange_freeAb_tiltPointsSum _ _ fun b ↦
    perfectRing_tensorLeft_tilt c _ (perfectRing_pointOrTorus b)

/-- Let `G` be the coefficient functor `b ↦ b ⊗ N` on `O^♭`-algebras, and assume it is acyclic on
perfect algebras: for every perfect `O^♭`-algebra b, the functor S ↦ Hom(b, S^♭) on p-adic tests has
cohomology `G(b)` in degree 0 with coefficients S ↦ G(S^♭). Then for every p-adic test `c`, the
gluing map ℤ[torus ⊔ point] → ℤ[two discs] is an equivalence for the coefficients S ↦ G(S^♭), that
is, it induces bijections on all Extⁿ. Here the discs are the points of c^♭ ⊗ O^♭[ℚ≥0] in tilts, and
the map sends t to t⁻¹ in disc `false` minus t in disc `true`, and the point to the origin of disc
`false`. -/
lemma isCohomEquiv_tensorCoeff_gluing (c : PadicTest)
    (h_acyclic : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff N))) :
    IsCohomEquiv (tilt ⋙ moduleCoeff (tensorCoeff N)) (gluing (tensorLeft (tilt c))) := by
  -- Source and target are sums of two functors `Hom(ψc (A b), –^♭)` with `ψc (A b)` perfect, so
  -- their cohomology is `∏ b, G (ψc (A b))`, in degree `0`. Both products are identified with
  -- `U Y = (c^♭ ⊗ Y) ⊗ N` for `Y` the module of pairs of elements of `monoidAlg ℚ≥0`, compatibly
  -- with `gluing`.
  let G : AbFunctor (CommAlg OFlat) := moduleCoeff (tensorCoeff N)
  let ψc : CommAlg OFlat ⥤ CommAlg OFlat := tensorLeft (tilt c)
  let L : CommAlg OFlat ⥤ ModuleCat OFlat := asModules (𝟭 (CommAlg OFlat))
  let U : AbFunctor (ModuleCat OFlat) :=
    tensorWith (S := OFlat) OFlat (tilt c) ⋙ moduleCoeff (tensorRight N)
  -- The section of `G` attached to `x : U Y` by linear maps `f b` from `Y` to the rings `A b`.
  let sectionOfMaps {Y : ModuleCat OFlat} (A : ULift.{1} Bool → CommAlg OFlat)
      (f : ∀ b, Y ⟶ L (A b)) (x : U Y) : freeAb (tiltPointsSum A ψc) ⟶ tilt ⋙ G :=
    freeAb.desc (fun _ t ↦ G.map t.snd.down (U.map (f t.fst) x))
      (by solve_by_elim [G.map_comp_apply])
  -- In degree `0`: `U` keeps finite products, so `U Y` is the product of the
  -- `U (A b) = G (ψc (A b))`, and these are the sections of the parts.
  have h_sections {Y : ModuleCat OFlat} (A : ULift.{1} Bool → CommAlg OFlat)
      (hA : ∀ b, PerfectRing (A b) p) (f : ∀ b, Y ⟶ L (A b))
      (hf : Bijective fun x ↦ (f ⟨false⟩ x, f ⟨true⟩ x)) :
      Bijective (mk₀ ∘ sectionOfMaps A f) := by
    have h_perf (b : ULift.{1} Bool) : PerfectRing (ψc (A b)) p :=
      perfectRing_tensorLeft_tilt c (A b) (hA b)
    have h_zero (b : ULift.{1} Bool) :
        Bijective ((Comparison.restrict tilt G).homOfValue (𝟙 (tilt ⋙ reprBy (ψc (A b))))) :=
      (isBijective_reprBy_iff.1 (h_acyclic (ψc (A b)))).1
    have h_prod : Bijective fun (x : U Y) b ↦ U.map (f b) x := by
      have h_pair : Bijective fun x : U Y ↦ (U.map (f ⟨false⟩) x, U.map (f ⟨true⟩) x) :=
        hf.map_prod (U ⋙ forget _)
      refine (bijective_iff_existsUnique _).2 fun y ↦ ?_
      simpa [funext_iff] using h_pair.existsUnique (y ⟨false⟩, y ⟨true⟩)
    refine (bijective_iff_of_comm_sq (fun _ ↦ ?_) (.comp (.piMap h_zero) h_prod)
      (sigma_bijective ..)).2 (.piMap fun _ ↦ mk₀_bijective ..)
    ext
    simpa [H.map] using congrArg _ freeAb.hom_ext
  have h_perf_discs (_ : ULift.{1} Bool) : PerfectRing (monoidAlg ℚ≥0) p :=
    perfectRing_monoidAlg_nnrat
  rintro (_ | n)
  · -- In degree `0`, pulling the section `sectionOfMaps _ (fun b ↦ pairProj b.down) x` back along
    -- `gluing` gives `sectionOfMaps pointOrTorus glueLinear x`.
    have h_pullback :
        ⇑(H.map (tilt ⋙ G) (gluing ψc) 0) ∘ mk₀ ∘
            sectionOfMaps (fun _ ↦ monoidAlg ℚ≥0) (fun b ↦ pairProj b.down) =
          mk₀ ∘ sectionOfMaps pointOrTorus glueLinear := by
      -- `G (ψc b)` and `U (L b)` are the same module `(c^♭ ⊗ b) ⊗ N`, with the same maps.
      have h_GU {b b' : CommAlg OFlat} (g : b ⟶ b') : G.map (ψc.map g) = U.map (L.map g) := rfl
      ext
      simp [H.map]
      congr
      apply freeAb.hom_ext
      rintro _ ⟨⟨_ | _⟩⟩
      all_goals
        simp [sectionOfMaps, glueLinear, h_GU, L, -Functor.comp_obj]
        -- The two sides differ only in how the maps are coerced to functions.
        rfl
    refine ((h_sections _ h_perf_discs (fun b ↦ pairProj b.down) bijective_id).of_comp_iff _).1 ?_
    rw [h_pullback]
    exact h_sections pointOrTorus perfectRing_pointOrTorus glueLinear bijective_glueLinear
  · -- In positive degree both groups vanish.
    have h_vanish (A : ULift.{1} Bool → CommAlg OFlat) (hA : ∀ b, PerfectRing (A b) p) :
        Subsingleton (H (freeAb (tiltPointsSum A ψc)) (tilt ⋙ G) (n + 1)) :=
      subsingleton_H_freeAb_tiltPointsSum h_acyclic A ψc
        (fun b ↦ perfectRing_tensorLeft_tilt c (A b) (hA b)) n
    exact ⟨fun x y _ ↦ (h_vanish _ h_perf_discs).elim x y,
      fun y ↦ ⟨0, (h_vanish _ perfectRing_pointOrTorus).elim _ y⟩⟩

/-- Let `G` be the coefficient functor `b ↦ b ⊗ N` on `O^♭`-algebras, acyclic on perfect
`O^♭`-algebras, and form the gluing map with the algebras `c^♭ ⊗ B`. Its target and its source have
flat base change, and it induces bijections on cohomology with coefficients in `S ↦ G(S^♭)`. -/
lemma isCohomEquiv_gluing_tilt (c : PadicTest)
    (h_acyclic : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff N))) :
    HasFlatBaseChange (freeAb (twoDiscs (tensorLeft (tilt c)))) ∧
    HasFlatBaseChange (freeAb (tiltPointsSum pointOrTorus (tensorLeft (tilt c)))) ∧
    IsCohomEquiv (tilt ⋙ moduleCoeff (tensorCoeff N)) (gluing (tensorLeft (tilt c))) :=
  ⟨hasFlatBaseChange_freeAb_twoDiscs c, hasFlatBaseChange_freeAb_tiltPointsSum_pointOrTorus c,
    isCohomEquiv_tensorCoeff_gluing c h_acyclic⟩

open _root_.Algebra.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor in
/-- The perfect projective line has the cohomology of a point. For an endofunctor ψ of
`O^♭`-algebras, `gluing ψ` is the map ℤ[torus ⊔ point] → ℤ[two discs] of functors on p-adic tests,
where the discs are the points of ψ(O^♭[ℚ≥0]) in tilts; it sends t in the torus to t⁻¹ in the disc
`false` minus t in the disc `true`, and the point to the origin of the disc `false`, so its cokernel
for ψ = id is the perfect line with a point collapsed. Suppose that for every p-adic test `c` the
gluing with ψ = c^♭ ⊗ − induces bijections Extⁿ(ℤ[two discs], F) → Extⁿ(ℤ[torus ⊔ point], F) for all
n; then for every `S` whose values are flat ℤ-modules, every Extⁿ(S ⊗ coker gluing, F) is zero. -/
lemma subsingleton_H_cokernel_gluing {F : AbFunctor PadicTest}
    (h_rep : ∀ c : PadicTest, IsCohomEquiv F (gluing (tensorLeft (tilt c))))
    (S : AbFunctor PadicTest) [HasFlatValues S] :
    ∀ n : ℕ, Subsingleton (H (abTensor S (Limits.cokernel (gluing (𝟭 (CommAlg OFlat))))) F n) := by
  -- It suffices that `S ⊗ gluing` be an equivalence, and by dévissage `S` may be taken to be
  -- `ℤ[⊔ h_{c j}]`, with `h_c = reprBy c` the functor represented by `c`. Then
  -- `h_{c j} × Hom(B, –^♭) = Hom((c j)^♭ ⊗ B, –^♭)` turns `S ⊗ gluing` into the sum of the maps in
  -- the hypothesis.
  suffices h_eqv : IsCohomEquiv F ((abTensor S).map gluing) from
    (isCohomEquiv_iff_subsingleton (.map ⟨ShortComplex.exact_cokernel gluing⟩ (abTensor S))).1 h_eqv
  -- Dévissage of the comparison along `– ⊗ gluing`.
  have h_devissage := (Comparison.id F).devissage (abTensor.flip _) (abTensor.flip.map gluing)
  refine Comparison.IsBijective.eqv (h_devissage.allBijective_of_allBijective_sigma_reprBy
    (fun ι c n ↦ ?_) S)
  let ψ (j : ι) : CommAlg OFlat ⥤ CommAlg OFlat := tensorLeft (tilt (c j))
  -- A map out of `(c j)^♭ ⊗ B b` is sent to its two restrictions; `tilt` is fully faithful.
  let u (B : ULift.{1} Bool → CommAlg OFlat) :
      (sigma fun j ↦ tiltPointsSum B (ψ j)) ⟶ (sigma fun j ↦ reprBy (c j)) ⊗ tiltPointsSum B :=
    { app _ := ↾fun ⟨j, b, t⟩ ↦
        (⟨j, ⟨tilt.preimage (tensorInl ≫ t.down)⟩⟩, ⟨b, ⟨tensorInr ≫ t.down⟩⟩)
      naturality d d' f := by
        ext ⟨j, b, t⟩
        have h_restrict : tilt.preimage ((tensorInl ≫ t.down) ≫ tilt.map f) =
            tilt.preimage (tensorInl ≫ t.down) ≫ f := by
          rw [Functor.preimage_comp, Functor.preimage_map]
        exact Prod.ext (Sigma.ext rfl (heq_of_eq (congrArg ULift.up h_restrict))) rfl }
  have hu_bijective (B : ULift.{1} Bool → CommAlg OFlat) (d : PadicTest) : Bijective (u B d) := by
    -- The inverse sends a pair of maps to the induced map on the tensor product.
    let uInv : ((sigma fun j ↦ reprBy (c j)) ⊗ tiltPointsSum B).obj d →
        (sigma fun j ↦ tiltPointsSum B (ψ j)).obj d :=
      fun (⟨j, ⟨f⟩⟩, ⟨b, ⟨t⟩⟩) ↦ ⟨j, b, ⟨ofHom (productMap (tilt.map f).hom t.hom)⟩⟩
    refine bijective_iff_has_inverse.mpr ⟨uInv, fun ⟨j, b, t⟩ ↦ ?_, fun ⟨⟨j, ⟨f⟩⟩, b, ⟨t⟩⟩ ↦ ?_⟩
    · -- An algebra map out of `(c j)^♭ ⊗ B b` is determined by its two restrictions.
      have h_product :
          productMap (t.down.hom.comp includeLeft) (t.down.hom.comp includeRight) = t.down.hom :=
        Algebra.TensorProduct.ext (productMap_left ..) (productMap_right ..)
      simp [uInv, u]
      -- What is left is `h_product` inside the constructors.
      congr
    · simp [uInv, u, ← ofHom_comp]
  -- So the cohomology of `ℤ[⊔ h_{c j}] ⊗ ℤ[⊔ Hom(B b, –^♭)]` is the product over `j` of that of
  -- the `ℤ[⊔ Hom((c j)^♭ ⊗ B b, –^♭)]`.
  let v (B : ULift.{1} Bool → CommAlg OFlat) :
      freeAb (sigma fun j ↦ tiltPointsSum B (ψ j)) ⟶
        abTensor (freeAb (sigma fun j ↦ reprBy (c j))) (freeAb (tiltPointsSum B)) :=
    freeAb.map (u B) ≫ freeAb.prod _ _
  have hv_bijective (B : ULift.{1} Bool → CommAlg OFlat) : Bijective fun x j ↦
      map F (freeAb.map (sigma.ι (fun j ↦ tiltPointsSum B (ψ j)) j)) n (map F (v B) n x) :=
    have hv_eqv : IsCohomEquiv F (v B) :=
      (IsCohomEquiv.of_bijective (hu_bijective B)).comp_iff.2 (.of_isIso _)
    (sigma_bijective ..).comp (hv_eqv n)
  -- The square commutes already on generators of the sources, since the maps `discToTorus` and
  -- `evalZero` do not change the restriction to `(c j)^♭`.
  have h_square (j : ι) :
      gluing (ψ j) ≫ freeAb.map (sigma.ι (fun k ↦ twoDiscs (ψ k)) j) ≫ v (fun _ ↦ monoidAlg ℚ≥0) =
        freeAb.map (sigma.ι (fun k ↦ tiltPointsSum pointOrTorus (ψ k)) j) ≫ v pointOrTorus ≫
          (abTensor (freeAb (sigma fun k ↦ reprBy (c k)))).map gluing := by
    refine freeAb.hom_ext ?_
    rintro _ ⟨⟨_ | _⟩⟩
    all_goals
      change _ = _ ⊗ₜ _
      simp [u, v, ψ, sigma.ι, tmul_sub, ← Category.assoc, ← ofHom_comp,
        MonoidalCategoryStruct.whiskerLeft, freeAb.prod, tensorInl]
      -- `freeAb.prod` sends the generator of a pair `(a, b)` to `a ⊗ b`, by definition.
      rfl
  refine (bijective_iff_of_comm_sq (fun x ↦ ?_) (hv_bijective _) (hv_bijective _)).2
    (.piMap fun j ↦ h_rep (c j) n)
  ext j
  simpa [← H.map_comp, ψ] using congrArg (fun φ ↦ map F φ n x) (h_square j)

end PerfectLine

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.TiltedLineFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PerfectLine end GRHReadable.New.Variety.PerfectLine
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Leray–Hirsch bases and the projective line formula for the tilted theory

The first part works over the tests `New.Variety.TestOver A` with coefficients killed by `ℓ`. Here
`A` is an absolutely integrally closed local domain in which the prime `ℓ` is invertible (the
instance `New.Variety.InvertsPrime A ℓ`). The projective line formula
(`New.Variety.TorsionCoeff.HasLineFormula`) says that the classes 1 and η identify Ext(S,
F) ⊕ Ext(S, F) with Ext(S, F) taken over the category of points of ℙ¹; here η is
`New.Variety.TorsionCoeff.cupClass`, the product with `New.Variety.etaClass` at the tautological
point of ℙ¹.

## Main definitions and results

* `New.Variety.isLerayHirschBasis_of_forall_isField`: bijectivity passes from the fields under a
  test to the test, given `New.Variety.IsDetectedAtPoints` (zero sets of classes are open;
  invariance under field extension).
* `New.Variety.exists_isLerayHirschBasis_of_isCohomDense`: a basis exists on the special fibre
  `New.Variety.IdealFamily.ofMaximalIdeal`.
* `New.Variety.isDetectedAtPoints_projLine`: the locally constant `ℤ/ℓ`-valued functions on pairs
  (test over `A`, point of ℙ¹) satisfy `New.Variety.IsDetectedAtPoints`.
* `New.Variety.exists_isTodaCancellation`: from a square `δ' ≫ i = i ≫ δ` with `i` a monomorphism,
  the product η of the classes of two short exact sequences is cancelled
  (`New.Variety.IsTodaCancellation`): after an exact functor that makes the cokernel of `i` acyclic,
  the product with a class ω is onto, and the pull-back of η m along `j` determines the pull-back of
  m along `ε`.
* `New.Variety.isLerayHirschBasis_lineBasis_of_injective`: two conditions on the product with η that
  give the formula at S.
* `New.Variety.hasLineFormula_tiltTheory`: the formula, from the cover of the perfect ℙ¹ by two
  discs.

Notions from other files:
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.lerayHirsch`: For classes θ_i in Ext^{d_i}(ΦG, F), the Leray–Hirsch map w ↦ Σ
  θ_i∘Φ(w_i) from finitely supported families in total Ext(S, G) to total Ext(ΦS, F);
  `New.Variety.IsLerayHirschBasis` says that it is bijective.
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups.
* `New.Variety.projLine`: The projective line as a functor on rings: B goes to the set of points
  (1 + uv : v) with u, v in B, that is, pairs (u, v) modulo `New.Variety.projLineSetoid`.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).

## Relation to the literature

Known result: Künneth formula over a field for mod-ℓ étale cohomology, in Leray–Hirsch form. It is
proved here only over the special fibre of an absolutely integrally closed local domain. It states
that a basis of the cohomology over the residue field that contains a given non-zero class stays a
basis over every test ring of the special fibre. Source: SGA 4 XVII 5.4.3; Milne, Étale Cohomology
VI.8.

See also `Lib.Cohomology.ProjectiveLine.ConstantLineFormula`.
-/

/-! ## Leray–Hirsch bases over the special fibre and at points of tests -/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.IsLocalRing _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.ObjectProperty _root_.Finsupp _root_.CommAlgCat _root_.GRHReadable.Ideal _root_.Ideal _root_.CategoryTheory.NatIso
open _root_.Function hiding comp
open _root_.GRHReadable.Function

variable {D : Type 1} [Category D] {ℓ : ℕ} {A : Type} [CommRing A] {g : D ⥤ TestOver A}

/-- For a coefficient `F` that satisfies `New.Variety.IsDetectedAtPoints`, the set of primes `P` of
a test `c` at whose residue field a class `x` vanishes is open. -/
lemma IsDetectedAtPoints.isOpen_setOf_map_eq_zero {F : AbFunctor D}
    (h_detect : IsDetectedAtPoints g F) (c : TestOver A) (n : ℕ)
    (x : H (freeAb.obj (g ⋙ reprFunctor.obj (Opposite.op c))) F n) :
    IsOpen {P : PrimeSpectrum c.obj |
      H.map F (freeAb.map (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0} :=
  (h_detect.1 c n x).1

/-- For a coefficient `F` that satisfies `New.Variety.IsDetectedAtPoints`, a class `x` over a test
`c` that vanishes at the residue field of every prime of `c` is zero. -/
lemma IsDetectedAtPoints.eq_zero_of_setOf_map_eq_zero_eq_univ {F : AbFunctor D}
    (h_detect : IsDetectedAtPoints g F) (c : TestOver A) (n : ℕ)
    (x : H (freeAb.obj (g ⋙ reprFunctor.obj (Opposite.op c))) F n)
    (h_univ : {P : PrimeSpectrum c.obj |
      H.map F (freeAb.map (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0} = Set.univ) :
    x = 0 :=
  (h_detect.1 c n x).2 h_univ

/-- The Yoneda isomorphism `sectionEquiv` is natural: for `φ : e ⟶ e'`, pulling the class of a
section `t ∈ G(e)` back along `ℤ[h_e'] → ℤ[h_e]` gives the class of the image of `t` in `G(e')`. -/
lemma TotalH.comp_homClass_sectionEquiv (G : AbFunctor D) {e e' : D} (φ : e ⟶ e') (t : G e) :
    comp (homClass (freeAb.map (reprMap φ))) (sectionEquiv G e t) =
      sectionEquiv G e' (G.map φ t) := by
  -- Both sides are classes of maps out of `ℤ[h_e']`, which send the identity of `e'` to `φ t`.
  have h_hom : freeAb.map (reprMap φ) ≫ (homReprEquiv e G).symm t =
      (homReprEquiv e' G).symm (G.map φ t) :=
    (homReprEquiv e' G).eq_symm_apply.2
      ((add_zero _).trans (congrArg (fun ψ : e ⟶ e' ↦ G.map ψ t) (Category.comp_id φ)))
  exact (homClass_comp _).symm.trans (congrArg homClass h_hom)

/-- Bijectivity of the Leray–Hirsch map passes from the fields under a test to the test. Here `g` is
a functor from `D` to tests over `A` (`InvertsPrime A ℓ`: `A` is local and absolutely integrally
closed, with `ℓ` invertible in it), and `F`, a functor from `D` to abelian groups, satisfies
`New.Variety.IsDetectedAtPoints`: at the primes of a test, the zero set of a class is open, and a
class that vanishes at every prime is zero. With `L` the functor of locally constant `ℤ/ℓ`-valued
functions on the spectrum, `θ i ∈ Ext^{d i}(L ∘ g, F)` for `i : I`, and `ℤ[h_k]` the free abelian
functor on `h_k = Hom(k, −)` (`reprBy k`) on tests over `A`: if the Leray–Hirsch map
`New.Variety.lerayHirsch` of the family `θ` is bijective at `ℤ[h_k]` for every test `k` that is a
field and receives a map from `c`, then it is bijective at `ℤ[h_c]`. -/
lemma isLerayHirschBasis_of_forall_isField [InvertsPrime A ℓ] {F : AbFunctor D} {I : Type*}
    {d : I → ℕ} (h_detect : IsDetectedAtPoints g F)
    {θ : (i : I) → H ((restrictAlong g).obj (locConstAlong (𝟭 (TestOver A)))) F (d i)}
    {c : TestOver A}
    (h_field : ∀ k : TestOver A, (c ⟶ k) → IsField k.obj →
      IsLerayHirschBasis θ (freeAb (reprBy k))) :
    IsLerayHirschBasis θ (freeAb (reprBy c)) := by
  classical
  -- At each prime `P` of `c` a class `y` has unique coefficients `coef P` in `ZMod ℓ`. By
  -- `IsDetectedAtPoints` they are locally constant in `P`, so they form a preimage of `y`, the only
  -- one. `s e` reads families of locally constant functions as classes (Yoneda), and `E P` is the
  -- Leray–Hirsch bijection at the residue field, where these functions are constants.
  let L (e : TestOver A) : Type 1 := ULift.{1} (LocallyConstant (PrimeSpectrum e.obj) (ZMod ℓ))
  let s (e : TestOver A) :
      (I →₀ L e) ≃+ (I →₀ TotalH (freeAb (reprBy e)) (locConstAlong (𝟭 (TestOver A)))) :=
    mapRange.addEquiv (sectionEquiv (locConstAlong (𝟭 (TestOver A))) e)
  let const (P : PrimeSpectrum c.obj) : (I →₀ ZMod ℓ) → (I →₀ L (residueTest c P).right) :=
    mapRange (fun a : ZMod ℓ ↦ ⟨.const _ a⟩) rfl
  have h_const (P : PrimeSpectrum c.obj) : Bijective (const P) :=
    mapRange_bijective _ rfl (bijective_const_of_isDomain (B := .of P.asIdeal.ResidueField))
  have h_residue (P : PrimeSpectrum c.obj) :
      Bijective (lerayHirsch θ (freeAb (reprBy (residueTest c P).right))) :=
    h_field _ (residueTest c P).hom (Field.toIsField P.asIdeal.ResidueField)
  let E (P : PrimeSpectrum c.obj) :
      (I →₀ ZMod ℓ) ≃ TotalH (restrictAlong g (freeAb (reprBy (residueTest c P).right))) F :=
    .ofBijective (lerayHirsch θ _ ∘ s (residueTest c P).right ∘ const P)
      ((h_residue P).comp ((s _).bijective.comp (h_const P)))
  let r (P : PrimeSpectrum c.obj) : freeAb (reprBy (residueTest c P).right) ⟶ freeAb (reprBy c) :=
    freeAb.map (reprMap (residueTest c P).hom)
  let ev (P : PrimeSpectrum c.obj) (m : I →₀ L c) : I →₀ ZMod ℓ :=
    mapRange (fun t : L c ↦ t.down P) rfl m
  -- Restriction `r P` to the residue field at `P` evaluates the coefficients at `P`.
  have restrict_lh (m : I →₀ L c) (P : PrimeSpectrum c.obj) :
      pullbackAlong ((restrictAlong g).map (r P)) (lerayHirsch θ _ (s c m)) = E P (ev P m) := by
    -- `m i` restricted to the residue field at `P` is the constant function `m i P`.
    have h_value (i : I) : (locConstAlong (𝟭 (TestOver A))).map (residueTest c P).hom (m i) =
        const P (ev P m) i :=
      congrArg ULift.up (LocallyConstant.ext fun Q ↦
        congrArg (m i).down (P.residueField_comap.le ⟨Q, rfl⟩))
    have h_family : (s c m).mapRange (comp (homClass (r P))) (map_zero _) =
        s (residueTest c P).right (const P (ev P m)) := by
      refine ext fun i ↦ ?_
      change comp (homClass (r P)) (sectionEquiv (locConstAlong (𝟭 (TestOver A))) c (m i)) =
        sectionEquiv (locConstAlong (𝟭 (TestOver A))) (residueTest c P).right (const P (ev P m) i)
      rw [← h_value i]
      exact comp_homClass_sectionEquiv (locConstAlong (𝟭 (TestOver A))) (residueTest c P).hom (m i)
    rw [← lerayHirsch_mapRange_comp θ (map_homClass (f := r P)) (s c m), h_family]
    rfl
  refine ((s c).bijective_comp _).mp ((bijective_iff_existsUnique _).mpr fun y ↦ ?_)
  let coef (P : PrimeSpectrum c.obj) : I →₀ ZMod ℓ :=
    (E P).symm (pullbackAlong ((restrictAlong g).map (r P)) y)
  -- `m` has the coefficients of `y` at `P` iff the difference vanishes at `P` in every degree.
  have coef_iff (m : I →₀ L c) (P : PrimeSpectrum c.obj) : coef P = ev P m ↔
      ∀ n : ℕ, H.map F ((restrictAlong g).map (r P)) n ((y - lerayHirsch θ _ (s c m)) n) = 0 := by
    rw [Equiv.symm_apply_eq, ← restrict_lh, ← sub_eq_zero, ← map_sub, pullbackAlong_eq_map]
    exact DFinsupp.ext_iff
  -- Near `P`, compare with the constant functions `coef P`: finitely many degrees matter, and
  -- the zero set of each is open.
  have hloc : IsLocallyConstant coef := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun P ↦ ?_
    let m : I →₀ L c := mapRange (fun a ↦ ⟨.const _ a⟩) rfl (coef P)
    have ev_m (Q : PrimeSpectrum c.obj) : ev Q m = coef P := ext fun _ ↦ rfl
    -- the difference `z` has finitely many non-zero degrees, and each vanishes near `P`
    let z : TotalH (restrictAlong g (freeAb (reprBy c))) F := y - lerayHirsch θ _ (s c m)
    have h_near (n : ℕ) :
        ∀ᶠ Q in nhds P, H.map F ((restrictAlong g).map (r Q)) n (z n) = 0 :=
      (h_detect.isOpen_setOf_map_eq_zero c n (z n)).mem_nhds ((coef_iff m P).mp (ev_m P).symm n)
    filter_upwards [(DFinsupp.finite_support z).eventually_all.mpr fun n _ ↦ h_near n] with Q hQ
    refine ((coef_iff m Q).mpr fun n ↦ ?_).trans (ev_m Q)
    by_cases h_zero : z n = 0
    · rw [h_zero, map_zero]
    · exact hQ n h_zero
  -- The spectrum is compact, so `coef` takes finitely many values and has finite total support.
  let t : Finset I := hloc.range_finite.toFinset.sup support
  have h_coef_zero (i : I) (hi : i ∉ t) (P : PrimeSpectrum c.obj) : coef P i = 0 := by
    by_contra h_ne
    exact hi (Finset.mem_sup.mpr
      ⟨coef P, hloc.range_finite.mem_toFinset.mpr ⟨P, rfl⟩, Finsupp.mem_support_iff.mpr h_ne⟩)
  let m : I →₀ L c := .onFinset t (fun i ↦ ⟨⟨fun P ↦ coef P i, hloc.comp fun w ↦ w i⟩⟩) fun i ↦
    not_imp_comm.mp fun hi ↦ congrArg ULift.up (LocallyConstant.ext (h_coef_zero i hi))
  refine ⟨m, (sub_eq_zero.mp (DFinsupp.ext fun n ↦ ?_)).symm, fun m' hm' ↦ ?_⟩
  · -- `y - lerayHirsch θ _ (s c m)` vanishes at every prime, hence is zero
    exact h_detect.eq_zero_of_setOf_map_eq_zero_eq_univ c n _
      (top_unique fun P _ ↦ (coef_iff m P).mp (ext fun _ ↦ rfl) n)
  · ext i P
    have h_coef : coef P = ev P m' := (coef_iff m' P).mpr fun n ↦ by simp [← hm']
    exact (DFunLike.congr_fun h_coef i).symm

/-! ## Tests over A: covering points and the projective line -/

/-- A power ℙ¹^J of the projective line, as a functor on A-algebras, is affinely covered along the
inclusion `ι` of tests over A (`New.Variety.IsAffinelyCovered`): it is separated, and the affine
space with coordinates u_i, v_i (i ∈ J) carries a point whose images cover the points over every
test. -/
lemma isAffinelyCovered_projLinePow {J : Type} :
    IsAffinelyCovered (ι _ : TestOver A ⥤ CommAlg A)
      (forget₂ (CommAlg A) CommRingCat ⋙ projLinePow J) := by
  -- The product of lines is separated by `isProperOver_projLinePow`, and it is covered by the
  -- affine space of all families of pairs `(u, v)`, each giving the point `(1 + uv : v)`.
  refine ⟨⟨fun R x y ↦ ?_⟩, of A (MvPolynomial (J ⊕ J) A),
    fun i ↦ ⟨⟦(.X (.inl i), .X (.inr i))⟧⟩, fun c x ↦ ?_⟩
  · exact ((isProperOver_projLinePow J).diagonal_closed _ x y).imp fun I hI R' φ ↦ hI _ _
  · -- send the variables to the entries of pairs `(u, v)` chosen to represent the points `x i`
    let ψ : MvPolynomial (J ⊕ J) A →ₐ[A] c.obj :=
      MvPolynomial.aeval (Sum.elim (fun i ↦ (x i).down.out.1) fun i ↦ (x i).down.out.2)
    have hψ (i : J) : ⟦(ψ (.X (.inl i)), ψ (.X (.inr i)))⟧ = (x i).down := by simp [ψ]
    exact ⟨⟨ofHom ψ⟩, funext fun i ↦ ULift.down_injective (hψ i)⟩

end New.Variety

/-!
## Squares, a criterion for the line formula, and the tilted theory

`New.Variety.TotalH` is total Ext with Yoneda product `New.Variety.TotalH.comp` in diagrammatic
order; `New.Variety.TorsionCoeff.mulClass` is the product with a class valued in the Tate module,
and `New.Variety.sliceEquiv` passes from S ⊗ ℤ[X] to S over the category of points of X.
-/

section TiltedLineFormula

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.PerfectLine _root_.GRHReadable.New.Variety.projLine _root_.Finsupp
open _root_.CategoryTheory.ShortComplex (exact_cokernel ShortExact)
open _root_.Function hiding comp comp_id comp_assoc
open _root_.GRHReadable.Function

variable {C : Type 1} [Category.{0} C] {W' W Z₀ : AbFunctor C} {S T : ShortComplex (AbFunctor C)}

/-- Let `B → W → I → B` (maps `a`, `b`, `c`) and `I → P → K → I` (maps `d`, `e`, `f`) be two
triangles of additive groups that meet at `I`. The hypothesis `h_first` says that the first is exact
at `W`, `I` and `B`, and `h_second` that the second is exact at `P`, `K` and `I`. If the path
`d ∘ b` from `W` to `P` is bijective, then so is the path `c ∘ f` from `K` to `B`. -/
lemma TotalH.bijective_of_two_triangles {K P I W B : Type*} [AddGroup K] [AddGroup P]
    [AddGroup I] [AddGroup W] [AddGroup B] {a : B → W} {b : W →+ I} {c : I →+ B} {d : I →+ P}
    {e : P → K} {f : K →+ I} (h_first : Exact a b ∧ Exact b c ∧ Exact c a)
    (h_second : Exact d e ∧ Exact e f ∧ Exact f d) (h_bij : Bijective (d.comp b)) :
    Bijective (c.comp f) := by
  obtain ⟨hab, hbc, hca⟩ := h_first
  obtain ⟨hde, hef, hfd⟩ := h_second
  obtain ⟨h_inj, h_surj⟩ := h_bij
  -- As `d ∘ b` is onto, `d` is onto, so `e = 0` and `f` is injective; as `d ∘ b` is injective,
  -- `a = 0` and `c` is onto.
  have h_e_zero (p : P) : e p = 0 := by
    obtain ⟨w, rfl⟩ := h_surj p
    exact (hde (d (b w))).2 ⟨b w, rfl⟩
  have h_zero_of_db (w : W) (hw : d (b w) = 0) : w = 0 := (injective_iff_map_eq_zero _).1 h_inj w hw
  constructor
  · -- If `c (f x) = 0` then `f x = b w` with `d (b w) = d (f x) = 0`; so `w = 0` and `f x = 0`.
    refine (injective_iff_map_eq_zero (c.comp f)).2 fun x hx ↦ ?_
    obtain ⟨w, hw⟩ : ∃ w : W, b w = f x := (hbc (f x)).1 hx
    obtain rfl : w = 0 := h_zero_of_db w (by rw [hw, hfd.apply_apply_eq_zero x])
    obtain ⟨p, rfl⟩ := (hef x).1 (by rw [← hw, map_zero])
    exact h_e_zero p
  · -- Write `y = c r` and correct `r` by some `b w` so that it lies in the kernel of `d`.
    intro y
    obtain ⟨r, rfl⟩ : ∃ r : I, c r = y :=
      (hca y).1 (h_zero_of_db (a y) (by rw [hab.apply_apply_eq_zero y, map_zero]))
    obtain ⟨w, hw⟩ : ∃ w : W, d (b w) = d r := h_surj (d r)
    obtain ⟨x, hx⟩ : ∃ x : K, f x = r - b w := (hfd (r - b w)).1 (by simp [hw])
    exact ⟨x, by simp [hx, hbc.apply_apply_eq_zero]⟩

/-- Fix `i : W' ⟶ W`, `δ : W ⟶ W`, `q : W ⟶ X`, a class `η ∈ Ext²(X, Y)` and `ε : Z₀ ⟶ Y`.
The maps `j : B ⟶ X`, `y : Z₀ ⟶ K` and the class `ω ∈ Ext(B, K)` cancel `η` if `j` has a lifting
property and, after any exact functor `Φ` that makes the cokernel of `i` acyclic for a
coefficient `F`, the product with `ω` is onto and `j^* (η m)` determines `ε^* m`. -/
structure IsTodaCancellation {X Y B K : AbFunctor C} (i : W' ⟶ W) (δ : W ⟶ W) (q : W ⟶ X)
    (η : H X Y 2) (ε : Z₀ ⟶ Y) (j : B ⟶ X) (y : Z₀ ⟶ K) (ω : TotalH B K) : Prop where
  /-- If `g` kills `i` and `δ` and `g ≫ r = q ≫ s`, then `j ≫ s` lifts along `r`. -/
  exists_lift {Q R : AbFunctor C} (g : W ⟶ Q) (r : Q ⟶ R) (s : X ⟶ R) (hi : i ≫ g = 0)
    (hδ : δ ≫ g = 0) (hr : g ≫ r = q ≫ s) : ∃ t : B ⟶ Q, t ≫ r = j ≫ s
  /-- After `Φ`, if `j^* (η m) = ω s`, then `ε^* m = y^* s`. -/
  pullback_eq {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ]
    {F : AbFunctor E} (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n))
    (m : TotalH (Φ Y) F) (s : TotalH (Φ K) F)
    (h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ η.toTotalH) m) = comp (TotalH.map Φ ω) s) :
    pullbackAlong (Φ.map ε) m = pullbackAlong (Φ.map y) s
  /-- After `Φ`, the product `s ↦ ω s` is onto. -/
  surjective {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ]
    {F : AbFunctor E} (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) :
    Surjective (comp (F := F) (TotalH.map Φ ω))

/-- After `Φ`, if `j^* (η m) = ω s`, then `ε^* m` and `y^* s` have the same pull-back along
every `τ`. -/
lemma IsTodaCancellation.pullbackAlong_comp_map_eq {X Y B K : AbFunctor C} {i : W' ⟶ W} {δ : W ⟶ W}
    {q : W ⟶ X} {η : H X Y 2} {ε : Z₀ ⟶ Y} {j : B ⟶ X} {y : Z₀ ⟶ K} {ω : TotalH B K}
    (h_toda : IsTodaCancellation i δ q η ε j y ω) {E : Type 1} [Category.{0} E]
    (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ] {F N : AbFunctor E}
    (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) (τ : N ⟶ Φ Z₀)
    (m : TotalH (Φ Y) F) (s : TotalH (Φ K) F)
    (h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ η.toTotalH) m) = comp (TotalH.map Φ ω) s) :
    pullbackAlong (τ ≫ Φ.map ε) m = pullbackAlong (τ ≫ Φ.map y) s := by
  rw [← pullbackAlong_pullbackAlong, ← pullbackAlong_pullbackAlong,
    h_toda.pullback_eq Φ h_acyclic m s h_eq]

/-- Let `δ' ≫ i = i ≫ δ` with `i` a monomorphism, and let `Φ` be an exact functor after which the
cokernel of `i` has no Ext into `F` in any degree. Then `Φ` of the map `(i, δ)` out of the
pushout of `δ'` and `i` is an equivalence for `F`: it induces bijections on `Ext(–, F)`. -/
lemma isCohomEquiv_pushout_desc {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'} {δ : W ⟶ W}
    (h_comm : δ' ≫ i = i ≫ δ) {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E)
    [IsExactFunctor Φ] {F : AbFunctor E}
    (h_acyclic : ∀ n : ℕ, Subsingleton (H (Φ (cokernel i)) F n)) :
    IsCohomEquiv F (Φ.map (pushout.desc i δ h_comm)) := by
  -- `i` and `pushout.inl` have the same acyclic cokernel, so both are equivalences, and
  -- `pushout.inl` followed by `(i, δ)` is `i`.
  have h_eqv {M N : AbFunctor C} (g : M ⟶ N) [Mono g]
      (hg : ∀ k : ℕ, Subsingleton (H (Φ (cokernel g)) F k)) : IsCohomEquiv F (Φ.map g) :=
    (isCohomEquiv_iff_subsingleton (.map ⟨exact_cokernel g⟩ Φ)).2 hg
  have h_sq : IsPushout i δ' (pushout.inr δ' i) (pushout.inl δ' i) :=
    (IsPushout.of_hasPushout δ' i).flip
  let e := cokernel.map i (pushout.inl δ' i) δ' (pushout.inr δ' i) h_sq.w
  have h_iso : IsIso e := isIso_cokernel_map_of_isPushout h_sq
  have h_inl : IsCohomEquiv F (Φ.map (pushout.inl δ' i)) :=
    h_eqv (pushout.inl δ' i) fun k ↦
      (IsCohomEquiv.of_isIso (Φ.map (inv e)) k).surjective.subsingleton
  refine h_inl.comp_iff.1 ?_
  rw [← Φ.map_comp, pushout.inl_desc]
  exact h_eqv i h_acyclic


-- Keeps definitional checks from unfolding the group structure of the Ext groups.
seal addCommGroupH in
/-- Lemma on squares, for short exact `S`, `T`: let `i` be mono with `δ' ≫ i = i ≫ δ`, `z ≫ δ = 0`,
`f : W ⟶ S.X₂` with `δ ≫ f = 0` and `i ≫ f = α₁ ≫ S.f`, and `α` with `α ≫ T.g = α₁ ≫ n` and
`δ' ≫ α = i ≫ κ ≫ T.f`. Let `η` be the extension class of `S` times that of `T` pulled back along
`n`, and set `q = f ≫ S.g` and `ε = z ≫ κ`. Then there are `j : B ⟶ S.X₃`, `y : Z₀ ⟶ K` and
`ω ∈ Ext(B, K)` that cancel `η` (`New.Variety.IsTodaCancellation`): `j` has the lifting property,
and after any exact functor that makes `coker i` acyclic for a coefficient F, the product with `ω`
is onto and `j^*(η m)` determines `ε^* m`. -/
lemma exists_isTodaCancellation {i : W' ⟶ W} [Mono i] {δ' : W' ⟶ W'} {δ : W ⟶ W}
    (h_comm : δ' ≫ i = i ≫ δ) (z : Z₀ ⟶ W) (hz : z ≫ δ = 0) (hS : S.ShortExact) (hT : T.ShortExact)
    (f : W ⟶ S.X₂) (α : W' ⟶ T.X₂) (κ : W ⟶ T.X₁) (n : S.X₁ ⟶ T.X₃) (α₁ : W' ⟶ S.X₁)
    (hα₁ : α₁ ≫ S.f = i ≫ f) (hδf : δ ≫ f = 0) (hα : δ' ≫ α = i ≫ κ ≫ T.f) (hn : α₁ ≫ n = α ≫ T.g) :
    ∃ (B K : AbFunctor C) (j : B ⟶ S.X₃) (y : Z₀ ⟶ K) (ω : TotalH B K),
      IsTodaCancellation i δ (f ≫ S.g) (hS.extClass.comp (H.map T.X₁ n 1 hT.extClass) rfl)
        (z ≫ κ) j y ω := by
  -- Let `σ` be the map `(i, δ)` out of the pushout `P` of `δ'` and `i`. Then `ω` is the class
  -- of `0 → ker σ → P → W → coker → 0`, the product of the classes of its halves `c₁`, `c₂`.
  let σ : pushout δ' i ⟶ W := pushout.desc i δ h_comm
  let ι : Abelian.coimage σ ⟶ W := Abelian.factorThruCoimage σ
  have c₁ : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
    ShortExact.mk (exact_cokernel ι)
  have c₂ : (ShortComplex.mk (kernel.ι σ) (cokernel.π (kernel.ι σ))
      (cokernel.condition (kernel.ι σ))).ShortExact :=
    ShortExact.mk (exact_cokernel (kernel.ι σ))
  let ω : TotalH (cokernel ι) (kernel σ) := comp c₁.extClass.toTotalH c₂.extClass.toTotalH
  have := hS.mono_f
  have := hT.mono_f
  -- `f` maps `c₁` to `S`: it restricts to `β` on the coimage of `σ` and induces `j` on the
  -- cokernel.
  have hδα₁ : δ' ≫ α₁ = i ≫ 0 := by simp [← cancel_mono S.f, reassoc_of% h_comm, hα₁, hδf]
  have h_square :
      CommSq (pushout.desc α₁ 0 hδα₁) (cokernel.π (kernel.ι σ)) S.f (ι ≫ f) :=
    ⟨by ext1 <;> simp [ι, σ, hα₁, hδf]⟩
  let β : Abelian.coimage σ ⟶ S.X₁ := h_square.lift
  have hβ : cokernel.π (kernel.ι σ) ≫ β = pushout.desc α₁ 0 hδα₁ := h_square.fac_left
  have hβf : β ≫ S.f = ι ≫ f := h_square.fac_right
  let j : cokernel ι ⟶ S.X₃ := cokernel.desc ι (f ≫ S.g) (by simp [← reassoc_of% hβf])
  -- `τ = (α, κ ≫ T.f)` maps `c₂` to `T`: it lies over `β ≫ n` and restricts to `u` on the kernel.
  let τ : pushout δ' i ⟶ T.X₂ := pushout.desc α (κ ≫ T.f) hα
  have hτ : τ ≫ T.g = cokernel.π (kernel.ι σ) ≫ β ≫ n := by
    ext1 <;> simp [τ, hn, reassoc_of% hβ]
  obtain ⟨u, hu⟩ : ∃ u : kernel σ ⟶ T.X₁, u ≫ T.f = kernel.ι σ ≫ τ :=
    hT.exact.lift' (kernel.ι σ ≫ τ) (by simp [hτ])
  let y : Z₀ ⟶ kernel σ := kernel.lift σ (z ≫ pushout.inr δ' i) (by simp [σ, hz])
  have hyu : y ≫ u = z ≫ κ := by simp [← cancel_mono T.f, y, τ, hu]
  -- Naturality of the classes of `c₁` and `c₂` gives `j^* η = ω u`.
  have h_nat₁ : c₁.extClass.comp (Ext.mk₀ β) (add_zero 1) =
      (Ext.mk₀ j).comp hS.extClass (zero_add 1) :=
    c₁.extClass_naturality hS ⟨β, f, j, hβf, (cokernel.π_desc ..).symm⟩
  have h_nat₂ : c₂.extClass.comp (Ext.mk₀ u) (add_zero 1) =
      (Ext.mk₀ (β ≫ n)).comp hT.extClass (zero_add 1) :=
    c₂.extClass_naturality hT ⟨u, τ, β ≫ n, hu, hτ⟩
  -- The product with `ω` is bijective because `σ` is an equivalence for `F`.
  have h_bij {E : Type 1} [Category.{0} E] (Φ : AbFunctor C ⥤ AbFunctor E) [IsExactFunctor Φ]
      {F : AbFunctor E} (h_acyclic : ∀ k : ℕ, Subsingleton (H (Φ (cokernel i)) F k)) :
      Bijective (comp (F := F) (TotalH.map Φ ω)) := by
    have hσ : Bijective (pullbackAlong (G := F) (Φ.map (cokernel.π (kernel.ι σ)) ≫ Φ.map ι)) := by
      rw [← Φ.map_comp, Abelian.coimage.fac]
      exact (isCohomEquiv_pushout_desc h_comm Φ h_acyclic).bijective_pullbackAlong
    have hσ_comp : Bijective ((pullbackAlong (G := F) (Φ.map (cokernel.π (kernel.ι σ)))).comp
        (pullbackAlong (Φ.map ι))) := by
      simpa only [AddMonoidHom.coe_comp, Function.comp_def, pullbackAlong_pullbackAlong] using hσ
    -- The connecting maps of the two image sequences compose to a bijection.
    have h_tri := bijective_of_two_triangles (exact_triangle (c₁.map_of_exact Φ) F)
      (exact_triangle (c₂.map_of_exact Φ) F) hσ_comp
    -- `using!`: the image of an extension class under `Φ` is the class of the image sequence only
    -- up to unfolding `ShortComplex.map` (`Ext.mapExactFunctor_extClass`).
    simpa [ω, funext (map_comp_assoc _), Ext.mapExactFunctor_extClass] using! h_tri
  have h_class : comp ω (homClass u) =
      comp (homClass j) (hS.extClass.comp (H.map T.X₁ n 1 hT.extClass) rfl).toTotalH := by
    simp [ω, j, H.map, h_nat₂, ← Ext.comp_assoc (h₁₂ := zero_add 1), comp_of, ← h_nat₁]
  refine ⟨_, _, j, y, ω, ⟨?_, ?_, ?_⟩⟩
  · -- `e` kills the image of `σ`, so it factors through the cokernel.
    intro Q R e r s hi hδ hr
    have h_ι_e : ι ≫ e = 0 := by
      refine coequalizer.hom_ext ?_
      ext1 <;> simp [ι, σ, hi, hδ]
    exact ⟨cokernel.desc ι e h_ι_e, coequalizer.hom_ext (by simp [j, hr])⟩
  · -- Cancel `ω` in `j^* (η m) = ω s` to get `s = u^* m`, then `ε = y ≫ u`.
    intro E _ Φ _ F h_acyclic m s hs
    have h_nat : comp (TotalH.map Φ ω) (homClass (Φ.map u)) = pullbackAlong (Φ.map j)
        (TotalH.map Φ (hS.extClass.comp (H.map T.X₁ n 1 hT.extClass) rfl).toTotalH) := by
      simpa only [TotalH.map_comp, map_homClass] using congr(TotalH.map Φ $h_class)
    have hs_eq : pullbackAlong (Φ.map u) m = s :=
      (h_bij Φ h_acyclic).1 ((comp_assoc_of_sq h_nat m).trans hs)
    rw [← hs_eq, pullbackAlong_pullbackAlong, ← Φ.map_comp, hyu]
  · exact fun Φ _ _ h_acyclic ↦ (h_bij Φ h_acyclic).2

variable {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} (M : TorsionCoeff g) (Θ : Theory g)
  {S : AbFunctor C} [HasFlatValues S]

/-- Let `Θ` be a theory along `g` with coefficient `F` (an `ℓ`-torsion coefficient with Zariski
descent that behaves well on closed loci), `S` a functor with flat ℤ-module values, and `x` a class
in total `Ext(S ⊗ ℤ[ℙ¹], F)` whose pull-back along `s ↦ s ⊗ [(1 : 1)]` is zero. Then
`x(q) η(r) = x(r) η(q)` (Yoneda composites) for all sections `q`, `r` of the line. Here `x(q)` is
the pull-back of `x` along `s ↦ s ⊗ [q]`, and `η(r) = Θ.etaAt r ∈ Ext²(F, F)` is the composite
`F → F ⊗ ℤ[ℙ¹] → (F ⊗ T)[2] → F[2]` of `y ↦ y ⊗ [r]`, of `F ⊗ η` and of the action of the Tate
module `T`. -/
lemma etaAt_swap (x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor)
    (h_inf : pullbackAlong (tensorPoint (freeAbSectionMap (basePt g)) S) x = 0)
    (q r : (projLineAlong g).sections) :
    comp (pullbackAlong (tensorPoint (freeAbSectionMap q) S) x)
        (Θ.etaAt (freeAbSectionMap r)).toTotalH =
      comp (pullbackAlong (tensorPoint (freeAbSectionMap r) S) x)
        (Θ.etaAt (freeAbSectionMap q)).toTotalH := by
  -- `t q` is evaluation at `q`, and `o q r` is the product `x(q) η(r)`.
  let t (q : (projLineAlong g).sections) : S ⟶ abTensor S (freeAb (projLineAlong g)) :=
    tensorPoint (freeAbSectionMap q) S
  let o (q r : (projLineAlong g).sections) : TotalH S Θ.functor :=
    comp (pullbackAlong (t q) x) (Θ.etaAt (freeAbSectionMap r)).toTotalH
  -- `η_q + η_r` comes from a class `ξ` relative to the locus where `J` is the unit ideal, and
  -- `q = r` where `J = 0`: the product with it does not see the difference of `t q` and `t r`.
  have h_sum (q r : (projLineAlong g).sections) : o q q + o q r = o r q + o r r := by
    obtain ⟨J, hJ, ξ, hξ⟩ := exists_etaClass_supported_diagonal q r
    have h_cut (a : (projLineAlong g).sections) (ha : ∀ c : C, J.ideal c = ⊥ → t a c = t r c) :
        o a q + o a r = pullbackAlong (tensorPoint (relFreeAb.π J.topLocus) S)
          (pullbackAlong ((abTensor.map (t r)).app _) (Θ.mulClass (.of _ 2 ξ) x)) := by
      rw [← Θ.mulClass_congr_of_eq_on_zeros J ξ ha x, Θ.mulClass_eq_comp_etaAt _ _ hξ]
      simp [o]
    rw [h_cut r fun _ _ ↦ rfl]
    refine h_cut q fun c hc ↦ ?_
    ext s
    show _ ⊗ₜ FreeAbelianGroup.of (q.val c) = _ ⊗ₜ FreeAbelianGroup.of (r.val c)
    rw [hJ c hc]
  -- Taking `r` to be the base point, where both `x` and `η` vanish, kills the diagonal terms.
  have h_diag (q : (projLineAlong g).sections) : o q q = 0 := by
    have h_eta_base : o q (basePt g) = 0 := Θ.comp_etaAt_basePt _
    have h_x_base (r : (projLineAlong g).sections) : o (basePt g) r = 0 := by
      simp [o, show pullbackAlong (t (basePt g)) x = 0 from h_inf]
    simpa [h_eta_base, h_x_base] using h_sum q (basePt g)
  simpa [h_diag] using h_sum q r

open _root_.GRHReadable.New.Period in
/-- The roots of unity `compatibleRootsOfUnity` of `A`, mapped to `ℂ_ℓ`, lift to a character `χ` of
`ℚ` with values in `O^♭`: the untilt of `χ s` is the image of the root of unity at `s`. -/
lemma exists_tilt_lift_compatibleRootsOfUnity [Algebra A ℂ_[ℓ]] :
    ∃ χ : Multiplicative ℚ →* OFlat, ∀ s : Multiplicative ℚ,
      ((χ s).untilt : ℂ_[ℓ]) = algebraMap A ℂ_[ℓ]
        ((compatibleRootsOfUnity (A := A)).val s : A) := by
  have h_root : (compatibleRootsOfUnity (A := A)).val (.ofAdd 1) = 1 :=
    (compatibleRootsOfUnity (A := A)).property.left
  let a : Multiplicative ℚ →* ℂ_[ℓ] :=
    (algebraMap A ℂ_[ℓ]).toMonoidHom.comp ((Units.coeHom A).comp compatibleRootsOfUnity.val)
  exact exists_tilt_lift_of_character a (by simp [a, h_root])

open _root_.AddMonoidAlgebra _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.freeAb in
/-- On the cover of the perfect projective line by two discs glued along the torus, let `χ` be a
character of `ℚ` with values in `O^♭`, whose operators `1 - Δ` (`oneSub`, with Δ the twist
`charTwist χ`: `discTwist χ` on the discs, `pointOrTorusTwist χ` on the source of the gluing)
commute with the gluing map (`oneSub_comp_gluing`). Let `f`, `α`, `κ` satisfy the three conditions
of `exists_isTodaCancellation` for this square (`h_torus`, `h_disc`, `h_kummer`), with `κ` at the
origin equal to `tateGen`. Then the class `η` is cancelled, with `ε` the generator `tateGen`. -/
lemma exists_isTodaCancellation_etaClass_of_squares [Algebra A ℂ_[ℓ]]
    (χ : Multiplicative ℚ →* OFlat)
    (f : freeAb twoDiscs ⟶ (cocycle (genericTestOver A)).extension.X₂)
    (α : freeAb (tiltPointsSum pointOrTorus) ⟶ (kummerSeq (genericTestOver A)).X₂)
    (κ : freeAb twoDiscs ⟶ (kummerSeq (genericTestOver A)).X₁)
    (h_torus : (α ≫ (kummerSeq (genericTestOver A)).g) ≫
      (cocycle (genericTestOver A)).extension.f = gluing ≫ f)
    (h_disc : oneSub (discTwist χ) ≫ f = 0)
    (h_kummer : oneSub (pointOrTorusTwist χ) ≫ α = gluing ≫ κ ≫ (kummerSeq (genericTestOver A)).f)
    (h_gen : origin ⟨true⟩ ≫ κ = tateGen (genericTestOver A)) :
    ∃ (δ : freeAb twoDiscs ⟶ freeAb twoDiscs)
      (q : freeAb twoDiscs ⟶ freeAb (projLineAlong (genericTestOver A)))
      (B K : AbFunctor PadicTest) (j : B ⟶ freeAb (projLineAlong (genericTestOver A)))
      (y : freeAb (onePointFunctor PadicTest) ⟶ K) (ω : TotalH B K),
      IsTodaCancellation gluing δ q (etaClass (genericTestOver A)) (tateGen (genericTestOver A))
        j y ω := by
  -- The twist of either disc fixes the origin.
  have h_origin : origin ⟨true⟩ ≫ oneSub (discTwist χ) = 0 :=
    hom_ext (by simp -dsimp [discTwist_comp_evalZero])
  obtain ⟨B, K, j, y, ω, h_toda⟩ := exists_isTodaCancellation (oneSub_comp_gluing χ) (origin ⟨true⟩)
    h_origin
    (cocycle _).shortExact_extension (shortExact_kummerSeq (genericTestOver A)) f α κ (𝟙 _) _
    h_torus h_disc h_kummer (Category.comp_id _)
  -- The 2-extension along the identity is `η`.
  have h_eta : (cocycle (genericTestOver A)).shortExact_extension.extClass.comp
      (H.map _ (𝟙 _) 1 (shortExact_kummerSeq (genericTestOver A)).extClass) rfl =
      etaClass (genericTestOver A) := by
    rw [H.map_id, etaClass]
  refine ⟨oneSub (discTwist χ), f ≫ (cocycle (genericTestOver A)).extension.g, B, K, j, y, ω, ?_⟩
  rw [← h_eta, ← h_gen]
  exact h_toda

end New.Variety

end TiltedLineFormula
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ConstantLineFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The projective line formula for locally constant ℤ/ℓ coefficients

The projective line formula H(ℙ¹ × S) = H(S) ⊕ η H(S) (`New.Variety.TorsionCoeff.HasLineFormula`) is
proved for the theory `New.Variety.Theory.locallyConstant` of locally constant ℤ/ℓ-valued functions
on tests over an absolutely integrally closed valuation ring A, with ℓ invertible, that embeds into
ℂ_ℓ. Here H is total Ext of functors to abelian groups, η is the degree two class
`New.Variety.TorsionCoeff.cupClass`, and `New.Variety.lerayHirsch θ S` is the Leray–Hirsch map w ↦ Σ
θ_i · w_i of a family θ of classes; θ is a Leray–Hirsch basis at S
(`New.Variety.IsLerayHirschBasis`) when this map is bijective.

* `New.Variety.isLerayHirschBasis_lineBasis_of_basis`: the formula over a flat S follows from any
  family θ that contains η and is a Leray–Hirsch basis over S and over S ⊗ ℤ[ℙ¹].
* `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero`: over a valuation ring A the formula holds as
  soon as η acts non-trivially on the point for one coefficient whose tests lie over the generic
  point of A.
* `New.Variety.hasLineFormula_locallyConstant`: the formula for a valuation ring A with an injective
  ring map to ℂ_ℓ.

The formula is reduced to algebraically closed fields k over A
(`New.Variety.hasUniversalPoints_structurePt`), where a Künneth basis contains η unless η · 1 = 0.
That vanishing would spread to the generic point of A; the tilted theory of
`New.Variety.hasLineFormula_tiltTheory` shows that it does not occur for A in ℂ_ℓ.

Notions from other files:
* `New.Variety.TestOver`: The category of tests over A: the commutative A-algebras that are reduced,
  absolutely integrally closed, and in which any a, b admit an idempotent e with a ∣ eb and
  b ∣ (1 − e)a.
* `New.Variety.TorsionCoeff`: A coefficient along g: a functor to abelian groups, killed by ℓ, with
  Zariski descent; a `New.Variety.Theory` is one that also behaves well on closed loci.
* `New.Variety.projLine`: The projective line as a functor on rings; `New.Variety.onePointFunctor`
  is the constant one-point functor and `New.Variety.reprBy A` the functor Hom(A, −).

## Relation to the literature

Known result: the projective line formula for ℤ/ℓ coefficients, where the degree two class is the
Chern class of O(1) given by the Kummer sequence. Here the formula H(ℙ¹ × S) = H(S) ⊕ η H(S) is
stated in Leray–Hirsch form for locally constant ℤ/ℓ coefficients on test rings; the tilted
coefficients serve only to show that η acts non-trivially. Source: SGA 4½ [Cycle]; SGA 5
(Jouanolou); Milne, Étale Cohomology; Scholze, p-adic Hodge theory for rigid-analytic varieties.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.ObjectProperty _root_.CommAlgCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.Finsupp

set_option backward.isDefEq.respectTransparency false

variable {C : Type _} [Category C] {ℓ : ℕ} {A : Type} [CommRing A] {g : C ⥤ TestOver A}

section

variable [InvertsPrime A ℓ]

/-- For a test c over A, the class η · 1 with locally constant ℤ/ℓ coefficients L: η of
`New.Variety.Theory.locallyConstant` on the points of ℙ¹, pulled back along
`New.Variety.oneLocConst` (ℤ → L, 1 ↦ the constant 1) and then to the functor
(B, x ∈ ℙ¹(B)) ↦ Hom(c, B). It lies in H²(ℤ[Hom(c, −)], L) on the points of ℙ¹ over tests over A. -/
def etaOneClass (c : TestOver A) :=
  H.map _ (freeAb.map (toUnit (testOfPoint A projLine ⋙ reprBy c))) 2
    (H.map _ oneLocConst 2 Theory.locallyConstant.cupClass)

/-- Pull-back along a map of tests c → d over A sends `New.Variety.etaOneClass` c to
`New.Variety.etaOneClass` d. -/
lemma map_etaOneClass {c d : TestOver A} (φ : c ⟶ d) :
    H.map (locConstAlong (testOfPoint A projLine))
        (freeAb.map ((testOfPoint A projLine).whiskerLeft (reprMap φ))) 2 (etaOneClass c) =
      etaOneClass d :=
  H.map_map ..

/-- Pull a class x back along f, restrict it along φ, pull it back along α and compose with T. The
result is the restriction of x composed with T, pulled back along α followed by the restriction
of f. -/
lemma comp_restrict_pull_map {D D' : Type 1} [Category D] [Category D'] (φ : D' ⥤ D)
    {N N₁ F : AbFunctor D} {N' K : AbFunctor D'} (α : N' ⟶ (restrictAlong φ).obj N) (f : N ⟶ N₁)
    {n : ℕ} (x : H N₁ F n) (T : TotalH ((restrictAlong φ).obj F) K) :
    comp ((Comparison.restrict φ F).pull α n (H.map F f n x)).toTotalH T =
      pullbackAlong (α ≫ (restrictAlong φ).map f)
        (mapThenComp (restrictAlong φ) T x.toTotalH) := by
  -- Restriction along `φ` commutes with pull-back, and the coefficient map of the comparison is
  -- the identity.
  have h_map : (H.map F f n x).mapExactFunctor (restrictAlong φ) =
      H.map ((restrictAlong φ).obj F) ((restrictAlong φ).map f) n
        (x.mapExactFunctor (restrictAlong φ)) := by
    simp only [H.map, Abelian.Ext.precomp, Abelian.Ext.bilinearComp_apply_apply,
      Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  have h_pull : (Comparison.restrict φ F).pull α n (H.map F f n x) =
      H.map ((restrictAlong φ).obj F) (α ≫ (restrictAlong φ).map f) n
        (x.mapExactFunctor (restrictAlong φ)) := by
    rw [H.map_comp, ← h_map]
    exact congrArg (H.map ((restrictAlong φ).obj F) α n) (Abelian.Ext.comp_mk₀_id _)
  have h_total :
      (H.map ((restrictAlong φ).obj F) (α ≫ (restrictAlong φ).map f) n
        (x.mapExactFunctor (restrictAlong φ))).toTotalH =
      pullbackAlong (α ≫ (restrictAlong φ).map f) (TotalH.map (restrictAlong φ) x.toTotalH) := by
    rw [map_of, pullbackAlong_of]
  calc comp ((Comparison.restrict φ F).pull α n (H.map F f n x)).toTotalH T
      = comp (pullbackAlong (α ≫ (restrictAlong φ).map f)
          (TotalH.map (restrictAlong φ) x.toTotalH)) T := by
        rw [← h_total]
        exact congrArg (fun y : H N' ((restrictAlong φ).obj F) n ↦ comp y.toTotalH T) h_pull
    _ = pullbackAlong (α ≫ (restrictAlong φ).map f)
          (mapThenComp (restrictAlong φ) T x.toTotalH) := comp_assoc ..

-- Keeps definitional checks from unfolding the Ext groups and their group structure.
seal CategoryTheory.Abelian.Ext addCommGroupH in
/-- Let c be a test over A and u a map from the point to the functor d ↦ Hom(c, g(d)), that is, maps
c → g(d) natural in the object d of C. Let T be a class in total Ext from the locally constant
ℤ/ℓ coefficient to M, both restricted to the points of ℙ¹ over g. Pull `New.Variety.etaOneClass` c
back along u to the points of ℙ¹ over g and compose it with T. The result is T composed with
η = `New.Variety.TorsionCoeff.cupClass` of M, pulled back along `New.Variety.oneLocConst`. -/
lemma comp_pull_etaOneClass_eq_pullbackAlong_oneLocConst {M : TorsionCoeff g}
    {T : TotalH
      (Functor.Elements.precomp g (ringOf (𝟭 (TestOver A)) ⋙ projLine) ⋙
        (Theory.locallyConstant.toTorsionCoeff.onElements
          (X := projLineAlong (𝟭 (TestOver A)))).functor)
      M.onElements.functor}
    {c : TestOver A} (u : onePointFunctor C ⟶ g ⋙ reprBy c) :
    comp
        ((Comparison.restrict (Functor.Elements.precomp g (ringOf (𝟭 (TestOver A)) ⋙ projLine))
            _).pull
          (freeAbMap ((elementsProj (g ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLine)).whiskerLeft u)) 2
          (etaOneClass c)).toTotalH
        T =
      pullbackAlong (oneLocConst (g := elementsProj (g ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLine) ⋙ g))
        (comp T M.cupClass.toTotalH) := by
  -- `etaOneClass c` is η pulled back along a map `f`. By `comp_restrict_pull_map` the left side is
  -- `T` after the restriction of η, pulled back along a map from the point to `ℤ/ℓ`.
  let X : TestOver A ⥤ Type 1 := ringOf (𝟭 (TestOver A)) ⋙ projLine
  let f : freeAb (testOfPoint A projLine ⋙ reprBy c) ⟶ locConstAlong (testOfPoint A projLine) :=
    freeAb.map (toUnit (testOfPoint A projLine ⋙ reprBy c)) ≫ oneLocConst
  have h_eta : etaOneClass c = H.map _ f 2 Theory.locallyConstant.cupClass := (H.map_comp ..).symm
  -- The map from the point sends the generator to the constant 1, so it is `oneLocConst`.
  have h_one :
      freeAbMap ((elementsProj (g ⋙ X)).whiskerLeft u) ≫
          (restrictAlong (Functor.Elements.precomp g X)).map f =
        oneLocConst (g := elementsProj (g ⋙ X) ⋙ g) :=
    freeAb.hom_ext fun _ _ ↦ rfl
  -- `T` commutes with the product with η.
  have h_nat :
      mapThenComp (restrictAlong (Functor.Elements.precomp g X)) T
          (Theory.locallyConstant (A := A)).cupClass.toTotalH =
        comp T M.cupClass.toTotalH :=
    Theory.locallyConstant.onElements.etaAt_naturality (Functor.Elements.precomp g X)
      M.onElements T _
  rw [h_eta]
  refine (comp_restrict_pull_map (Functor.Elements.precomp g X) _ f _ T).trans ?_
  exact (congrArg _ h_nat).trans
    (congrArg (fun f ↦ pullbackAlong f (comp T M.cupClass.toTotalH)) h_one)

/-- Let c be a test over A and u a map from the point to the functor d ↦ Hom(c, g(d)) that has
universal points for the restriction along g of the locally constant ℤ/ℓ coefficient. Suppose that
this restriction is a coefficient along g (`h_torsion`, `h_descent`) and that its class η, pulled
back along `New.Variety.oneLocConst`, is zero. Then `New.Variety.etaOneClass` c is zero. -/
lemma etaOneClass_eq_zero_of_hasUniversalPoints {c : TestOver A}
    {u : onePointFunctor C ⟶ g ⋙ reprBy c}
    (hu : (Comparison.restrict g Theory.locallyConstant.functor).HasUniversalPoints u)
    (h_torsion : ∀ (d : C) (x : (locConstAlong g).obj d), ℓ • x = 0)
    (h_descent : HasZariskiDescent (ringOf g) (locConstAlong g))
    (h_zero :
      pullbackAlong (oneLocConst (g := elementsProj (g ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLine) ⋙ g))
        (TorsionCoeff.mk (locConstAlong g) h_torsion h_descent).cupClass.toTotalH = 0) :
    etaOneClass c = 0 := by
  -- By `comp_pull_etaOneClass_eq_pullbackAlong_oneLocConst` for the identity class, the pull-back
  -- `P` along `u` sends `etaOneClass c` to η · 1, which is zero; and `P` is injective.
  let P := (Comparison.restrict (Functor.Elements.precomp g (ringOf (𝟭 (TestOver A)) ⋙ projLine))
      Theory.locallyConstant.onElements.functor).pull
    (freeAbMap (Y := testOfPoint A projLine ⋙ reprBy c)
      ((elementsProj (g ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLine)).whiskerLeft u)) 2
  let M : TorsionCoeff g := ⟨locConstAlong g, h_torsion, h_descent⟩
  let one : freeAb (onePointFunctor (projLineAlong g).Elements) ⟶
      locConstAlong (elementsProj (projLineAlong g) ⋙ g) := oneLocConst
  have h_pull : (P (etaOneClass c)).toTotalH = 0 :=
    calc (P (etaOneClass c)).toTotalH
        = comp (P (etaOneClass c)).toTotalH (homClass (𝟙 _)) := comp_id.symm
      _ = pullbackAlong one (comp (homClass (𝟙 M.onElements.functor)) M.cupClass.toTotalH) :=
          comp_pull_etaOneClass_eq_pullbackAlong_oneLocConst (M := M) u
      _ = pullbackAlong one M.cupClass.toTotalH := congrArg _ pullbackAlong_id
      _ = 0 := h_zero
  have h_pull_two : P (etaOneClass c) = 0 :=
    DirectSum.of_injective 2 (h_pull.trans (map_zero _).symm)
  have h_injective : Function.Injective P := (hu.on_elements.isBijective 2).injective
  exact (map_eq_zero_iff P h_injective).mp h_pull_two

variable (A) (k : Type _) [Field k] [IsAlgClosed k] [Algebra A k]

/-! ### Tests over an algebraically closed field -/

/-- For an A-algebra k that is a field, the restriction of scalars functor from test k-algebras to
test A-algebras. -/
def TestOver.restrictScalars : TestOver k ⥤ TestOver A := lift _ (ι _ ⋙ restrictAlg ..) (·.property)

/-- On test k-algebras B, the map from the point to the functor B ↦ Hom_A(k, B) that picks the
structure map k → B. -/
def TestOver.structurePt :
    onePointFunctor (TestOver k) ⟶ restrictScalars A k ⋙ reprBy
      ⟨of A k, isTest_of_preValuationRing⟩ :=
  sectionMap
    { val B := ⟨⟨CommAlg.homOfRingHom _ (by tauto)⟩⟩
      property f := congr(⟨⟨$(by ext; apply f.1.hom.2)⟩⟩) }

/-- For an algebraically closed field k over A, restriction of scalars from tests over k to tests
over A compares the point with the functor Hom_A(k, −) in the sense of
`New.Variety.Comparison.HasUniversalPoints`, for locally constant ℤ/ℓ-valued functions: an A-map y :
k → B makes B a test over k, universal for y, and the identity of B is bijective on coefficients. -/
lemma hasUniversalPoints_structurePt :
    (Comparison.restrict (TestOver.restrictScalars A k)
      Theory.locallyConstant.functor).HasUniversalPoints
      (TestOver.structurePt A k) := by
  -- A point `y` over `B` is an `A`-algebra map k → B; it makes `B` itself a `k`-algebra, and this
  -- algebra `B'`, with the identity of `B`, is the universal member.
  intro B y
  let φ : k →ₐ[A] B.obj := y.down.hom.hom
  let algebra_k_B : Algebra k B.obj := φ.toRingHom.toAlgebra
  let B' : TestOver k := ⟨of k B.obj, B.property⟩
  let s : B ⟶ (TestOver.restrictScalars A k).obj B' :=
    ⟨CommAlg.homOfRingHom (RingHom.id B.obj) fun x ↦ (φ.commutes x).symm⟩
  refine ⟨B', ⟨⟩, s, rfl, fun D z f e ↦ ?_, ?_⟩
  · -- By `e`, the ring map under `f` is `k`-linear; it is the only possible factorisation.
    have h_linear (x : k) : f.hom.hom (algebraMap k B.obj x) = algebraMap k D.obj x :=
      (congrArg (fun a ↦ a.down.hom.hom x) e).symm
    refine ⟨⟨CommAlg.homOfRingHom f.hom.hom.toRingHom h_linear⟩, ⟨rfl, rfl⟩, ?_⟩
    -- As `s` is the identity of `B`, another factorisation has the map of `f` underneath.
    rintro f'' ⟨-, h_comp⟩
    ext x
    exact congrArg (fun a ↦ a.hom.hom x) h_comp
  · -- On coefficients `s` acts as the identity of `B`.
    exact ConcreteCategory.bijective_of_isIso ((locConstCoeff _).map (𝟙 _))

end

/-! ### A valuation ring as a test over itself -/

section

variable (A) [IsAbsIntegrallyClosedLocal A] [PreValuationRing A]

/-- An absolutely integrally closed valuation ring as a test over itself. -/
abbrev TestOver.ofSelf : TestOver A where
  obj := of A A
  property := isTest_of_preValuationRing

variable {A} in
/-- A, seen as a test over itself, is initial among tests over A: for every test D over A, the point
map from Hom(A, D) to the one-point set is bijective. -/
lemma pointMap_ofSelf_bijective :
    AllBijective fun D : TestOver A ↦
      pointMap (Y := onePointFunctor (TestOver A)) (A := TestOver.ofSelf A) ⟨⟩ D := by
  -- As `A` is the initial `A`-algebra, its one map to `D` is the structure map of `D`.
  intro D
  refine ⟨fun f f' _ ↦ ULift.down_injective (InducedCategory.hom_ext ?_),
    fun _ ↦ ⟨ULift.up ⟨structureMap⟩, rfl⟩⟩
  ext

end

/-! ### The projective line formula over a valuation ring -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.GoodPairs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.New.Variety.relFreeAb end GRHReadable.New.Variety.relFreeAb
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Good pairs: excision, Thom retraction and Alexander duality for principal opens

Spaces are set-valued functors on the tests over `A` (`New.Variety.TestOver`, the full subcategory
of `A`-algebras satisfying `IsTest`). A pair `(Y, U)` is the functor
`New.Variety.relFreeAb U = ℤ[Y] / ℤ[U]`. The pair is good,
`New.Variety.ComparedTheory.IsFiniteLerayHirsch D`, if its cohomology with locally constant
`ℤ/ℓ`-coefficients is finite and compares bijectively with the theory `D`. Here
`New.Variety.offClosedFibre Y` is the part of `Y` on tests where the maximal ideal of `A` generates
the unit ideal.

* `New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_locally_bijective`: excision along a map
  that is Zariski-locally bijective on pairs.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_prod_projLine`: goodness descends from the
  product with `(ℙ¹, ℙ¹ ∖ (0 : 1))`.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_principal_open`: principal opens of affine space
  inside `(ℙ¹)^d`, by Alexander duality.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_standard_etale`: standard étale charts, by two
  excisions.

Notions from other files:
* `New.Variety.projLine.unimodularRow`: homogeneous coordinates (1 + uv, v) of a point of P¹(B) with
  chosen representative (u, v); `New.Variety.projLine.affinePt x` is the point (x : 1).
* `New.Variety.ComparedTheory`: a theory along g with morphisms to its coefficient from the locally
  constant ℤ/ℓ-valued functions, such that it and `New.Variety.Theory.locallyConstant` satisfy the
  projective line formula.
* `New.Variety.IsZariskiLocallyTop ι U`: every point of `Y` lies in `U` after inverting some element
  outside any given maximal ideal, that is, `U` is all of `Y` Zariski-locally.

## Relation to the literature

Known result: Comparison of cohomology theories by duality, via a diagonal kernel on products of P¹.
This step is common to several comparison theorems. It concerns torsion coefficient theories in
which the projective line is computed. In these theories, a class supported on the diagonal of
(P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
Sources for the theorems: SGA 4 XVI, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
comparison. The proof is in the spirit of Dold–Puppe dualisability.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.CommAlgCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.projLine _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.New.Variety.relFreeAb
open _root_.Polynomial hiding comp

set_option backward.isDefEq.respectTransparency false

variable {Γ : Type 1} [Category Γ] {ℓ d : ℕ} {A B R T : Type} [CommRing A]
  {g : Γ ⥤ TestOver A} [CommRing B] [CommRing R] {E Y : TestOver A ⥤ Type 1}
  {U V : Subfunctor Y} [CommRing T] [Algebra A T] (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

/-! ### Points of the line, principal open sets and the ideal of their complement -/

/-- The ideal of `B` generated by the image of `J` under `φ` and by the multihomogeneous form of
`Φ` (of degree `Φ.degreeOf i` in the `i`-th pair of coordinates) evaluated at the rows `r i`,
times the product of the second entries of the rows. -/
def multihomogeneousIdeal (Φ : MvPolynomial (Fin d) A) (J : Ideal A) (φ : A →+* B)
    (r : Fin d → B × B) : Ideal B :=
  span
      {(∑ m ∈ Φ.support,
          φ (Φ.coeff m) * ∏ i : Fin d, (r i).1 ^ m i * (r i).2 ^ (Φ.degreeOf i - m i)) *
        ∏ i : Fin d, (r i).2} ⊔
    Ideal.map φ J

/-- The ideals `multihomogeneousIdeal` are compatible with ring maps that carry the rows `r i` to
unit multiples of the rows `r' i`. -/
lemma map_multihomogeneousIdeal (Φ : MvPolynomial (Fin d) A) {J : Ideal A} {φ : A →+* B}
    (f : B →+* R) {r : Fin d → B × B} {r' : Fin d → R × R} {l : Fin d → Rˣ}
    (h_row : ∀ i : Fin d, (r i).map f f = (l i : R) • r' i) :
    (multihomogeneousIdeal Φ J φ r).map f = multihomogeneousIdeal Φ J (f.comp φ) r' := by
  -- The generator is homogeneous of degree `Φ.degreeOf i + 1` in the `i`-th row, so rescaling the
  -- rows by the units `l i` multiplies it by a unit, which does not change the ideal.
  rw [multihomogeneousIdeal, multihomogeneousIdeal, Ideal.map_sup, Ideal.map_map, map_span,
    Set.image_singleton]
  conv_rhs => rw [← span_singleton_mul_right_unit (∏ i, l i * l i ^ Φ.degreeOf i).isUnit]
  congr 3
  have h_fst (i : Fin d) : f (r i).1 = l i * (r' i).1 := congrArg Prod.fst (h_row i)
  have h_snd (i : Fin d) : f (r i).2 = l i * (r' i).2 := congrArg Prod.snd (h_row i)
  simp only [map_mul, map_sum, map_prod, map_pow, RingHom.comp_apply, h_fst, h_snd, sum_mul,
    Units.coe_prod, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc, ← prod_mul_distrib]
  -- Compare the generators monomial by monomial and row by row.
  refine sum_congr rfl fun m hm ↦ congrArg _ (prod_congr rfl fun i _ ↦ ?_)
  rw [← pow_mul_pow_sub (l i : R) (Φ.monomial_le_degreeOf i hm)]
  ring

/-- At a point `(q, φ)` of `(ℙ¹)^d × Spec A`, the ideal `multihomogeneousIdeal Φ J` for the ring map
`φ` and the unimodular rows of `q`. It is an `IdealFamily` on the elements `(B, q, φ)` over rings
`B`: one ideal of `B` for each element, compatible with ring maps (`map_eq`). -/
def multihomFamily (Φ : MvPolynomial (Fin d) A) (J : Ideal A) :
    IdealFamily (elementsProj (projLinePow (Fin d) ⊗ reprBy (CommRingCat.of A))) where
  ideal x := multihomogeneousIdeal Φ J x.2.2.down.hom fun i ↦ unimodularRow (x.2.1 i)
  map_eq := by
    rintro @⟨B, q, ⟨φ⟩⟩ @⟨B', x⟩ ⟨f : B ⟶ B', hf⟩
    obtain rfl : (projLinePow (Fin d) ⊗ reprBy (CommRingCat.of A)).map f (q, ⟨φ⟩) = x := hf
    exact map_multihomogeneousIdeal Φ f.hom fun i ↦ unimodularRow_map f (q i)

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.SmoothBaseChange
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Charted varieties, and smooth base change from a valuation ring to its fraction field

From local charts to whole varieties, for cohomology computed on test rings.

* `New.Variety.algToBaseChange`, `New.Variety.isBijective_algToBaseChange`: the cohomology of the
  base change `Y_A` on all test rings agrees with that of `Y` on tests over `A`
  (`New.Variety.TestOver`).
* `New.Variety.ComparedTheory.mem_of_isClosedClass_of_isCharting`: a class of functors governed by
  `New.Variety.ComparedTheory.IsFiniteLerayHirsch` that contains the point contains every functor
  charted by pieces étale over tori (`New.Variety.IsCharting`).
* `New.Variety.isTestCohomEquiv_baseChangeTransition`: let `A` be a valuation ring of an algebraic
  closure `Ω` of `ℚ`, of residue characteristic `p ≠ ℓ`, and let `Y` be charted; then the mod `ℓ`
  cohomology of `Y_A` and of `Y_Ω` agree.

`D.IsFiniteLerayHirsch N` says that the cohomology of `N` with locally constant `ZMod ℓ`
coefficients is finite and computes that of the theory `D`. The functor
`relFreeAb (offClosedFibre X)` is `ℤ[X] / ℤ[U]`, where `U` consists of the points over the tests in
which the maximal ideal of `A` generates the unit ideal.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsClosedClass`: A closed class P of functors D → Ab: (a) P contains every zero
  functor N (written `𝟙 N = 0`); (b) for a short exact sequence 0 → X₁ → X₂ → X₃ → 0 with X₁ in P,
  the middle term X₂ is in P exactly when the quotient X₃ is.
* `New.Variety.geomPoints`: The functor of points of the base change `X ×_R Ω` of a scheme `X` over
  `R`.

## Relation to the literature

Known result: Smooth base change, with restriction to the generic fibre bijective on cohomology.
Here it is proved for schemes that are covered by finitely many pieces étale over tori and are not
assumed proper. The base is the valuation ring of a place above p of an algebraic closure of Q, the
coefficients are the constant F_ℓ with ℓ invertible, and the result is deduced from proper base
change and duality on products of projective lines. Source: Artin, SGA 4 Exp. XV 2.1, XVI 1.2
(1973); Stacks Project Tag 0EYQ; for the route through the class of the diagonal, Zavyalov, Poincaré
duality in abstract 6-functor formalisms (arXiv 2301.03821) and Li-Reinecke-Zavyalov (arXiv
2410.08200).
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.nonZeroDivisors _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.CommRingCat _root_.GRHReadable.Set _root_.Set _root_.Localization _root_.CategoryTheory.Localization _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Algebra.IsSmoothAt _root_.GRHReadable.New.Variety.Comparison

-- Several proofs below (the universal point of `isBijective_algToBaseChange`, the units in
-- `isBijective_restrict_restrictScalars_iff`) fail without this option.
set_option backward.isDefEq.respectTransparency false

section BaseChange

variable {R : CommRingCat} (A : Type) [CommRing A] [Algebra R A] (Y : Over (Spec R))

/-- For Y over R, the map sending a point of Y over R in an A-algebra c to the point of the base
change Y_A given by it and the structure map A → c. -/
noncomputable def algToBaseChange :
    algPointsOf A R Y ⟶ forget₂ (CommAlg A) CommRingCat ⋙ geomPoints R A Y where
  -- the point `y` together with the structure map `A → c`; the two are compatible over `R`
  app c :=
    ↾fun y ↦ ⟨(⟨y.1.1⟩, ⟨ofHom (algebraMap A c)⟩), congr(⟨$(Spec.homEquiv.eq_symm_apply.1 y.1.w)⟩)⟩
  naturality _ _ f := by
    ext
    exact baseChangeOf.ext rfl fun a ↦ (f.hom.commutes a).symm

end BaseChange

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.ComparisonMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline comparison: bijectivity on étale charts and spanning of period cohomology

Write A_inf = `New.Period.Ainf`, A_max = `New.Period.Amax`, B_max = `New.Period.Bmax`, and 𝔡(B) =
`New.Variety.pdIdeal` B for the ideal of the x with n! ∣ x^n for all n. Here ξ = `New.Period.xi`
generates the kernel of θ : A_inf → O_C. Fix an action of A_inf on A_max satisfying
`New.Variety.CrysPeriodAlgebra`. For a functor P on O_C-algebras, the crystalline comparison
compares two cohomologies. The first is that of D ↦ P(D/𝔡(D)) on p-torsion-free p-complete
A_max-algebras D, with coefficients B_max ⊗ D. The second is that of P on p-adic tests. Finally, let
S be a complete discrete valuation ring with uniformiser p, let O_C be an algebra over a ring R with
a map R → S/𝔡(S), let A_max be an S-algebra, and assume a given natural map from D ↦ D/𝔡(D) (as
R-algebras via O_C → A_max/𝔡(A_max)) to D ↦ D/𝔡(D) (via R → S/𝔡(S)) on p-torsion-free p-complete
A_max-algebras is an isomorphism; let V be a subfunctor of a functor X on R-algebras with
`New.Variety.IsCharting` V (V covers X and is built from charts étale over tori). Then the classes
pulled back from D ↦ V(D/𝔡) on p-torsion-free p-complete S-algebras span the period cohomology of V
over B_max when it is finite.

## Main definitions and results

* `New.Variety.CrysPeriodAlgebra`: the properties of an A_inf-algebra structure on A_max that the
  comparison needs.
* `New.Variety.exists_crysPeriodAlgebra`: for each y in O_C with p ∣ y^N, there is an algebra
  structure as in `New.Variety.CrysPeriodAlgebra` that is equivariant for Frobenius and Galois and
  whose map O_C → A_max/𝔡(A_max) kills y.
* `New.Variety.HasCrysComparison`: the comparison along `New.Variety.crysThickening` and
  `New.Variety.testToPdReduction` is bijective in every degree.
* `New.Variety.hasCrysComparison_of_witt`, `New.Variety.hasCrysComparison_of_etale`:
  `New.Variety.HasCrysComparison` holds for P = Hom_{A_inf}(T, −), with scalars restricted from O_C
  to A_inf, when the A_inf-algebra T maps to W(b), for a perfect π-torsion-free O^♭-algebra b, by a
  map bijective on p-adic completions. It also holds for P = Hom(B, −) with B étale over O_C[G],
  where G is a ℚ≥0-module.
* `New.Variety.hasCrysComparison_chart`: the comparison holds for Hom_R(B, −) on O_C-algebras when B
  is étale over R[X_1, …, X_d], each X_i going to a unit t_i. Adjoining all roots of the t_i reduces
  it to `New.Variety.hasCrysComparison_of_etale`.
* `New.Variety.span_range_crysComparison_pull_eq_top`: for S a complete discrete valuation ring with
  uniformiser p, the classes pulled back from the cohomology of D ↦ V(D/𝔡) span the period
  cohomology of V over B_max when it is finite.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p;
  π = p♭ = `New.Variety.pFlat` is ξ mod p, the zeroth Witt coefficient of ξ.
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product S (`ProdRing`); S^♭ is the tilt of S and θ : W(S^♭) → S is
  Fontaine's map.
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Variety.compatibleRoots`: The functor of characters ℚ≥0 → A on O_C-algebras A, with the twist
  by s ↦ (ε^s)^♯ as an endomorphism (a functor on O_C-algebras × Bℕ, `New.Variety.TimesBNat`).
* `New.Variety.IsLine`: A map Y → U from a functor with an endomorphism is a line if the cohomology
  of U maps bijectively to that of Y on the product with Bℕ.

## Relation to the literature

Known result: Crystalline comparison for p-adic étale cohomology with good reduction. Only
crystallinity is proved here. It is for cohomology on p-adic test rings, which is not identified
with étale cohomology. There is no filtration and no identification with crystalline cohomology.
Invariants come from p-complete torsion-free rings modulo elements with divided powers, and they are
compared on toric towers one coordinate at a time. Source: Bhatt, Morrow, Scholze, Integral p-adic
Hodge theory, 2018, Publ. IHÉS 128, Thm 1.1(i) (first proved in Faltings, Crystalline cohomology and
p-adic Galois representations, 1989); for the site, Bhatt, Prismatic F-gauges, 2022, Rem. 2.5.12;
for the line lemma, Andreatta–Brinon, Acyclicité géométrique de B_cris relatif, 2013, Comment. Math.
Helv. 88.
-/

noncomputable section

namespace New.Variety

/-!
## Frobenius-twisted actions of A_inf on A_max and their existence

The crystalline comparison uses A_max = `New.Period.Amax` as an algebra over A_inf =
`New.Period.Ainf` through a structure as in `New.Variety.CrysPeriodAlgebra`;
`New.Variety.exists_crysPeriodAlgebra` builds one from the usual map composed with a power of
Frobenius.

* `New.Variety.integersToPdQuotient`: the ring map O_C → A_max/𝔡(A_max) induced by such an algebra
  structure.
-/

section CrystallinePeriod

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Amax _root_.WittVector _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.New.Lift

variable {p : ℕ} [ThePrime p]

/-- For t in O^♭, the map `New.Variety.integersToPdQuotient` sends the untilt t^♯ of t to the class
of the image of the Teichmüller lift [t] under the algebra structure h. -/
lemma integersToPdQuotient_untilt [h : CrysPeriodAlgebra] (t : OFlat) :
    integersToPdQuotient t.untilt = h.algebraMap (teichmuller p t) := by
  rw [← theta_teichmuller t]
  exact theta.liftOfSurjective_comp_apply ..

end CrystallinePeriod

/-!
## The comparison map and its bijectivity for étale algebras over O_C[G]

* `New.Variety.crysThickening`: a test S goes to D_S, the p-adic completion of A_max ⊗ W(S^♭).
* `New.Variety.testToPdReduction`: the O_C-algebra map S → D_S/𝔡(D_S) with θ(x) ↦ 1 ⊗ x.
-/

/-!
## Root systems of a unit form a line on p-torsion-free p-complete A_max-algebras

Here 𝔡(D) is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and a unit is taken
in D/𝔡(D).
-/

/-!
## The comparison on a chart étale over a torus

A root system of t is a character of ℚ≥0 with value t at 1.
-/

/-!
## Spanning of period cohomology by crystalline classes

Here S is a ring with a map r : R → S/𝔡(S), O_C is an R-algebra, A_max an S-algebra, and V a
subfunctor of a functor X on R-algebras.

* `New.Variety.crysComparison`, `New.Variety.toCrysPoints`: the comparison from p-torsion-free
  p-complete S-algebras to p-adic tests, and the map from V on p-adic tests to D ↦ V(D/𝔡).
-/

end New.Variety

end
end GRHReadable
end


