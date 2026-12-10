-- Prove2me | Definitions.hex_9f.hex_b9.Def_GRHReadableT071
-- name    : GRHReadableT071
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:23:20.989667+00:00
-- url     : https://prove2.me/theorems/9fb9ccb0-e626-53e8-8306-49f81f72922c
-- title:
--   Definitions bundle GRHReadableT071 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 34 declarations of that development: 15 definitions and 19 theorems. The definitions and types are `GRHReadable.NNRat.equivIcoProdNat`, `GRHReadable.New.Patching.residueLineStabilizer`, `GRHReadable.New.ThetaObject.thetaConstants`, `GRHReadable.New.Variety.PadicTest.baseOfHom`, `GRHReadable.New.Variety.counitCoeff`, `GRHReadable.New.Variety.crysBaseChange`, `GRHReadable.New.Variety.lineEnvelope`, `GRHReadable.New.Variety.lineEnvelope.incl`, `GRHReadable.New.Variety.lineEnvelope.point`, `GRHReadable.New.Variety.lineEnvelope.var`, `GRHReadable.New.Variety.lineGen`, `GRHReadable.New.Variety.periodCoeff`, `GRHReadable.New.Variety.teichReduction`, `GRHReadable.New.Variety.toCrysBaseChange`, `GRHReadable.New.Variety.toCrysPoints`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.General.Algebra.PerfectAlgebras`, `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.CrystallineFrobenius`, `Lib.PadicComparison.Primitive.ComparisonTheorem`, `Lib.PadicComparison.Primitive.PeriodCoefficients`, `Lib.PadicComparison.ToricTower`, `Lib.Shimura.ThetaModuli.ThetaFamilyRigidity`, `New.Congruences.FirstOrder.OnePrime`.
--
--   **Imports.** It imports the bundles `GRHReadableT041`, `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT048`, `GRHReadableT053`, `GRHReadableT054`, `GRHReadableT055` and `GRHReadableT056` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT086`, `GRHReadableT087`, `GRHReadableT088` and `GRHReadableT089`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_04.hex_0d.Def_GRHReadableT041
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_15.hex_35.Def_GRHReadableT053
import Definitions.hex_65.hex_de.Def_GRHReadableT054
import Definitions.hex_79.hex_da.Def_GRHReadableT055
import Definitions.hex_8f.hex_99.Def_GRHReadableT056

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Function end GRHReadable.Function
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

/-! ## Étale algebras over quotients and over perfect rings -/

section EtalePerfect

open _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.RingHom _root_.Algebra.RingHom _root_.NeZero _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Algebra.FormallyUnramified _root_.RingHom.FormallyUnramified _root_.Algebra.Etale _root_.RingHom.Etale _root_.IsLocalization _root_.IsLocalization.Away

variable [ThePrime p] (C D : Type) [CommRing C] [CommRing D] [Algebra C D]

/-- An étale algebra over a perfect ring in which p = 0 is perfect. -/
lemma perfectRing_of_etale [Etale C D] [k : PerfectRing C p] (hp : (p : C) = 0) :
    PerfectRing D p := by
  have hD : (p : D) = 0 := natCast_eq_zero_of_algebra hp D
  -- `C → D → D` (Frobenius last) is also Frobenius of `C`, a bijection, followed by `C → D`.
  have h_comm : (frobPow hD 1).comp (algebraMap C D) = (algebraMap C D).comp (frobPow hp 1) :=
    RingHom.ext fun _ ↦ by simp
  have h_etale : ((frobPow hD 1).comp (algebraMap C D)).Etale := by
    rw [h_comm]
    exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (bijective_frobPow_one hp))
      (etale_algebraMap.2 inferInstance)
  -- The identity is inverse to Frobenius of `D` up to the `p`-th power.
  exact perfectRing_of_bijective_frobPow hD
    (bijective_of_etale_of_inverse_up_to_pow C D _ h_etale hD (.id D) (by simp) (by simp))

end EtalePerfect

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.ToricTower
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAdditiveModuleCatAddCommGrpCatModuleCoeff _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCoeffActionPadicTestGenericCoeff _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.IsCell end GRHReadable.New.Variety.IsCell
namespace GRHReadable.New.Variety.periodicSeq end GRHReadable.New.Variety.periodicSeq
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Wang sequence on C × Bℕ, lines, and root systems of units via periodic sequences

Write Bℕ for the one-object category of the monoid ℕ. A functor on C × Bℕ (`New.Variety.TimesBNat`)
is a functor Y on C with an endomorphism γ. Its cohomology plays the part of that of the homotopy
quotient by γ. Cohomology is Hⁿ(Y, F) = Extⁿ(ℤ[Y], F) in functors to abelian groups. Y is a line
over a functor U on C (`New.Variety.IsLine`) if a map from Y to U is bijective on cohomology. Root
systems of a unit are defined on O_C-algebras, twisted by the character s ↦ (ε^s)^♯. For a unit `v`
of a `p`-adic test (`New.Variety.PadicTest`: its ring `ProdRing` is a product of cells `Cell j`,
`TiltRing` is its tilt, and `algFunctor` sends it to `ProdRing` as an O_C-algebra), they form a line
for the coefficients `tilt ⋙ moduleCoeff (tensorCoeff M)`, provided `moduleCoeff (tensorCoeff M)` is
acyclic on perfect rings (`New.Variety.IsAcyclicOnPerfect`). This is proved by representing them,
through tilting, by the ring of periodic sequences. There the twist becomes the shift.

## Main definitions and results

* `New.Variety.TimesBNat.shortExact_wangComplex`: the short exact sequence
  0 → ℤ[Y × ℕ] → ℤ[Y × ℕ] → ℤ[Y] → 0 (`New.Variety.TimesBNat.wangComplex`;
  `New.Variety.TimesBNat.shortExact_induced` is the same with the two maps written out). Its long
  exact sequence is the Wang sequence, since Y × ℕ on C × Bℕ has the cohomology of Y on C
  (`New.Variety.TimesBNat.isLine_fst`).
* `New.Variety.IsLine.of_acyclic`: a criterion for Y to be a line over a representable functor
  Hom(A, −), in terms of the kernel and cokernel of γ - 1 on coefficients
  (`New.Variety.KoszulExact`).
* `New.Variety.compatibleRoots`: A ↦ characters ℚ≥0 → A, that is, elements with a compatible system
  of n-th roots for all n ≥ 1.
* `New.Variety.CompatibleRootsAreLines`: the property of coefficients F and a functor ψ to
  O_C-algebras that the root systems of every unit of every ψ(A) form a line (`New.Variety.IsLine`)
  over Hom(A, −).
* `New.Variety.periodicSeq.koszulExact_shift`: in characteristic `p`, the constants contain the
  kernel of the shift minus the identity, and this map is onto (`New.Variety.KoszulExact`). This
  also holds after tensoring with a module.
* `New.Variety.PadicTest.isLine_compatibleRoots`: if `moduleCoeff (tensorCoeff M)` is acyclic on
  perfect rings (`New.Variety.IsAcyclicOnPerfect`), root systems of `v` have flat base change
  (`New.Variety.HasFlatBaseChange`) and form a line (`New.Variety.IsLine`) for the coefficients
  `tilt ⋙ moduleCoeff (tensorCoeff M)`.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.

## Relation to the literature

Known result: Faltings' toric towers and their Koszul complexes. Here the variables are treated one
at a time, and the discrete monoid generated by one automorphism replaces continuous cohomology of
Z_p^d, so that Wang sequences replace the Koszul complex. Source: P. Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Lemmas 4.5 and 5.5; Bhatt, Morrow, Scholze
2018, Lemma 7.3; Stacks project, tag 0EBS; G. Faltings, p-adic Hodge theory, J. Amer. Math. Soc. 1
(1988).
-/

noncomputable section

/-!
## Homotopy quotients on C × Bℕ, the Wang sequence and lines

`IsBijective (.restrict φ F) (freeAbMap u)` says that Hⁿ(Y, F) → Hⁿ(Y', F ∘ φ) along u : Y' → Y ∘ φ
is bijective for all n.
-/

namespace New.Variety

/-!
## Compatible root systems twisted by ε

`New.Period.epsPow` is the chosen homomorphism s ↦ ε^s from ℚ to the tilt O^♭ of O_C. The symbol ♯
is Mathlib's `PreTilt.untilt`.

* `New.Variety.compatibleRoots.atOne`: the value at 1. The twist does not change it, since ε^♯ = 1.
-/

/-!
## Periodic sequences and root systems of a unit of a test

A root system of a unit `v` of a `p`-adic test (`New.Variety.PadicTest`) is a character of `ℚ≥0`
with value `v` at `1`.

* `New.Variety.periodicSeq.koszulExact_shift`: the constants contain the kernel of the shift minus
  the identity, and this map is onto.
* `New.Variety.periodicSeq.existsUnique_hom`: the universal property, over one domain.
* `New.Variety.PadicTest.isLine_compatibleRoots`: the root systems of a unit have flat base change
  and form a line.
-/

section KummerTorsor

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.CommAlgCat _root_.Filter _root_.GRHReadable.New.Period _root_.GRHReadable.Finset _root_.Finset _root_.Pi _root_.CategoryTheory.Pi _root_.Finset.Pi _root_.IsScalarTower _root_.Fin _root_.CategoryTheory.ShortComplex _root_.ModuleCat _root_.PreTilt _root_.GRHReadable.Nat _root_.Nat _root_.Filter.Nat _root_.Finset.Nat _root_.AddConstMapClass

variable {p : ℕ} [ThePrime p] (R : Type _) [CommRing R] [Algebra OFlat R]

open _root_.GRHReadable.New.Variety.periodicSeq _root_.Multiplicative _root_.NeZero _root_.NNRat _root_.GRHReadable.New.Variety.IsCell _root_.Submonoid _root_.Equiv _root_.CategoryTheory.MonoidalCategory _root_.ModuleCat.MonoidalCategory

variable {R} {M : ModuleCat OFlat} {D E : Type*} [CommRing D] [IsDomain D] [CommRing E] [IsDomain E]

attribute [local simp] _root_.GRHReadable.New.Variety.periodicSeq.shift
/-- Let `R` be an `O^♭`-algebra, so of characteristic `p`. Let `γ` be the shift. The inclusion of
the constants in the periodic sequences is injective, and its image contains the kernel of `γ - 1`.
The map `γ - 1` is onto. These facts hold after tensoring with any `O^♭`-module `M`, that is, for
the coefficients `moduleCoeff (tensorCoeff M)`, `B ↦ B ⊗ M`. -/
lemma periodicSeq.koszulExact_shift :
    KoszulExact ((moduleCoeff (tensorCoeff M)).map
      (CommAlgCat.ofHom (toAlgHom OFlat R (periodicSeq R))))
      ((moduleCoeff (tensorCoeff M)).map (CommAlgCat.ofHom (shift R))) := by
  -- The partial sums `σ f` satisfy `(shift - 1) (σ f) = f` and `f = f 0 + σ ((shift - 1) f)`, so
  -- the sequence splits, and a split sequence stays exact after tensoring with `M`.
  have h_sum (f : periodicSeq R) : (fun k ↦ ∑ i ∈ range k, f.val i) ∈ periodicSeq R := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Periodic f.val n ! := f.prop.exists
    -- a shift by the period `n !` adds a constant, so a shift by `p * n !` adds `p` times it,
    -- which is `0` in `R`
    let s (k : ℕ) : R := ∑ i ∈ range k, f.val i
    have h_shift (k : ℕ) : s (k + n !) = s k + s n ! := by
      simp_rw [s, add_comm k, sum_range_add, add_comm n !, hn _, add_comm]
    refine mem_of_periodic (p * n !) pos' fun k ↦ ?_
    simpa [natCast_eq_zero_of_algebra_oFlat] using map_add_nsmul (AddConstMap.mk s h_shift) k p
  -- `ev₀` is the value at `0`, and `σ f` is the sequence of partial sums of `f`
  let ev₀ : periodicSeq R →ₗ[OFlat] R :=
    { toFun f := f.val 0, map_add' f g := by simp, map_smul' a f := by simp }
  let σ : periodicSeq R →ₗ[OFlat] periodicSeq R :=
    { toFun f := ⟨_, h_sum f⟩
      map_add' f g := Subtype.ext (funext fun k ↦ by simp [sum_add_distrib])
      map_smul' a f := Subtype.ext (funext fun k ↦ by simp [smul_sum]) }
  let S : ShortComplex (ModuleCat OFlat) :=
    .mk (↟(toAlgHom _ R (periodicSeq R)).toLinearMap) (↟(shift R).toLinearMap - 𝟙 _)
  let split : S.Splitting :=
    { r := ↟ev₀, s := ↟σ
      -- the value at `0` of a constant sequence is the constant
      f_r := by ext; simp [S, ev₀]
      -- `(shift - 1) (σ f) = f`
      s_g := by ext; simp [S, σ, sum_range_succ_sub_sum]
      -- `f = f 0 + σ ((shift - 1) f)`
      id := by ext; simp [S, ev₀, σ, ← sum_sub_distrib, sum_range_sub] }
  let G : ModuleCat OFlat ⥤ AddCommGrpCat.{1} :=
    tensorRight M ⋙ forget₂ .. ⋙ AddCommGrpCat.uliftFunctor
  have h_exact : (S.map G).ShortExact := (split.map G).shortExact
  -- the maps of the mapped complex become those of the statement (`simp` splits the image of
  -- `shift - 1`)
  simp [S, G, ShortComplex.map] at h_exact
  exact ⟨h_exact.ab_injective_f,
    fun x hx ↦ (ab_exact_iff _).mp h_exact.exact x (sub_eq_zero.mpr hx),
    h_exact.ab_surjective_g⟩

/-- For a ring map ψ from the periodic R-valued sequences to a ring without zero divisors and
finitely many sequences w_i, there is one index k with ψ(w_i) = ψ(w_i(k)) for all i, w_i(k)
read as a constant sequence. -/
lemma periodicSeq.exists_eq_eval {ι : Sort*} [Finite ι] (ψ : periodicSeq R →+* D)
    (w : ι → periodicSeq R) :
    ∃ k : ℕ, ∀ i : ι, ψ (w i) = ψ (algebraMap R (periodicSeq R) ((w i).val k)) := by
  -- Let `N !` be a common period. If every `k` fails for some sequence `w (f k)`, then the product
  -- over `k < N !` of `w (f k)` minus its value at `k` is `0`, while `ψ` of each factor is not.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : ι, Periodic (w i).val N ! :=
    (eventually_all.mpr fun i ↦ (w i).prop).exists
  by_contra! h_bad : ∀ k : ℕ, ∃ i : ι, ψ (w i) ≠ ψ (algebraMap R (periodicSeq R) ((w i).val k))
  choose f hf using h_bad
  have h_prod :
      ∏ k ∈ range N !, (w (f k) - algebraMap R (periodicSeq R) ((w (f k)).val k)) = 0 := by
    ext x
    -- at `x` the factor of index `x % N !` vanishes
    simp [prod_eq_zero (mem_range.mpr (x.mod_lt pos')), (hN _).map_mod_nat]
  simpa [prod_eq_zero_iff, sub_eq_zero, hf] using congrArg ψ h_prod

/-- The Kummer torsor. Let `ζ`, `r`, `u` be characters of `ℚ≥0` in a domain `E`, with `ζ a` a
primitive root of unity of order the denominator of `a` and `u 1 = r 1 ≠ 0`. Let `D` be a ring
without zero divisors, `f : R →+* D`, let `s : D → E` be any map, and let the periodic sequence
`x n` lift `k ↦ ζ n ^ k * r n` along `s ∘ f`. Then `f` has exactly one extension `ϕ` to periodic
sequences with `s (ϕ (x n)) = u n` for all `n`. -/
lemma periodicSeq.existsUnique_hom (f : R →+* D) (s : D → E) (ζ r u : Multiplicative ℚ≥0 →* E)
    (x : Multiplicative ℚ≥0 → periodicSeq R)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ), s (f ((x n).val k)) = (ζ ^ k * r) n)
    (hr_ne : r (ofAdd 1) ≠ 0) (hζ : ∀ a : Multiplicative ℚ≥0, IsPrimitiveRoot (ζ a) a.toAdd.den)
    (hu : u (ofAdd 1) = r (ofAdd 1)) :
    ∃! ϕ : periodicSeq R →+* D,
      ϕ.comp (algebraMap R (periodicSeq R)) = f ∧ ∀ n : Multiplicative ℚ≥0, s (ϕ (x n)) = u n := by
  -- Write `q n = 1 / n !`. Both `u (q n)` and `r (q n)` are `n !`-th roots of `r 1`, so they differ
  -- by a power `a n` of the primitive root `ζ (q n)`. A periodic sequence `y` takes the same value
  -- at `a n` for all large `n`, and `ϕ y` is `f` of that value.
  let q (n : ℕ) : Multiplicative ℚ≥0 := ofAdd (n ! : ℚ≥0)⁻¹
  have h_one (n : ℕ) : ofAdd 1 = q n ^ n ! := by simp [q, ← ofAdd_nsmul]
  have h_prim {n : ℕ} : IsPrimitiveRoot (ζ (q n)) n ! := by
    simpa [q, NeZero.ne, den_inv_of_ne_zero] using hζ (q n)
  have h_root (n : ℕ) : ∃ k ∈ range n !, ζ (q n) ^ k * r (q n) = u (q n) := by
    have h_pow : u (q n) ^ n ! = r (q n) ^ n ! := by simpa [h_one n] using hu
    rwa [← Polynomial.mem_nthRoots pos', h_prim.nthRoots_eq rfl, Multiset.mem_map] at h_pow
  choose a ha_lt ha using h_root
  -- the exponent `a n` is unique modulo `n !`
  have h_mod (n k : ℕ) (hk : ζ (q n) ^ k * r (q n) = u (q n)) : a n = k % n ! := by
    have hr : r (q n) ≠ 0 :=
      ne_zero_pow (factorial_ne_zero n) (by rwa [← map_pow, ← h_one n])
    refine h_prim.pow_inj (mem_range.mp (ha_lt n)) (mod_lt k pos') (mul_right_cancel₀ hr ?_)
    rw [← pow_eq_pow_mod k h_prim.pow_eq_one, ha, hk]
  -- so a sequence `y` of period `(N y) !` has the same value at every such exponent `k`
  choose N hN using fun y : periodicSeq R ↦ y.prop.exists
  have h_val (y : periodicSeq R) (k : ℕ) (hk : ζ (q (N y)) ^ k * r (q (N y)) = u (q (N y))) :
      y.val (a (N y)) = y.val k := by rw [h_mod (N y) k hk, (hN y).map_mod_nat]
  -- `a m` works at every `t` that is a multiple of `1 / m !`, so at a given `t` for large `m`
  have h_large (t : Multiplicative ℚ≥0) : ∀ᶠ m in atTop, (ζ ^ a m * r) t = u t := by
    filter_upwards [mem_atTop t.toAdd.den] with m hm
    have h_pow : q m ^ (t.toAdd.num * (m ! / t.toAdd.den)) = t :=
      toAdd.injective (by simp [q, field, dvd_factorial, hm])
    rw [← h_pow, map_pow, map_pow, ← ha m, MonoidHom.mul_apply, MonoidHom.pow_apply]
  have h_lim (y : periodicSeq R) : (fun _ ↦ y.val (a (N y))) =ᶠ[atTop] fun m ↦ y.val (a m) :=
    (h_large (q (N y))).mono fun m h_m ↦ h_val y (a m) h_m
  -- the limit of `y (a m)` is a ring map in `y`
  let lim : periodicSeq R →+* R :=
    { toFun y := y.val (a (N y))
      map_one' := rfl
      map_zero' := rfl
      map_mul' y y' :=
        eventually_const.mp ((h_lim (y * y')).trans ((h_lim y).mul (h_lim y')).symm)
      map_add' y y' :=
        eventually_const.mp ((h_lim (y + y')).trans ((h_lim y).add (h_lim y')).symm) }
  refine ⟨f.comp lim, ⟨rfl, fun t ↦ ?_⟩, ?_⟩
  · obtain ⟨m, h_eq, h_exp⟩ : ∃ m : ℕ,
        (x t).val (a (N (x t))) = (x t).val (a m) ∧ (ζ ^ a m * r) t = u t :=
      ((h_lim (x t)).and (h_large t)).exists
    show s (f ((x t).val (a (N (x t))))) = u t
    rw [h_eq, hx, h_exp]
  · rintro ψ ⟨rfl, hψ⟩
    ext y
    -- `ψ` is evaluation at one index `k` on both `y` and `x (q (N y))`; the latter pins `k` down
    obtain ⟨k, hk⟩ := exists_eq_eval ψ ![y, x (q (N y))]
    have hk_x : ψ (x (q (N y))) = ψ (algebraMap R (periodicSeq R) ((x (q (N y))).val k)) := hk 1
    have h_exp : (ζ ^ k * r) (q (N y)) = u (q (N y)) := by rw [← hx, ← hψ, hk_x, RingHom.comp_apply]
    calc ψ y = ψ (algebraMap R (periodicSeq R) (y.val k)) := hk 0
      _ = ψ (algebraMap R (periodicSeq R) (y.val (a (N y)))) := by rw [h_val y k h_exp]

/-- The map of tests `c ⟶ D` whose tilt agrees on constant sequences with the `O^♭`-algebra map `ϕ`
from the periodic sequences over the tilt of `c` to the tilt of `D`. -/
def PadicTest.baseOfHom {c D : PadicTest}
    (ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing) : c ⟶ D :=
  tilt.preimage (X := c) (ofHom (ϕ.comp (toAlgHom OFlat c.TiltRing (periodicSeq c.TiltRing))))

/-- The tilt of `PadicTest.baseOfHom ϕ` is `ϕ` on constant sequences. -/
lemma PadicTest.tiltMap_baseOfHom_apply {c D : PadicTest}
    (ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing) (y : c.TiltRing) :
    tiltMap (baseOfHom ϕ).1 y = ϕ (algebraMap c.TiltRing (periodicSeq c.TiltRing) y) :=
  ConcreteCategory.congr_hom (tilt.map_preimage _) y

/-- `PadicTest.baseOfHom ϕ` is the map of tests `f` whose tilt agrees with `ϕ` on constant
sequences. -/
lemma PadicTest.baseOfHom_eq_of_forall_algebraMap {c D : PadicTest}
    {ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing} {f : c ⟶ D}
    (h_const :
      ∀ y : c.TiltRing, ϕ (algebraMap c.TiltRing (periodicSeq c.TiltRing) y) = tiltMap f.1 y) :
    baseOfHom ϕ = f :=
  tilt.map_injective <| hom_ext <| AlgHom.ext fun y ↦
    (tiltMap_baseOfHom_apply ϕ y).trans (h_const y)

/-- A termwise relation between the untilts `♯` of two periodic sequences passes through `ϕ`: if
`(w k)^♯ = t * (w' k)^♯` for every `k`, then `(ϕ w)^♯ = t' * (ϕ w')^♯`, where `t'` is the image of
`t` under `PadicTest.baseOfHom ϕ`. -/
lemma PadicTest.untilt_map_eq_mul_of_forall {c D : PadicTest}
    (ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing) (t : c.ProdRing)
    (w w' : periodicSeq c.TiltRing) (hw : ∀ k : ℕ, (w.val k).untilt = t * (w'.val k).untilt) :
    (ϕ w).untilt = (baseOfHom ϕ).1 t * (ϕ w').untilt := by
  -- On each cell `j`, `ϕ` agrees on `w` and on `w'` with the evaluation at one index
  -- (`exists_eq_eval`).
  funext j
  let ev_j : D.ProdRing →+* D.Cell j := Pi.evalRingHom D.Cell j
  obtain ⟨k, hk⟩ := exists_eq_eval ((tiltMap ev_j).comp ϕ.toRingHom) ![w, w']
  -- where `ϕ y` agrees on the cell with `ϕ` of the constant `y k`, its untilt is that of `y k`
  -- mapped by `baseOfHom ϕ`
  have h_at_k (y : periodicSeq c.TiltRing)
      (hy : tiltMap ev_j (ϕ y) =
        tiltMap ev_j (ϕ (algebraMap c.TiltRing (periodicSeq c.TiltRing) (y.val k)))) :
      (ϕ y).untilt j = (baseOfHom ϕ).1 (y.val k).untilt j := by
    simpa [ev_j, untilt_tiltMap, ← tiltMap_baseOfHom_apply] using congrArg untilt hy
  rw [Pi.mul_apply, h_at_k w (hk 0), h_at_k w' (hk 1), hw, map_mul, Pi.mul_apply]

/-- Let `ζ` be the character `a ↦ (ε ^ a)^♯`, `r` a character of `ℚ≥0` with `r 1` a unit, and let
the periodic sequences `x n` over the tilt of `c` have untilts `k ↦ ζ n ^ k * r n`. For a map of
tests `f : c ⟶ D` and a character `u` in the ring of `D` with `u 1 = f (r 1)`, exactly one `ϕ`
from the periodic sequences to the tilt of `D` has `baseOfHom ϕ = f` and `(ϕ (x n))^♯ = u n`. -/
lemma PadicTest.existsUnique_baseOfHom_eq_and_untilt_eq {c D : PadicTest}
    (ζ r : Multiplicative ℚ≥0 →* c.ProdRing)
    (hζ_def : ζ = c.structureMap.toMonoidHom.comp (untilt.comp epsPowNNRat))
    (hr_unit : IsUnit (r (ofAdd 1)))
    (x : Multiplicative ℚ≥0 → periodicSeq c.TiltRing)
    (hx : ∀ (n : Multiplicative ℚ≥0) (k : ℕ), ((x n).val k).untilt = ζ n ^ k * r n)
    (f : c ⟶ D) (u : Multiplicative ℚ≥0 →* D.ProdRing) (hu : u (ofAdd 1) = f.1 (r (ofAdd 1))) :
    ∃! ϕ : periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing,
      baseOfHom ϕ = f ∧ ∀ n : Multiplicative ℚ≥0, (ϕ (x n)).untilt = u n := by
  subst hζ_def
  -- On one cell this is `existsUnique_hom`; `ζ` stays faithful as `OC` embeds in the cell.
  have h_cell (j : D.Index) : ∃! ϕ : periodicSeq c.TiltRing →+* PreTilt (D.Cell j) p,
      ϕ.comp (algebraMap c.TiltRing (periodicSeq c.TiltRing)) =
          tiltMap ((Pi.evalRingHom D.Cell j).comp f.1) ∧
        ∀ n : Multiplicative ℚ≥0, (ϕ (x n)).untilt = u n j := by
    let g : c.ProdRing →+* D.Cell j := (Pi.evalRingHom D.Cell j).comp f.1
    let ζ_j : Multiplicative ℚ≥0 →* D.Cell j :=
      g.toMonoidHom.comp (c.structureMap.toMonoidHom.comp (untilt.comp epsPowNNRat))
    have h_inj : Injective (g.comp c.structureMap) := injective_of_isCell _
    have hx_j (n : Multiplicative ℚ≥0) (k : ℕ) :
        untilt (tiltMap g ((x n).val k)) = (ζ_j ^ k * g.toMonoidHom.comp r) n := by
      simp [ζ_j, hx]
    have hζ_j (a : Multiplicative ℚ≥0) : IsPrimitiveRoot (ζ_j a) a.toAdd.den :=
      (isPrimitiveRoot_untilt_epsPow (ofAdd (a.toAdd : ℚ))).map_of_injective h_inj
    exact existsUnique_hom (tiltMap g) untilt ζ_j (g.toMonoidHom.comp r)
      ((Pi.evalRingHom D.Cell j).toMonoidHom.comp u) x hx_j (hr_unit.map g).ne_zero hζ_j
      (congrFun hu j)
  -- The tilt of `D` is the product of the tilts of its cells.
  choose ϕ hϕ h_unique using h_cell
  let ψ : periodicSeq c.TiltRing →+* D.TiltRing := D.tiltPiEquiv.symm.toRingHom.comp (.pi ϕ)
  have hψ_cell (j : D.Index) (y : periodicSeq c.TiltRing) :
      tiltMap (Pi.evalRingHom D.Cell j) (ψ y) = ϕ j y :=
    congrFun (D.tiltPiEquiv.right_inv fun j ↦ ϕ j y) j
  have hψ_const (y : c.TiltRing) :
      ψ (algebraMap c.TiltRing (periodicSeq c.TiltRing) y) = tiltMap f.1 y :=
    D.tiltPiEquiv.symm_apply_eq.mpr
      (funext fun j ↦ (RingHom.congr_fun (hϕ j).left y).trans (tiltMap_comp ..))
  have hψ_commutes (a : OFlat) :
      ψ (algebraMap OFlat (periodicSeq c.TiltRing) a) = algebraMap OFlat D.TiltRing a :=
    (hψ_const (algebraMap OFlat c.TiltRing a)).trans ((tilt.map f).hom.commutes a)
  refine ⟨⟨ψ, hψ_commutes⟩, ⟨baseOfHom_eq_of_forall_algebraMap hψ_const, fun n ↦ ?_⟩, ?_⟩
  · funext j
    have h_cell_x : ((ϕ j) (x n)).untilt = u n j := (hϕ j).right n
    rwa [← hψ_cell, untilt_tiltMap] at h_cell_x
  · rintro ψ' ⟨rfl, hψ'⟩
    -- on constants, `ψ'` followed by the tilt of the projection to the cell `j` is the tilt of
    -- `baseOfHom ψ'` followed by that projection
    have h_const (j : D.Index) :
        ((tiltMap (Pi.evalRingHom D.Cell j)).comp ψ'.toRingHom).comp
            (algebraMap c.TiltRing (periodicSeq c.TiltRing)) =
          tiltMap ((Pi.evalRingHom D.Cell j).comp (baseOfHom ψ').1) := by
      ext y
      simp [tiltMap_comp, ← tiltMap_baseOfHom_apply]
    have h_eq (j : D.Index) : (tiltMap (Pi.evalRingHom D.Cell j)).comp ψ'.toRingHom = ϕ j :=
      h_unique j _ ⟨h_const j, fun n ↦ (untilt_tiltMap ..).trans (congrFun (hψ' n) j)⟩
    exact AlgHom.ext fun y ↦
      D.tiltPiEquiv.eq_symm_apply.mpr (funext fun j ↦ RingHom.congr_fun (h_eq j) y)

/-- Let the coefficients `B ↦ B^♭ ⊗ M` make `Hom(b, (-)^♭)` acyclic for every perfect `b`, and let
`v` be a unit of the ring of a test `c`. The root systems of `v` (pairs of a character `u` of `ℚ≥0`
and a map of tests `f : c ⟶ D` with `u 1 = f v`, the generator of `ℕ` multiplying `u` by
`a ↦ (ε ^ a)^♯`) (a) have flat base change and (b) form a line over the functor represented by `c`:
the projection `(u, f) ↦ f` identifies the cohomology of the functor represented by `c` with that
of the homotopy quotient. -/
lemma PadicTest.isLine_compatibleRoots
    (h_acyclic : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M)))
    (c : PadicTest) (v : (algFunctor ⋙ underlyingSet) c) (hv : IsUnit v.down) :
    -- (a) the systems of roots of `v` have flat base change
    HasFlatBaseChange (freeAb (TimesBNat.incl PadicTest ⋙ compatibleRootsAt algFunctor v)) ∧
    -- (b) they form a line
    IsLine (tilt ⋙ moduleCoeff (tensorCoeff M)) (Y := compatibleRootsAt algFunctor v)
      (fibreProd.snd ..) := by
  -- The functor of root systems of `v` is `Hom(periodicSeq c.TiltRing, (-)^♭)`: choose one system
  -- `r`; the periodic sequences `x n` lifting `k ↦ (ζ ^ k * r) n` along the untilt give the
  -- universal system. As `periodicSeq c.TiltRing` is perfect, both claims follow, `shift` acting as
  -- multiplication by the character `ζ : a ↦ (ε ^ a)^♯`.
  obtain ⟨r, x, hr_one, hx⟩ := exists_rootSystem_periodicSeq c hv
  obtain rfl : (⟨r (ofAdd 1)⟩ : (algFunctor ⋙ underlyingSet).obj c) = v := congrArg ULift.up hr_one
  have h_perfect : PerfectRing (periodicSeq c.TiltRing) p := perfectRing
  let ζ : Multiplicative ℚ≥0 →* c.ProdRing :=
    c.structureMap.toMonoidHom.comp (untilt.comp epsPowNNRat)
  -- The maps `ϕ` from `periodicSeq c.TiltRing` to the tilt of `D`; on constants each restricts to
  -- the map of tests `baseOfHom ϕ`.
  let Hom (D : PadicTest) := periodicSeq c.TiltRing →ₐ[OFlat] D.TiltRing
  -- So `n ↦ (ϕ (x n))^♯` is a character, a system of roots of the image of `v`.
  let sys {D : PadicTest} (ϕ : Hom D) : Multiplicative ℚ≥0 →* D.ProdRing :=
    { toFun := untilt ∘ ϕ ∘ x
      map_one' := by
        have h_x_one (k : ℕ) :
            ((x 1).val k).untilt = 1 * ((1 : periodicSeq c.TiltRing).val k).untilt := by
          simp [hx]
        simpa using untilt_map_eq_mul_of_forall ϕ 1 (x 1) 1 h_x_one
      map_mul' a b := by
        have h_x_mul (k : ℕ) :
            ((x (a * b)).val k).untilt = 1 * ((x a * x b).val k).untilt := by
          simp [hx, mul_pow, mul_mul_mul_comm]
        simpa using untilt_map_eq_mul_of_forall ϕ 1 (x (a * b)) (x a * x b) h_x_mul }
  have h_sys_one {D : PadicTest} (ϕ : Hom D) : sys ϕ (ofAdd 1) = (baseOfHom ϕ).1 (r (ofAdd 1)) := by
    -- `ζ 1 = 1`, so the sequence `x 1` lifts the constant `r 1`
    have h_x_one (k : ℕ) : ((x (ofAdd 1)).val k).untilt =
        r (ofAdd 1) * ((1 : periodicSeq c.TiltRing).val k).untilt := by
      simp [hx]
    show (ϕ (x (ofAdd 1))).untilt = _
    simpa using untilt_map_eq_mul_of_forall ϕ (r (ofAdd 1)) (x (ofAdd 1)) 1 h_x_one
  -- The shift multiplies each root `(ϕ (x n))^♯` by `(ε ^ n)^♯`, read in `D`.
  have h_shift {D : PadicTest} (ϕ : Hom D) (n : Multiplicative ℚ≥0) :
      (ϕ (shift _ (x n))).untilt = algebraMap OC D.ProdRing (untilt (epsPowNNRat n)) * sys ϕ n := by
    have h_x_succ (k : ℕ) :
        ((shift c.TiltRing (x n)).val k).untilt = ζ n * ((x n).val k).untilt := by
      simp [hx, ζ, _root_.pow_succ', mul_assoc]
    exact (untilt_map_eq_mul_of_forall ϕ (ζ n) (shift c.TiltRing (x n)) (x n) h_x_succ).trans
      (congrArg (· * sys ϕ n) ((baseOfHom ϕ).commutes (untilt (epsPowNNRat n))))
  -- Universality: a map `f` of tests and a system `u` of roots of `f v` come from one `ϕ`.
  have h_univ {D : PadicTest} (f : c ⟶ D) (u : Multiplicative ℚ≥0 →* D.ProdRing)
      (hu : u (ofAdd 1) = f.1 (r (ofAdd 1))) : ∃! ϕ : Hom D, baseOfHom ϕ = f ∧ sys ϕ = u := by
    have h_sys_eq (ϕ : Hom D) : sys ϕ = u ↔ ∀ n, (ϕ (x n)).untilt = u n := MonoidHom.ext_iff
    simpa only [h_sys_eq] using existsUnique_baseOfHom_eq_and_untilt_eq ζ r rfl hv x hx f u hu
  -- So `ϕ ↦ (sys ϕ, baseOfHom ϕ)` is a bijection onto the pairs of the statement.
  let Fib : PadicTest ⥤ Type 1 :=
    TimesBNat.incl PadicTest ⋙ compatibleRootsAt algFunctor ⟨r (ofAdd 1)⟩
  let toFib (D : PadicTest) (ϕ : (tilt ⋙ reprBy (.of _ (periodicSeq c.TiltRing))).obj D) :
      Fib.obj D :=
    ⟨(⟨sys ϕ.down.hom⟩, ⟨baseOfHom ϕ.down.hom⟩), congrArg ULift.up (h_sys_one ϕ.down.hom)⟩
  have h_bij (D : PadicTest) : Bijective (toFib D) := by
    refine (bijective_iff_existsUnique _).2 fun ⟨⟨⟨u⟩, ⟨f⟩⟩, hu⟩ ↦ ?_
    obtain ⟨ϕ, ⟨rfl, rfl⟩, h_unique⟩ := h_univ f u (congrArg ULift.down hu)
    refine ⟨⟨ofHom ϕ⟩, rfl, fun ψ hψ ↦ ?_⟩
    -- `toFib D ψ = toFib D ⟨ofHom ϕ⟩` compares the maps of tests and the root systems
    have h_pair : (toFib D ψ).val = (toFib D ⟨ofHom ϕ⟩).val := congrArg Subtype.val hψ
    have h_base_eq : baseOfHom ψ.down.hom = baseOfHom ϕ := congrArg (ULift.down ∘ Prod.snd) h_pair
    have h_sys_eq : sys ψ.down.hom = sys ϕ := congrArg (ULift.down ∘ Prod.fst) h_pair
    rw [← h_unique ψ.down.hom ⟨h_base_eq, h_sys_eq⟩]
    rfl
  -- The bijection is natural in the test `D`.
  let e : tilt ⋙ reprBy (.of _ (periodicSeq c.TiltRing)) ≅ Fib :=
    NatIso.ofComponents (fun D ↦ (Equiv.ofBijective _ (h_bij D)).toIso) fun f ↦ by
      ext ⟨⟨ϕ⟩⟩
      have h_sys_map : sys ((tilt.map f).hom.comp ϕ) = f.toRingHom.toMonoidHom.comp (sys ϕ) :=
        MonoidHom.ext fun _ ↦ untilt_tiltMap f.1 _
      have h_base_map : baseOfHom ((tilt.map f).hom.comp ϕ) = baseOfHom ϕ ≫ f :=
        baseOfHom_eq_of_forall_algebraMap fun y ↦
          ((tiltMap_comp ..).trans (congrArg _ (tiltMap_baseOfHom_apply ϕ y))).symm
      exact Subtype.ext (Prod.ext (congrArg ULift.up h_sys_map) (congrArg ULift.up h_base_map))
  -- Flat base change: by `homTiltIso` the functor is that of points of an `OC`-algebra. The line:
  -- `IsLine.of_acyclic` asks for acyclicity, the actions of constants and shift, and
  -- `koszulExact_shift`.
  refine ⟨hasFlatBaseChange_of_iso_reprBy (homTiltIso.symm ≪≫ e), ?_⟩
  refine .of_acyclic e (h_acyclic _) _ _ (fun _ _ ↦ tilt.map_preimage _) ⟨?_⟩ koszulExact_shift
  -- The generator of `ℕ` multiplies a root system by `(ε ^ a)^♯`, as the shift does.
  ext D ⟨⟨ϕ⟩⟩
  exact Subtype.ext (Prod.ext (congrArg ULift.up (MonoidHom.ext (h_shift ϕ))) rfl)

end KummerTorsor

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.PeriodCoefficients
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tilts and period coefficients of p-adic tests: products, comparisons, theories

This file treats the `p`-adic side of the comparison of cohomologies. A `p`-adic test `c`
(`New.Variety.PadicTest`) has a ring `R = c.ProdRing`, a generic ring `R[1/p] = c.GenericRing` and a
tilt `R♭` (`New.Variety.PadicTest.tilt`), an algebra over `O♭ = OFlat`. Here `^` denotes `p`-adic
completion. `S` is an `A_inf`-algebra and `K` is an `S`-algebra.

## Main definitions and results

* `New.Variety.bijective_prod_tilt`: bijectivity of `x ↦ (f x, g x)`, which recognises a product,
  passes from the rings of `p`-adic tests to their tilts.
* `New.Variety.IsPeriodRingPair`: `S` is `p`-torsion-free and `p`-complete, `p` divides the image of
  `ξ`, and `τ` is a unit in `K`.
* `New.Variety.hasPartitions_periodAlg`: a functor `Ψ` with an isomorphism `θ` from the period
  coefficients `asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K` turns a product of two tests into a
  product (`New.Variety.HasPartitions`).
* `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff`: for an `A_inf`-algebra `S` with
  `IsPeriodRingPair p S K` and `Flat S K`, under base-change hypotheses on `N` and `N'` and with
  `ψ`, `ψ'` perfect and torsion-free, bijectivity of a comparison of cohomology groups
  (`New.Variety.CoeffCompBijective`) passes from the coefficients `b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪`
  (`New.Variety.almostCoeff`) to the coefficients `b ↦ K ⊗ (S ⊗ W(b))^` (`New.Variety.periodAlg`).
  The bridge is the ideal `W(𝔪)` of `A_inf` (`New.Lift.wittOfMaxIdeal`). It reduces to `𝔪` modulo
  `p` and contains `τ` (`New.Period.tau`).
* `New.Variety.primitiveMap`: the `O♭`-algebra map `O♭ ⊗_{𝔽_p} LC(Spec R[1/p]) → R♭` that extends
  `New.Variety.locConstToTilt`, where `LC` denotes locally constant functions.
* `New.Variety.tiltTheory`: with coefficients `R ↦ R♭ ⊗_{O♭} M`, a theory (`New.Variety.Theory`)
  along `New.Variety.genericTestOver`.

Notions from other files:
* `New.Period.OFlat`: the ring `O♭`, the inverse limit of `O_C / p` along `x ↦ x ^ p`.
* `New.Variety.IsPerfectTorsionFree b`: the `O♭`-algebra `b` is perfect, and `pFlat`, the class of
  `ξ` modulo `p`, is a non-zero-divisor on it.
* `New.Variety.CoeffCompBijective β α F`: the comparison of cohomology groups along `β` and `α` is
  bijective in every degree for the coefficients `F`.
* `New.Variety.moduleCoeff F`: a functor `F` to modules, read as a functor to abelian groups, to
  serve as coefficients of cohomology.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.TestCovers` and `Lib.PadicComparison.HodgeTate.PeriodMap`
for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Products of p-adic tests under tilting and product-preserving functors

A product of two objects is recognised here by the map `x ↦ (f x, g x)` being bijective.
-/

/-!
## Period ring pairs and additivity of period coefficients

Let `S` be an `A_inf`-algebra and `K` an `S`-algebra. The period coefficient sends a `p`-adic test
with ring `R` to `K ⊗ (S ⊗ W(R♭))^`, where `^` is `p`-adic completion. `Ψ` is any functor
isomorphic to it.
-/

section PeriodPairs

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.Equiv

variable (p : ℕ) (S : Type) [CommRing S]
  (K : Type _) [CommRing K] [Algebra S K] [ThePrime p] [Algebra Ainf S]
  {Ψ : PadicTest ⥤ ModuleCat K}

variable {p S}

/-- Let `Ψ` be isomorphic (by `θ`) to the period coefficient `c ↦ K ⊗ (S ⊗ W(R♭))^`. Then `Ψ` has
partitions: tests can be cut along idempotents, and `Ψ` sends a product of two tests to the
product of its values. -/
lemma hasPartitions_periodAlg (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) :
    HasPartitions ringFunctor (moduleCoeff Ψ) := by
  refine ⟨exists_isQuotientByElem, fun {A B₁ B₂ : PadicTest} f g hfg ↦ ?_⟩
  -- Tilting keeps the product, and so do Witt vectors, which are sequences of coordinates.
  let e {R : Type} : WittVector p R ≃ (ℕ → R) := mk WittVector.coeff .mk'
  let W : PadicTest ⥤ ModuleCat Ainf := asModules (tilt ⋙ wittFunctor)
  have h_witt : Function.Bijective fun x : W.obj A ↦ (W.map f x, W.map g x) :=
    ((arrowProdEquivProdArrow ℕ (fun _ ↦ tilt.obj B₁) (fun _ ↦ tilt.obj B₂)).trans
      (e.prodCongr e).symm).bijective.comp
      ((bijective_prod_tilt f g hfg).comp_left.comp e.bijective)
  -- So do base change to `S`, completion of modules and base change to `K`.
  let Φ : PadicTest ⥤ ModuleCat K :=
    asModules (tilt ⋙ wittFunctor ⋙ algBaseChange S) ⋙ moduleCompletion S p ⋙ tensorWith K K
  have h_ten : Function.Bijective fun x : Φ.obj A ↦ (Φ.map f x, Φ.map g x) :=
    (h_witt.map_prod (tensorWith S S ⋙ forget _)).map_prod
      (moduleCompletion S p ⋙ tensorWith K K ⋙ forget _)
  -- The composite `Φ` is isomorphic to `Ψ`, by `moduleCompletionIso` and `θ`.
  let θ' : Φ ≅ Ψ :=
    (Functor.isoWhiskerRight
      ((tilt ⋙ wittFunctor ⋙ algBaseChange S).isoWhiskerLeft (moduleCompletionIso S p)) _ ≪≫ θ :)
  -- The square of `θ'` with the two pairs of maps commutes, by naturality of `θ'`.
  have h_comm (x : Φ.obj A) : (Ψ.map f (θ'.hom.app A x), Ψ.map g (θ'.hom.app A x)) =
      Prod.map (θ'.hom.app B₁) (θ'.hom.app B₂) (Φ.map f x, Φ.map g x) := by
    simp
  have hθ' (A : PadicTest) : Function.Bijective (θ'.hom.app A) := (θ'.app A).toLinearEquiv.bijective
  exact ((Comparison.bijective_iff_of_comm_sq h_comm (hθ' A) ((hθ' B₁).prodMap (hθ' B₂))).mp
    h_ten).map_prod (forget _ ⋙ uliftFunctor)

end PeriodPairs

/-! ## Passing bijectivity from almost coefficients to period coefficients -/

/-!
## Near-zero submodules and the generic fibre of a p-adic test

* `New.Variety.PadicTest.nearZeros`: the submodule of near-zero elements.
* `New.Variety.PadicTest.bijective_locConstAlg_map_algebraMap`: locally constant functions on
  `Spec R` and on `Spec R[1/p]` correspond.
* `New.Variety.genericTestOver`: the functor `c ↦ R[1/p]` to tests over `Ω`.
-/

/-!
## Locally constant functions into the tilt and the theory R♭ ⊗ M

Take an ideal `I` of `R[1/p]`. The maps of tests that kill `I` are those whose tilt factors through
the perfect quotient of `R♭` by the ideal `New.Variety.PadicTest.tiltNearZeros`.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.ComparisonMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.Envelope end GRHReadable.New.Variety.Envelope
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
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

/-!
## The comparison map and its bijectivity for étale algebras over O_C[G]

* `New.Variety.crysThickening`: a test S goes to D_S, the p-adic completion of A_max ⊗ W(S^♭).
* `New.Variety.testToPdReduction`: the O_C-algebra map S → D_S/𝔡(D_S) with θ(x) ↦ 1 ⊗ x.
-/

section CrystallineEtale

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period _root_.CategoryTheory.ObjectProperty _root_.CommAlgCat _root_.ULift _root_.CategoryTheory.ULift _root_.RingHom _root_.GRHReadable.New.Variety.PadicTest
open _root_.WittVector hiding map_surjective

variable {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]

/-- For a p-adic test `c` with ring S and x in W(S^♭), `New.Variety.testToPdReduction` sends θ(x), θ
Fontaine's map, to the class of 1 ⊗ x in D/𝔡(D), D the p-adic completion of A_max ⊗ W(S^♭) over
A_inf. Here `.of _ _` is the map `AdicCompletion.of` into D and `Quot.mk _` the class modulo
𝔡(D). -/
lemma testToPdReduction_theta (c : PadicTest) (x : WittVector p (PreTilt c.ProdRing p)) :
    testToPdReduction c (fontaineTheta c.ProdRing p x) = Quot.mk _ (.of _ _ (1 ⊗ₜ x)) := by
  -- `θ x` is the image of `1 ⊗ₜ x` under `thetaIso`, which cancels against its inverse in
  -- `testToPdReduction`; the remaining map sends `s ⊗ₜ x` to `s` times the class of `1 ⊗ₜ x`.
  refine .trans ?_ (one_smul OC _)
  -- `erw`: the rewrites need the irreducible `testToPdReduction` and the coercions of `thetaIso`
  -- unfolded.
  erw [← thetaIso_hom_one_tmul, testToPdReduction, ← NatTrans.comp_app_apply, Iso.hom_inv_id_assoc]
  rfl

/-- Let E be a p-torsion-free p-complete A_max-algebra, 𝔡(E) the ideal `New.Variety.pdIdeal`, and b
a perfect O^♭-algebra, with A_inf acting on A_max through the standing structure
`h : CrysPeriodAlgebra`. Then every A_inf-algebra map from the Witt vectors W(b) to E/𝔡(E) lifts
uniquely to an A_inf-algebra map W(b) → E. Here A_inf acts on E/𝔡(E) through θ and
`integersToPdQuotient`, and the lift means that composing with the quotient map
`New.Variety.toPdReduction` : E → E/𝔡(E) is a bijection. -/
lemma bijective_comp_toPdReduction_app (E : CrysTest Amax) (b : CommAlg OFlat) [PerfectRing b p] :
    Bijective fun g : wittFunctor.obj b ⟶ (restrictAlg Ainf Amax).obj E.obj ↦
      g ≫ toPdReduction.app E := by
  rw [bijective_iff_existsUnique]
  rintro ⟨f, f_comm⟩
  -- `p = 0` in `E / 𝔡`, so `f` kills `p W b` and factors as `F ∘ constantCoeff`.
  obtain ⟨-, -, h_ker, -⟩ := isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat b
  have ker_le : RingHom.ker constantCoeff ≤ RingHom.ker f := by
    rw [h_ker]
    exact (span_singleton_le_iff_mem _).mpr ((map_natCast f p).trans E.p_eq_zero_mod_pdIdeal)
  obtain ⟨F, rfl⟩ : ∃ F : b →+* E.obj ⧸ pdIdeal E.obj, F.comp constantCoeff = f :=
    ⟨_, constantCoeff.liftOfSurjective_comp (constantCoeff_surjective p) ⟨f, ker_le⟩⟩
  obtain ⟨w, hw, w_unique⟩ :
      ∃! w : WittVector p b →+* E.obj, ∀ x : WittVector p b,
        pdQuotientMk E.obj (w x) = F (x.coeff 0) :=
    E.property.existsUnique_witt_lift natCast_eq_zero_of_algebra_oFlat F
  -- `w` is `Ainf`-linear: on `Ainf = W OFlat` both sides lift the same map to `E / 𝔡`.
  have w_comm : w.comp (WittVector.map (algebraMap OFlat b)) =
      algebraMap Ainf ((restrictAlg Ainf Amax).obj E.obj) :=
    (E.property.existsUnique_witt_lift natCast_eq_zero_of_algebra_oFlat
        (F.comp (algebraMap OFlat b))).unique (fun x ↦ hw (.map _ x))
      fun x ↦ ((toPdReduction.app E).hom.commutes x).trans (f_comm x).symm
  refine ⟨CommAlg.homOfRingHom w (RingHom.congr_fun w_comm), ext_apply hw, ?_⟩
  -- Any other lift `g` lifts `F ∘ constantCoeff` as `w` does, so it is `w`.
  intro g hg
  have hg_eq_w : g.hom.toRingHom = w := w_unique _ (ConcreteCategory.congr_hom hg)
  exact ext_apply (RingHom.congr_fun hg_eq_w)

omit h in
open _root_.AddMonoidAlgebra _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.AlgebraMonoidAlgebra in
/-- Let G be a commutative monoid that is a module over ℚ≥0, T an étale algebra over the monoid
algebra A_inf[G] (and an A_inf-algebra through it), and b = O^♭[G] ⊗_{A_inf[G]} T, assumed perfect.
Then there is an A_inf-algebra map k : T → W(b) that induces a bijection of p-adic completions. -/
lemma exists_isCompletionBijective_witt_tensor (G : Type) [AddCommMonoid.{0} G]
    [Module ℚ≥0 G] (T : CommAlg Ainf[G]) [Etale Ainf[G] T] [Algebra Ainf T]
    [IsScalarTower Ainf Ainf[G] T]
    (h_perf : PerfectRing (CommAlgCat.of OFlat (OFlat[G] ⊗[Ainf[G]] T)) p) :
    ∃ k : CommAlgCat.of Ainf T ⟶ wittFunctor.obj (CommAlgCat.of OFlat (OFlat[G] ⊗[Ainf[G]] T)),
      IsCompletionBijective p k.hom.toLinearMap := by
  -- `T` is formally smooth over `W = Ainf[G]` and `W(b)` is `p`-complete, so `t ↦ 1 ⊗ t` lifts to
  -- `κ : T → W(b)`; as `T → b` is reduction modulo `p` and `W(b)` is `p`-torsion-free, `κ` is
  -- bijective modulo every power of `p`.
  let W : Type := Ainf[G]
  let b : CommAlg OFlat := CommAlgCat.of OFlat (OFlat[G] ⊗[W] T)
  -- `W(b)` is `p`-torsion-free and `p`-complete (`h_ct`), and `W(b) → b` is onto with kernel `(p)`.
  obtain ⟨h_mod, h_ct, h_ker, -⟩ :
      IsReductionMod p (constantCoeff : WittVector p b →+* b) ∧
        IsCompleteTorsionFree (WittVector p b) ∧
        RingHom.ker (constantCoeff : WittVector p b →+* b) = span {(p : WittVector p b)} ∧ _ :=
    isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat b
  -- `W(b)` is a `W`-algebra, the elements of `G` going to Teichmüller representatives.
  let wittAlgebra : Algebra (WittVector p OFlat)[G] (WittVector p b) :=
    (liftNCRingHom (map (algebraMap OFlat b)) ((teichmuller p).comp
      (includeLeftRingHom.toMonoidHom.comp (of OFlat G))) fun _ _ ↦ .all ..).toAlgebra
  have h_constantCoeff_comp :
      constantCoeff.comp (algebraMap W (WittVector p b)) = algebraMap W b := by
    -- on `Ainf`, and on the elements of `G`, sent to Teichmüller representatives
    ext <;> simp [b, W, algebraMap_toAlgebra, ← AddMonoidAlgebra.one_def,
      ← Algebra.TensorProduct.one_def]
  let coeff₀ : WittVector p b →ₐ[W] b :=
    ⟨constantCoeff, fun a ↦ RingHom.congr_fun h_constantCoeff_comp a⟩
  obtain ⟨h_constantCoeff_surj, -⟩ := h_mod
  let e : (WittVector p b ⧸ ker coeff₀) ≃ₐ[W] b :=
    quotientKerAlgEquivOfSurjective h_constantCoeff_surj
  have h_complete : IsAdicComplete (ker coeff₀) (WittVector p b) := by
    rw [show ker coeff₀ = span {(p : WittVector p b)} from h_ker]
    exact h_ct.complete
  obtain ⟨κ, hκ⟩ : ∃ κ : T →ₐ[W] WittVector p b,
      (Ideal.Quotient.mkₐ W (ker coeff₀)).comp κ = e.symm.toAlgHom.comp includeRight :=
    FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (e.symm.toAlgHom.comp includeRight)
  have hκ_coeff (t : T) : constantCoeff (κ t) = (1 ⊗ₜ t : b) :=
    e.eq_symm_apply.mp (AlgHom.congr_fun hκ t)
  -- `κ` is `Ainf`-linear, as `Ainf` acts on `T` through `W`.
  have hκ_algebraMap (a : Ainf) :
      κ (algebraMap Ainf T a) = WittVector.map (algebraMap OFlat b) a := by
    rw [IsScalarTower.algebraMap_apply Ainf W T, κ.commutes]
    -- `erw`: the `W`-algebra structure on `W(b)` is `wittAlgebra`, which `rw` does not unfold.
    erw [liftNC_single, map_one, mul_one, Algebra.algebraMap_self_apply]
  let k : .of Ainf T ⟶ wittFunctor.obj b := CommAlg.homOfRingHom κ.toRingHom hκ_algebraMap
  refine ⟨k, ?_⟩
  -- `T → b` is onto with kernel `p T`, being a base change of `Ainf → OFlat`. Hence `κ` is
  -- bijective modulo `p`.
  have h_surj (y : WittVector p b) : ∃ t : T, ↑p ∣ y - κ t := by
    obtain ⟨t, ht⟩ : ∃ t : T, (1 ⊗ₜ[W] t : b) = y.coeff 0 :=
      mk_surjective W T OFlat[G] (map_surjective _ (constantCoeff_surjective p)) (y.coeff 0)
    refine ⟨t, mem_span_singleton.mp (h_ker.le ?_)⟩
    exact (sub_mem_ker_iff _).2 ((hκ_coeff t).trans ht).symm
  have h_dvd (t : T) (ht : ↑p ∣ κ t) : ↑p ∣ t := by
    have h_κ_mem : constantCoeff (κ t) = 0 := h_ker.ge (mem_span_singleton.mpr ht)
    have h_one_tmul : (1 ⊗ₜ[W] t : b) = 0 := (hκ_coeff t).symm.trans h_κ_mem
    -- Cancel `W`: `b = O^♭ ⊗_{Ainf} T`, and `T → O^♭ ⊗_{Ainf} T` is reduction modulo `p`.
    have h_zero : algebraMap Ainf OFlat 1 ⊗ₜ[Ainf] t = 0 := by
      let cancelBaseChange : OFlat[G] ⊗[W] T ≃ₐ[OFlat] OFlat ⊗[Ainf] T :=
        IsPushout.cancelBaseChangeAlg Ainf OFlat W OFlat[G] T
      apply cancelBaseChange.symm.injective
      simpa [cancelBaseChange, ← AddMonoidAlgebra.one_def] using h_one_tmul
    -- The first clause of `isReductionMod_constantCoeff_and_isCompleteTorsionFree`, with `S` left
    -- to unification: naming `S` and the clause makes the unification of the two linear maps time
    -- out.
    obtain ⟨-, h_exact⟩ : IsReductionMod p ((Algebra.linearMap Ainf OFlat).lTensor T) :=
      (isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat _).1.lTensor _
    obtain ⟨y, hy⟩ : ∃ y : T ⊗[Ainf] Ainf, p • y = t ⊗ₜ 1 :=
      (h_exact (t ⊗ₜ 1)).mp ((TensorProduct.comm ..).injective h_zero)
    exact ⟨TensorProduct.rid Ainf T y,
      by simpa [← nsmul_eq_mul] using congrArg (TensorProduct.rid Ainf T) hy.symm⟩
  -- As `W(b)` is `p`-torsion-free, injectivity modulo `p` passes to all powers of `p`.
  have h_map_mul (t : T) : k.hom ((p : T) * t) = (p : wittFunctor.obj b) * k.hom t := by simp
  have h_p_mem : (p : WittVector p b) ∈ nonZeroDivisors (WittVector p b) :=
    mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
      h_ct.regular.right_eq_zero_of_smul (by rwa [nsmul_eq_mul])
  exact .of_dvd_sub_of_pow_dvd _ h_surj fun n t ↦ pow_dvd_of_map h_map_mul h_p_mem h_dvd

end CrystallineEtale

/-!
## Root systems of a unit form a line on p-torsion-free p-complete A_max-algebras

Here 𝔡(D) is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and a unit is taken
in D/𝔡(D).
-/

section CrystallineLines

open _root_.GRHReadable.Nat _root_.Nat _root_.AddMonoidAlgebra _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period _root_.SModEq _root_.WittVector _root_.NNRat _root_.GRHReadable.New.Variety.Envelope

variable {p : ℕ} [ThePrime p]

/-- The split of c ∈ ℚ≥0 into its fractional part c − ⌊c⌋, in [0, 1), and its integral part ⌊c⌋. -/
def _root_.GRHReadable.NNRat.equivIcoProdNat : ℚ≥0 ≃ Set.Ico (0 : ℚ≥0) 1 × ℕ where
  toFun c := (⟨c - ⌊c⌋₊, by simp [tsub_lt_iff_left, floor_le, lt_floor_add_one]⟩, ⌊c⌋₊)
  invFun := fun (a, n) ↦ a + n
  left_inv := by aesop_cat (add simp floor_le)
  right_inv := by aesop_cat (add simp [floor_add_natCast, floor_le])

/-- For t in a p-torsion-free p-complete A_max-algebra A, the element t − v of A[ℚ≥0], where
`single a 1` stands for v^a. -/
abbrev lineGen {A : CrysTest Amax} (t : A.obj) : A.obj[ℚ≥0] := single 0 t - single 1 1

/-- The divided power envelope of A[ℚ≥0] along t − v (`lineGen`). -/
abbrev lineEnvelope {A : CrysTest Amax} (t : A.obj) : CrysTest Amax :=
  Envelope _ {lineGen t}

/-- The map from A to the envelope `lineEnvelope t`. -/
abbrev lineEnvelope.incl {A : CrysTest Amax} (t : A.obj) : A ⟶ lineEnvelope t :=
  ⟨CommAlgCat.ofHom (Algebra.algHom ..)⟩

/-- The character a ↦ v^a of ℚ≥0 in the envelope `lineEnvelope t`. -/
abbrev lineEnvelope.var {A : CrysTest Amax} (t : A.obj) :
    Multiplicative ℚ≥0 →* (lineEnvelope t).obj :=
  (algebraMap A.obj[ℚ≥0] (lineEnvelope t).obj).toMonoidHom.comp (of A.obj ℚ≥0)

/-- In the envelope `lineEnvelope t`, the variable v and t agree modulo 𝔡, because t − v has
divided powers there. -/
lemma pdQuotientMk_lineEnvelope_var_ofAdd_one {A : CrysTest Amax} (t : A.obj) :
    pdQuotientMk (lineEnvelope t).obj (lineEnvelope.var t (.ofAdd 1)) =
      pdQuotientMk (lineEnvelope t).obj (algebraMap A.obj (lineEnvelope t).obj t) := by
  have h_sub_mem : algebraMap A.obj (lineEnvelope t).obj t - lineEnvelope.var t (.ofAdd 1) ∈
      pdIdeal (lineEnvelope t).obj := by
    simpa [lineGen] using! algebraMap_mem_pdIdeal (A.obj[ℚ≥0]) {lineGen t} rfl
  exact (Ideal.Quotient.eq.mpr h_sub_mem).symm

/-- The point of the root systems of t modulo 𝔡 at the envelope `lineEnvelope t`: the variable v
modulo 𝔡, and the map from A. -/
abbrev lineEnvelope.point [CrysPeriodAlgebra] {A : CrysTest Amax} (t : A.obj) :
    (TimesBNat.incl _ ⋙ compatibleRootsAt (pdReduction integersToPdQuotient) ⟨⟦t⟧⟩)
      (lineEnvelope t) :=
  ⟨(⟨(pdQuotientMk _).toMonoidHom.comp (lineEnvelope.var t)⟩, ⟨lineEnvelope.incl t⟩),
    congrArg ULift.up (pdQuotientMk_lineEnvelope_var_ofAdd_one t)⟩

/-- The envelope `lineEnvelope t` with its point `lineEnvelope.point t` represents the root systems
of t modulo 𝔡: for every p-torsion-free p-complete A_max-algebra B, a map f : A → B with a
character of ℚ≥0 in B/𝔡(B) whose value at 1 is f(t) modulo 𝔡 comes from exactly one map from the
envelope to B. -/
lemma bijective_pointMap_lineEnvelope_point [CrysPeriodAlgebra]
    {A : CrysTest Amax} (t : A.obj) (B : CrysTest Amax) :
    Bijective (pointMap (lineEnvelope.point t) B) := by
  let z : A[ℚ≥0] := lineGen t
  let E : CrysTest Amax := lineEnvelope t
  let i : A ⟶ E := lineEnvelope.incl t
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  refine (bijective_iff_existsUnique _).2 ?_
  rintro ⟨⟨⟨w⟩, ⟨f⟩⟩, hw⟩
  -- a root system in `B / 𝔡` lifts uniquely to `χ` in `B`; `(f, χ)` factors uniquely through `E`
  obtain ⟨χ, rfl⟩ := B.property.monoidHom_lift_bijective.surjective w
  have h_diff_mem : f.hom.hom t - χ (.ofAdd 1) ∈ pdIdeal B :=
    SModEq.sub_mem.mp (ULift.ext_iff.mp hw).symm
  have h_lift_mem : ∀ y ∈ ({z} : Set A[ℚ≥0]),
      liftNCAlgHom f.hom.hom χ (fun _ _ ↦ Commute.all _ _) y ∈ pdIdeal B := by
    simpa [z, lineGen] using h_diff_mem
  obtain ⟨g, hg, g_unique⟩ :=
    existsUnique_lift _ {z} (liftNCAlgHom f.hom.hom χ fun _ _ ↦ Commute.all _ _) h_lift_mem
  have hg_v : MonoidHom.comp g.hom.hom v = χ := by
    ext a
    exact (DFunLike.congr_fun hg _).trans (by simp)
  have hg_i : i ≫ g = f := by
    ext c
    exact (DFunLike.congr_fun hg _).trans (by simp)
  subst hg_v hg_i
  refine ⟨⟨g⟩, rfl, ?_⟩
  rintro ⟨g'⟩ hg'
  -- `g'` agrees with `g` on `v`, because lifts of root systems are unique, and on `A`
  obtain ⟨h_roots, h_maps⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp hg')
  have h_roots_mod : (pdQuotientMk B).toMonoidHom.comp (MonoidHom.comp g'.hom.hom v) =
      (pdQuotientMk B).toMonoidHom.comp (MonoidHom.comp g.hom.hom v) :=
    congrArg ULift.down h_roots
  have hv : MonoidHom.comp g'.hom.hom v = MonoidHom.comp g.hom.hom v :=
    B.property.monoidHom_lift_bijective.injective h_roots_mod
  have hi : i ≫ g' = i ≫ g := congrArg ULift.down h_maps
  refine congrArg ULift.up (g_unique g' ?_)
  rw [← hg]
  exact algHom_ext' hv (congrArg (·.hom.hom) hi)

end CrystallineLines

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

section CrystallineClasses

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.Submodule _root_.LinearEquiv _root_.IsDiscreteValuationRing _root_.MvPolynomial _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.Module _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Module.Flat _root_.LinearMap _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.Submodule.Quotient _root_.Module.Quotient _root_.GRHReadable.New.Variety.Envelope

variable {p : ℕ} [ThePrime p]
  {S R : Type} [CommRing S] [CommRing R]
  {r : R →+* S ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V : Subfunctor X)

/-- Flat base change for the maps from an S/𝔡(S)-algebra to reductions modulo divided powers. Here
𝔡 is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and G is a commutative
S/𝔡(S)-algebra. The free abelian group on the functor B ↦ Hom(G, B/𝔡(B)), on p-torsion-free
p-complete S-algebras B, has flat base change (`New.Variety.HasFlatBaseChange`): its cohomology
commutes with tensoring by flat modules. -/
lemma HasFlatBaseChange.pdReduction_reprBy (G : CommAlg (S ⧸ pdIdeal S)) :
    HasFlatBaseChange (freeAb.obj (pdReduction (RingHom.id (S ⧸ pdIdeal S)) ⋙ reprBy G)) := by
  -- Čech descent along the cover `q : L ⟶ Hom (G, – / 𝔡)`, where a point of `L B` is a map
  -- `G ⟶ B / 𝔡` together with a lift to `B` of the image of each element of `G`.
  let ρ : CrysTest S ⥤ CommAlg (S ⧸ pdIdeal S) := pdReduction (.id (S ⧸ pdIdeal S))
  let L : CrysTest S ⥤ Type 1 := .mk
    (fun B ↦ {x : ULift (G ⟶ ρ.obj B) × (G → B) // ∀ g, (x.2 g : B ⧸ pdIdeal B) = x.1.1 g})
    fun f ↦ ↾fun x ↦ ⟨(⟨x.1.1.1 ≫ ρ.map f⟩, f.1 ∘ x.1.2), fun g ↦ congr(ρ.map f $(x.2 g))⟩
  let q : L ⟶ ρ ⋙ reprBy G := .mk fun B ↦ ↾fun x ↦ x.1.1
  -- Lifts can always be chosen, so the image of `q` is everything.
  have h_onto (B : CrysTest S) : Bijective ((Subfunctor.range q).ι.app B) := by
    refine (Equiv.subtypeUnivEquiv fun y ↦ ?_).bijective
    let lifts : G → B := fun g ↦ Quot.out (y.down.hom g)
    exact ⟨⟨(y, lifts), fun g ↦ Quot.out_eq (y.down.hom g)⟩, rfl⟩
  refine isClosedClass.freeAb_of_bijective _ h_onto fun S' T M ↦
    fun Φ ↦ HasBaseChange.devissage.allBijective_freeAb_range_of_cech q fun m ↦ ?_
  -- The `(m + 1)`-fold fibre power of `q` is represented by the envelope `E` of the polynomial
  -- ring on `m + 1` copies of `G` along the kernel of `π : X (i, g) ↦ g`.
  let π : MvPolynomial (Fin (m + 1) × G) S →+* G :=
    eval₂Hom ((algebraMap (S ⧸ pdIdeal S) G).comp (pdQuotientMk S)) Prod.snd
  have hπ : Surjective π := fun g ↦ ⟨X (0, g), by simp [π]⟩
  let E : CrysTest S := Envelope S {f | π f = 0}
  -- The kernel of `π` lands in `𝔡 E`, so `π` induces `y : G → E / 𝔡`.
  have h_ker_le : RingHom.ker π ≤
      RingHom.ker ((pdQuotientMk E).comp (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E)) :=
    fun f hf ↦ eq_zero_iff_mem.2 (algebraMap_mem_pdIdeal S _ hf)
  obtain ⟨y, hy⟩ : ∃ y : G →+* E ⧸ pdIdeal E, ∀ x : MvPolynomial (Fin (m + 1) × G) S,
      y (π x) = Ideal.Quotient.mk (pdIdeal E) (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E x) :=
    ⟨π.liftOfSurjective hπ ⟨_, h_ker_le⟩, π.liftOfSurjective_comp_apply hπ ⟨_, h_ker_le⟩⟩
  -- `y` is a map of `S / 𝔡`-algebras: on the class of `s : S` both sides are the class of `s`.
  have hy_algebraMap (c : S ⧸ pdIdeal S) :
      y (algebraMap (S ⧸ pdIdeal S) G c) = algebraMap (S ⧸ pdIdeal S) (ρ.obj E) c := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [show algebraMap (S ⧸ pdIdeal S) G (Ideal.Quotient.mk _ s) = π (C s) by simp [π], hy]
    exact congrArg (Ideal.Quotient.mk (pdIdeal E))
      (IsScalarTower.algebraMap_apply S (MvPolynomial (Fin (m + 1) × G) S) E s).symm
  let y' : G ⟶ ρ.obj E := CommAlg.homOfRingHom y hy_algebraMap
  -- The variable `X (i, g)` of the envelope lifts `y g`.
  have hy_X (i : Fin (m + 1)) (g : G) :
      Ideal.Quotient.mk (pdIdeal E) (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E (X (i, g))) =
        y g := by
    simp [← hy, π]
  -- The universal point: `y` with the lifts `g ↦ X (i, g)`.
  let z : (cech q m).obj E :=
    ⟨fun i ↦ ⟨(⟨y'⟩, fun g ↦ algebraMap (MvPolynomial _ S) E (X (i, g))), hy_X i⟩, fun _ _ ↦ rfl⟩
  -- Representable functors have base change, so it remains to see that `z` is universal.
  refine HasBaseChange.devissage.isClosedClass.freeAb_of_bijective (pointMap z)
    (fun B ↦ (bijective_iff_existsUnique _).2 fun e ↦ ?_)
        (HasBaseChange.baseChangeMap_bijective_freeAb_reprBy E)
  -- A point `e` over `B` gives `k : X (i, g) ↦` (the `i`-th lift of `g`). It sends the kernel
  -- of `π` into `𝔡 B`, because modulo `𝔡 B` it is the common map `G ⟶ B / 𝔡` composed with `π`.
  let k : MvPolynomial (Fin (m + 1) × G) S →ₐ[S] B := aeval fun (i, g) ↦ (e.val i).val.2 g
  -- All points of `e` have the same map `φ : G → B / 𝔡`, and each lift reduces to it.
  let φ : G →+* B ⧸ pdIdeal B := (e.val 0).val.1.down.hom.toRingHom
  have h_lift (i : Fin (m + 1)) (g : G) :
      Ideal.Quotient.mk (pdIdeal B) ((e.val i).val.2 g) = φ g := by
    rw [(e.val i).property g, show (e.val i).val.1 = (e.val 0).val.1 from e.property i 0]
    rfl
  have h_k_mod (f) : Ideal.Quotient.mk (pdIdeal B) (k f) = φ (π f) := by
    induction f using MvPolynomial.induction_on with
    | C s =>
      have h_commutes : φ (algebraMap (S ⧸ pdIdeal S) G (pdQuotientMk S s)) =
          algebraMap S (B ⧸ pdIdeal B) s :=
        (e.val 0).val.1.down.hom.commutes _
      simp [k, π, h_commutes]
    | add a b ha hb => simp [ha, hb]
    | mul_X a v ha => simp [k, π, ha, h_lift]
  have hk (f : MvPolynomial (Fin (m + 1) × G) S) (hf : π f = 0) : k f ∈ pdIdeal B := by
    rw [← eq_zero_iff_mem, h_k_mod, hf, map_zero]
  -- A map out of `E` is the same as a map out of the polynomial ring sending the kernel into `𝔡 B`.
  refine (Equiv.ulift.existsUnique_congr fun g ↦ ?_).2 (existsUnique_lift _ _ k hk)
  -- A map `g : E ⟶ B` sends `z` to `e` exactly when it extends `k`, since a point of `L B` is
  -- determined by its lifts: its map to `B / 𝔡` sends each element to the class of its lift.
  have h_inj : Injective fun a : L.obj B ↦ a.val.2 := by
    rintro ⟨⟨⟨φa⟩, la⟩, ha⟩ ⟨⟨⟨φb⟩, lb⟩, hb⟩ (rfl : la = lb)
    obtain rfl : φa = φb := CommAlgCat.hom_ext (AlgHom.ext fun g ↦ (ha g).symm.trans (hb g))
    rfl
  -- The `b`-lift of the `i`-th point of `g · z` is the image under `g` of the variable `X (i, b)`.
  have h_lift_pointMap (i : Fin (m + 1)) (b : G) :
      (((pointMap z).app B g).val i).val.2 b =
        g.down.hom.hom (algebraMap (MvPolynomial (Fin (m + 1) × G) S)
          (PrincipalCompletion (preEnvelope {f | π f = 0}) p) (X (i, b))) :=
    rfl
  -- Both sides say that for each `i` and `b`, `g` sends `X (i, b)` to the `b`-lift of the
  -- `i`-th point of `e`.
  refine Subtype.ext_iff.trans ?_
  simp [← h_inj.eq_iff, _root_.funext_iff, MvPolynomial.algHom_ext_iff, k, h_lift_pointMap]

/-- Flat base change for the points of V modulo divided powers. Suppose that V satisfies
`New.Variety.IsCharting` (V covers X and is built from charts étale over tori). Then the free
abelian group on D ↦ V(D/𝔡(D)), on p-torsion-free p-complete S-algebras D, has flat base change
(`New.Variety.HasFlatBaseChange`). Here D/𝔡(D) is an R-algebra through r : R → S/𝔡(S). -/
lemma hasFlatBaseChange_freeAb_pdReduction_of_isCharting (hV : IsCharting V) :
    HasFlatBaseChange (freeAb.obj (pdReduction r ⋙ V.toFunctor)) := by
  algebraize [r]
  -- It holds on each chart by `New.Variety.HasFlatBaseChange.pdReduction_reprBy`.
  obtain ⟨-, h_charts⟩ := hV
  exact h_charts _ (HasFlatBaseChange.isClosedClass.comap (restrictAlong _)) fun b _ ↦
    ((HasFlatBaseChange.isClosedClass.comap
      (restrictAlong (@pdReduction p _ S ..))).freeAb_of_bijective
      _ (pointMap_algBaseChange_unit_bijective b.coordRing) (.pdReduction_reprBy _) :)

section

variable {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C'']
  {A K : Type} [CommRing A] [CommRing K] {L : C' ⥤ C} {U : C ⥤ C'} (adj : L ⊣ U) (φ : C'' ⥤ C)
  (Θ : C ⥤ CommAlg A)

/-- For an adjunction L ⊣ U, a functor φ into the source of U and a functor Θ to A-algebras, the
map of A-modules Θ(L(U(φ c))) → Θ(φ c) induced by the counit, natural in c. -/
def counitCoeff :
    (φ ⋙ U) ⋙ (L ⋙ Θ) ⋙ asModules (𝟭 (CommAlg A)) ⟶ asModules (φ ⋙ Θ) :=
  φ.whiskerLeft (whiskerRight adj.counit (asModules Θ))

/-- Let L ⊣ U. If restriction along φ, via v : Y'' ⟶ Y ∘ U ∘ φ, is bijective on the cohomology of Y
∘ U with coefficients G ∘ Θ, then the comparison along U ∘ φ given by the counit is bijective on the
cohomology of Y with coefficients G ∘ Θ ∘ L. -/
lemma coeffCompBijective_counitCoeff (G : ModuleCat A ⥤ ModuleCat K) {Y : C' ⥤ Type 1}
    {Y'' : C'' ⥤ Type 1} (v : Y'' ⟶ (φ ⋙ U) ⋙ Y)
    (hv : (Comparison.restrict φ (moduleCoeff (asModules Θ ⋙ G))).IsBijective
      (freeAbMap (Y := U ⋙ Y) v)) :
    CoeffCompBijective (counitCoeff adj φ Θ) (freeAbMap v) G := by
  refine (isBijective_of_adj (F := moduleCoeff (asModules Θ ⋙ G)) adj).trans hv ?_
  exact freeAb.hom_ext fun _ _ ↦ rfl

end

variable [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax]
  (i : pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙
    pdReduction r)

/-- The natural map V(c) → V(D/𝔡(D)) on p-adic tests c induced by `New.Variety.testToPdReduction`
followed by i, which passes from the R-structure through O_C to the one through r, D the completion
of A_max ⊗ W(c^♭) viewed over S. -/
def toCrysPoints :
    PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor ⟶
      (crysThickening ⋙ CrysTest.restrictScalars S) ⋙ pdReduction r ⋙ V.toFunctor :=
  -- Apply `V` to `testToPdReduction`, read over `R`, followed by the comparison `i` at the ring
  -- given by `crysThickening`.
  (whiskerRight (whiskerRight testToPdReduction (restrictAlg R OC) ≫ crysThickening.whiskerLeft i)
    V.toFunctor :)

/-- Completed base change along S → A_max: the functor sending a p-torsion-free p-complete
S-algebra D to the p-adic completion of A_max ⊗_S D. As A_max is flat over S, this completion is
again p-torsion-free. -/
def crysBaseChange [Module.Flat S Amax] : CrysTest S ⥤ CrysTest Amax :=
  lift (fun B ↦ IsCompleteTorsionFree B.1) (ι _ ⋙ algBaseChange Amax ⋙ algCompletion Amax p)
    fun D ↦
      isCompleteTorsionFree_completion fun _ _ h_smul ↦
        D.property.isSMulRegular_natCast.lTensor _ (mod_cast h_smul)

/-- The map from A_max ⊗_S D to its p-adic completion (`crysBaseChange` of D), natural in the
p-torsion-free p-complete S-algebra D. -/
def toCrysBaseChange [Module.Flat S Amax] :
    ((ι _ ⋙ algBaseChange Amax) ⋙ 𝟭 (CommAlg Amax) : CrysTest S ⥤ CommAlg Amax) ⟶
      crysBaseChange ⋙ ι _ :=
  (ι _ ⋙ algBaseChange _).whiskerLeft (algCompletion.of ..)

end CrystallineClasses

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.ComparisonTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The primitive comparison theorem and finiteness of p-adic cohomology

This file concerns a proper scheme `Y` over `R` that is charted over an algebraic closure `Ω` of `ℚ`
(`New.Variety.IsCharted`). A p-adic test is a product of valuation rings over `O_C`, the integers of
`ℂ_p`, and `O^♭` is the tilt of `O_C`. The primitive comparison theorem compares the mod `p`
cohomology of `Y`, tensored with `O^♭`, with the cohomology of its points in p-adic tests with
tilted coefficients.

## Main definitions and results

* `New.Variety.finite_and_primitive_comparison`: let `Y` be proper over `R` and charted over `Ω`,
  and assume `IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))`. Then `Y_Ω` has flat base change and
  finite mod `p` cohomology, and the comparison map is bijective.
* `New.Variety.finite_padic_cohomology`: the cohomology with coefficients `ℤ_p` is finitely
  generated; hence `New.Variety.ellAdicCohom R Ω n`, which is `ℚ_p ⊗` this module, is
  finite-dimensional at `Y`.
* `New.Variety.ellAdicCohom.continuous_galoisAction`: the Galois action
  `New.Variety.ellAdicCohom.galoisAction` is continuous, tested on a vector and a linear map to
  `Q̄_p ^ N`. Modulo `p ^ k` a class is defined over finitely many elements of `Ω`, so it is fixed
  by an open subgroup.

Notions from other files:
* `New.Variety.genericTestOver`: The functor sending a p-adic test with ring R to R[1/p], a test
  over Ω with algebra structure through Ω → ℂ_p.
* `New.Variety.primitiveMap`: The natural map O^♭ ⊗ LC(Spec S[1/p], 𝔽_p) → S^♭ on p-adic tests S,
  with LC the locally constant functions; its source is `New.Variety.oFlatLocConst`.
* `New.Variety.HasFlatBaseChange` N: M ⊗ Hⁿ(N, Φ) → Hⁿ(N, M ⊗ Φ) is bijective for flat M.
* `New.Variety.testPoints`: For R → O_C, the functor sending an R-scheme X to the functor S ↦ X(S)
  of its points over R in p-adic tests.
* `New.Variety.H`: `H N F n` is Extⁿ(N, F) among functors to abelian groups; for
  `N = freeAb X = ℤ[X]` it is the cohomology Hⁿ(X, F). `testIncl ⋙ X` restricts `X` to test rings.

## Relation to the literature

Known result: Finiteness and Galois continuity of p-adic étale cohomology. The result is stated for
cohomology on test rings, not identified with étale cohomology, of proper schemes charted over an
algebraic closure of Q, with constant coefficients, where integral coefficients are the Witt vectors
of the mod p functions. Finiteness is lifted from finiteness modulo p, which comes from the
primitive comparison. Source: SGA 4, Exp. XIV (Artin), finiteness for proper morphisms; Scholze 2013
Thm 1.1; by duality, Zavyalov arXiv 2301.03821 Appl. 1.3.4.

See also `Lib.PadicComparison.HodgeTate.PeriodMap`.
-/

/-! ## The primitive comparison theorem and flat base change -/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.TensorProduct.AlgebraTensorModule _root_.AlgebraicGeometry _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.Comparison _root_.DirectSum _root_.ULift _root_.CategoryTheory.ULift _root_.CommRingCat _root_.CategoryTheory.Over

variable {p : ℕ} [ThePrime p]
  {M : ModuleCat OFlat} {R : CommRingCat}
  (Ω : Type) [Field.{0} Ω] [Algebra R Ω] [Algebra Ω ℂ_[p]]

/-- The valuative criterion in a p-adic test `c`. Its ring `c.ProdRing` is the product of a
non-empty family of valuation rings (cells) with a ring map from O_C, and
`c.GenericRing = c.ProdRing[1/p]`. Let `Y` be proper over `R`, and make `Spec c.ProdRing` and
`Spec c.GenericRing` schemes over `R` by `a : Spec c.ProdRing ⟶ Spec R` and
`b : Spec c.GenericRing ⟶ Spec R`. The map `Spec c.GenericRing → Spec c.ProdRing` is a map over `R`:
`w` says that `b` is the restriction of `a`, and `r` is the trivial map of the one-point base of
`Over`, so `w` is `Spec.map (algebraMap c.ProdRing c.GenericRing) ≫ a = b ≫ 𝟙 _`. Then restriction
`Y(c.ProdRing) → Y(c.GenericRing)` of points over `R` is bijective. -/
lemma PadicTest.bijective_generic_points {Y : Over (Spec R)} [IsProper Y.hom] (c : PadicTest)
    {a b r w} :
    Bijective
      ((uliftYoneda.{1} Y).map
        (.op (X := .mk b) (Y := .mk a)
          ⟨Spec.map (ofHom (algebraMap c.ProdRing c.GenericRing)), r, w⟩)) := by
  have hY_compact : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  -- `Y` is separated: two points agree if they do after a jointly injective family of ring maps.
  have h_sep {C : CommRingCat} {J : Type} {K : J → CommRingCat} (f : ∀ j, C ⟶ K j)
      (hf : ∀ t : C, (∀ j, f j t = 0) → t = 0) {x y : Spec C ⟶ Y.left}
      (h : ∀ j, Spec.map (f j) ≫ x = Spec.map (f j) ≫ y) : x = y :=
    up.inj ((isProperOver_pointsToBase Y.hom).ext_of_jointly_injective f hf fun j ↦
      congrArg up (h j))
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · -- Injectivity: `c.ProdRing → c.GenericRing` is itself injective.
    have h_left : x.down.left = y.down.left :=
      h_sep (fun _ : Unit ↦ ofHom (algebraMap c.ProdRing c.GenericRing))
        (fun t ht ↦ c.eq_zero_of_algebraMap_genericRing t (ht ())) fun _ ↦ congrArg (·.down.left) h
    exact down_injective (OverMorphism.ext h_left)
  -- Surjectivity. As `p ≠ 0` in the cell `c.Cell i`, the projection extends to a map `φ i` from
  -- `c.GenericRing` to the fraction field of the cell.
  let π (i : c.Index) : of c.ProdRing ⟶ of (c.Cell i) := CommRingCat.ofHom (Pi.evalRingHom c.Cell i)
  let j (i : c.Index) : of (c.Cell i) ⟶ of (FractionRing (c.Cell i)) :=
    CommRingCat.ofHom (algebraMap _ _)
  have hp (i : c.Index) : IsUnit ((π i ≫ j i).hom p) := by
    simp [π, j, -map_natCast, IsCell.p_ne_zero]
  let φ (i : c.Index) : c.GenericRing →+* FractionRing (c.Cell i) :=
    IsLocalization.Away.lift (p : c.ProdRing) (hp i)
  have sq (i : c.Index) : CommSq (Spec.map (ofHom (φ i))) (Spec.map (j i))
      (Spec.map (ofHom (algebraMap c.ProdRing c.GenericRing))) (Spec.map (π i)) :=
    ⟨by simp [← Spec.map_comp, ← ofHom_comp, φ, π, j]⟩
  -- The valuative criterion extends the point `z` over `Frac (c.Cell i)` to the cell `c.Cell i`.
  have lift (i : c.Index) : ∃ l : Spec (of (c.Cell i)) ⟶ Y.left,
      Spec.map (j i) ≫ l = Spec.map (ofHom (φ i)) ≫ z.down.left ∧
        l ≫ Y.hom = Spec.map (π i) ≫ a := by
    have h_val : ValuativeCriterion.Existence Y.hom :=
      (UniversallyClosed.eq_valuativeCriterion.le _ _ _ inferInstance).1
    -- the valuative square: the cell, its fraction field, `z` after `φ i` on top, `a` on the cell
    let S : ValuativeCommSq Y.hom :=
      { R := c.Cell i, K := FractionRing (c.Cell i)
        i₁ := Spec.map (ofHom (φ i)) ≫ z.down.left, i₂ := Spec.map (π i) ≫ a
        commSq := (sq i).horiz_comp ⟨z.down.w.trans w.symm⟩ }
    obtain ⟨⟨l⟩⟩ : S.commSq.HasLift := h_val S
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  choose l hl_left hl_right using lift
  -- `Y` is quasi-compact, so the points `l i` come from a point `x` in the product `c.ProdRing`.
  -- The first argument of `pointsPi_surjective` is explicit: with `_` the search for `IsLocalRing`
  -- times out.
  obtain ⟨x, hx⟩ := pointsPi_surjective (of <| c.Cell ·) Y.left l
  have hx_eq (i : c.Index) : Spec.map (π i) ≫ x = l i := congrFun hx i
  have hx_over : x ≫ Y.hom = a := by
    -- both sides are determined by their restrictions to the cells, where `hl_right` holds
    refine pointsPi_injective _ _ (funext fun i ↦ ?_)
    show Spec.map (π i) ≫ x ≫ Y.hom = Spec.map (π i) ≫ a
    rw [← Category.assoc, hx_eq, hl_right]
  -- The restriction of `x` to `c.GenericRing` and `z` agree after each `φ i`.
  refine ⟨⟨homMk x hx_over⟩,
    down_injective (OverMorphism.ext (h_sep (fun i ↦ ofHom (φ i)) (fun t ht ↦ ?_) fun i ↦ ?_))⟩
  · -- The `φ i` are jointly injective: up to a unit, `t` comes from some `r : c.ProdRing`.
    obtain ⟨r, u, rfl⟩ := exists_associated_localization t
    have hr : r = 0 := by simp_all [φ, π, j, funext_iff, (u.isUnit.map _).ne_zero]
    simp [hr]
  · -- after `Spec (φ i)`, the restriction of `x` to `c.GenericRing` is `x` on the cell, that is
    -- `l i`, which extends `z`
    show Spec.map (ofHom (φ i)) ≫ Spec.map (ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ x =
      Spec.map (ofHom (φ i)) ≫ z.down.left
    rw [(sq i).w_assoc, hx_eq, hl_left]

set_option backward.isDefEq.respectTransparency false

end New.Variety

/-! ## Finite generation of p-adic cohomology and continuity of the Galois action -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.CrystallineFrobenius
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystallinity of p-adic cohomology of charted proper schemes and Frobenius congruences

The `p`-adic cohomology `New.Variety.ellAdicCohom` of a proper scheme `Y` is crystalline when `Y` is
charted (`New.Variety.IsCharted`) over a noetherian ring `R` that maps into the valuation ring of a
`p`-adic place of `Ω`, and over `Ω`. A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between
maps of proper schemes (`New.Variety.CongruenceRelation`) gives the same relation between the
operators on `New.Period.Bmax ⊗ Vⁿ(Y)`.

## Overview of this theory

Let `R` be a commutative ring and `Ω` a fixed algebraic closure of `ℚ` that is an `R`-algebra. Call
a scheme charted over a ring if it is built from charts étale over tori (`New.Variety.IsCharted`).
Let `Vⁿ(Y)` be `New.Variety.ellAdicCohom` for `ℓ = p`, that is, `ℚ_p ⊗ Hⁿ(Y_Ω, ℤ_p)`. A place above
`p` is given by a valuation ring `A` of `Ω` containing the image of `R`.

* `New.Variety.finite_and_primitive_comparison`: let `Y` be proper over `R` and charted over an
  algebraically closed field `Ω` mapping to `ℂ_p`. Let `M` be a module over the tilt `O♭` of
  `O_{ℂ_p}`, with `B ↦ B ⊗ M` acyclic along tilting at perfect `O♭`-algebras. Then the cohomology of
  `Y_Ω` commutes with flat extension of coefficients, and each `Hⁿ(Y_Ω, 𝔽_p)` is finite. If also `R`
  maps compatibly to `O_{ℂ_p}`, the cohomology of `Y_Ω` with coefficients (locally constant `O♭`)
  `⊗ M` maps bijectively to that of `S ↦ Y(S)`. Here `S` runs over the `p`-adic test rings
  (`New.Variety.PadicTest`), with coefficients `S♭ ⊗ M`.
* `New.Variety.exists_period_map`: let `R` map to `O_{ℂ_p}` compatibly with an embedding `Ω → ℚ̄_p`.
  Let `S` be a `p`-torsion-free, `p`-adically complete `A_inf`-algebra and `K` a flat `S`-algebra
  over `ℚ_p`, as in `IsPeriodRingPair`. There are `K`-linear maps from `K ⊗ Vⁿ(Y)` to `Hⁿ` of
  `T ↦ Y(T)` on test rings `T`, with coefficients built from `K` and `W(T♭)`. These maps are natural
  and Galois-compatible. They are bijective when `Y` is proper and charted over `Ω`.
* `New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel`: let `R` be noetherian, `K` a field,
  and `Y` proper and charted over `R` and over `Ω`. Then the decomposition group of `A` over `K`
  acts crystallinely on `Vⁿ(Y)`. Let `W` be proper and charted over `Ω`, with maps `uᵢ : W ⟶ Y`.
  Suppose that `∑ mᵢ [Frob^{aᵢ}(uᵢ x)] = 0` at the field-valued points `x` of the special fibre of
  `W`. Suppose also that each `γᵢ` in the decomposition group acts on the residue field as
  `x ↦ x ^ (1/p^aᵢ)`. Then `∑ mᵢ uᵢ^* ∘ linearFrob(γᵢ, aᵢ) = 0` on `Bmax ⊗ Vⁿ(Y)`.
* `New.Variety.exists_hasHodgeTateWeight`: let `Y` be proper, smooth of relative dimension `d` and
  charted over `Ω`. Let `E` be a field between `R` and `Ω`, and let `E → k → ℚ̄_p` be compatible,
  with a section `ε` of `k → ℚ̄_p`. Fix `h`, a proper `W`, and a class `x` in degree-`q` Hodge
  cohomology of `Y` over `E`. Then there are `v` in `ℂ_p ⊗ V^(q+h)(Y)` and an `ε`-semilinear map `Θ`
  with two properties. First, `v` has Hodge–Tate weight `h` for the decomposition group over `E`.
  Second, `hodgeTateMap h (u^* x) = Θ(u^* v)` for every `u : W ⟶ Y`.

These replace the primitive, crystalline and Hodge–Tate comparison theorems (Faltings, Scholze,
Bhatt–Morrow–Scholze) as used in `Lib.Shimura.Eigenspace`. There is no integral form, no Hodge–Tate
decomposition, and no identification with étale or crystalline cohomology.

`Descent` defines the test rings and proves acyclicity for almost coefficients. `Duality` on powers
of `ℙ¹`, with `Lib.Cohomology.SmoothBaseChange`, extends the comparison from a point to `Y`.
`Primitive` deduces the first result and lifts it to periods by `Completion`; the map is in
`HodgeTate.PeriodMap`. `Crystalline` uses `ToricTower` (roots of one unit at a time) for the
crystalline statement, and `CrystallineFrobenius` treats Frobenius. `HodgeTate` builds the
Hodge–Tate map.

## Main definitions and results

* `New.Variety.exists_cancels_frobPow_locally`: if p divides a power of z and a fixed power of z
  divides the image of 𝔴, then near each maximal ideal of a test the relation holds modulo z.

Notions from other files:
* `New.Variety.Cancels`: the integers m_i add up to zero on every fibre of a family v_i, that is, Σ
  m_i [v_i] = 0 in the free abelian group on the v_i.
* `New.Variety.CongruenceRelation`: Σ m_i [F_i u_i(x)] = 0 (`New.Variety.Cancels`) for every point x
  of W in a field of characteristic p that kills 𝔴, where F_i is the a_i-th iterate of Frobenius.
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, not Fontaine's B_cris), over
  which crystalline representations are defined.
* `New.Period.linearFrob`: β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m
  j(s) ⊗ ρ(s) on D_pcris(T), if one exists (arbitrary otherwise).

## Relation to the literature

Known result: Congruence relation for the crystalline Frobenius. In the literature, characteristic
polynomials are compared through cycle classes. Here a relation among Frobenius twists of maps,
given on points of the special fibre, is carried directly to a relation among operators on
crystalline invariants. Source: Scholl, Motives for modular forms, 1990, Invent. Math. 100, §4.2.3,
through Katz–Messing, Some consequences of the Riemann hypothesis for varieties over finite fields,
1974, Invent. Math. 23, Thm 2(2); for the ramified base, Berthelot–Ogus, F-isocrystals and de Rham
cohomology I, 1983, Invent. Math. 72.
-/

/-!
## A Frobenius relation on p-adic tests modulo an element of O_C

A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between maps u_i : W → Y of proper R-schemes,
known at points x in fields that kill an ideal 𝔴 (`New.Variety.CongruenceRelation`), is carried over
to points with values in p-adic tests (`New.Variety.PadicTest`), modulo an element z of O_C.
-/

/-!
## Crystallinity and the Frobenius congruence relation

The period map of `New.Variety.exists_period_map` identifies `Bmax ⊗ Vⁿ(Y)` with cohomology on
`p`-adic tests. The classes that come from points over the period ring modulo its ideal
`New.Variety.pdIdeal` span it (`New.Variety.span_range_crysComparison_pull_eq_top`). On such classes
an operator is determined by how it moves those points. The trivial relation `[y] - [y] = 0` gives
Galois invariance.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Fact _root_.CharP _root_.GRHReadable.New.Variety.Comparison _root_.Algebra.TensorProduct _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.PadicTest _root_.ModuleCat.Algebra _root_.MulSemiringAction _root_.GRHReadable.Function _root_.Function _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.Set _root_.Set

/-- Let `k` be a perfect domain of characteristic `p` and `πk : R →+* k`. The ring map
`R → W(k) ⧸ pdIdeal W(k)` that sends `z` to the class of the Teichmüller lift of `πk z`. -/
noncomputable def teichReduction {p : ℕ} [ThePrime p] {R k : Type} [CommRing R]
    [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k) :
    R →+* WittVector p k ⧸ pdIdeal (WittVector p k) :=
  (constantCoeff.liftOfRightInverse (teichmuller p) .refl
    ⟨pdQuotientMk _, by simp [IsCompleteTorsionFree.p_mem_pdIdeal,
      isReductionMod_constantCoeff_and_isCompleteTorsionFree k]⟩).comp πk

/-- The coefficients `Bmax ⊗ A` of the period maps on `p`-adic tests, where `A` is the completion of
`Amax ⊗ W(c♭)` at the test `c`. -/
noncomputable abbrev periodCoeff {p : ℕ} [ThePrime p] [CrysPeriodAlgebra] :
    AbFunctor PadicTest := moduleCoeff (asModules (tilt ⋙ periodAlg Amax) ⋙ tensorWith Bmax Bmax)

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta objects of PEL moduli problems, their pull-backs, and rigidity over local rings

The moduli problem for a PEL datum `D : New.PEL E` is studied through one family `New.ThetaFamily`.
An object is rigid if it satisfies a constancy and spanning condition over Noetherian local rings.
Over a local Noetherian ring, rigidity yields a criterion for points in the kernel of the
polarisation to vanish. It also yields the identification of objects related by compatible
homomorphisms.

## Main definitions and results

* `New.ThetaFamily`: an abelian scheme with `𝓞 E`-action, theta coordinates and level points.
* `New.ThetaObject`: a point of the base; its abelian scheme, bundle and level points are
  pull-backs.
* `New.ThetaObject.FullLevelStructure`, `New.ThetaObject.FullLevelStructure.exists_pullback`:
  trivialisations of all torsion, and their pull-back along a local homomorphism to `ℂ`.
* `New.ThetaObject.HasSpanningCoords`: constant functions and spanning coordinates on every
  pull-back to a Noetherian local ring; such an object is called rigid.
* `New.ThetaObject.HasSpanningCoords.eq_zero_of_pairing_eq_zero`: a criterion, in characteristic
  `l`, for a point in the kernel of the polarisation to be zero.
* `New.ThetaObject.HasSpanningCoords.eq_and_comp_toFamily_eq_of_hom`: for two objects with the same
  map `𝓞 E → B`, a homomorphism that respects the action, the pairing and the level points
  identifies them.

Notions from other files:
* `New.PEL.levelTorsion`: the level module: the O_E-submodule of (𝔸_f / Ô)^rank of elements killed
  by the level 𝔑.
* `New.Pic.pairing`: for c in Pic A and T-points x, y of A, the class
  ⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in Pic T.
* `New.Variety.IsSectionLift`: a map H⁰(L) → H⁰(L') that is pull-back along f followed by some
  isomorphism f^*L ≅ L'; `New.Variety.IsTranslationLift` is the case of a translation, L' = L.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily`,
`Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and `Lib.Shimura.IntegralModel.UniversalFamily`
for sources.
-/

noncomputable section

/-! ## Theta objects of a family and their pull-backs along base morphisms -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.NumberField _root_.GRHReadable.New.Variety _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.CategoryTheory.Over.OverMorphism _root_.GRHReadable.Matrix _root_.Matrix _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.Pic

/-! ### Objects and their data -/

namespace ThetaObject

/-! ### Pull-backs of objects -/

/-! ### Objects over a ring: full structures and logarithms on infinitesimal points -/

end ThetaObject

end New

/-! ## Rigid objects; the theta structure of an object over a local ring -/

namespace New.ThetaObject

open _root_.AlgebraicGeometry _root_.GRHReadable.New.Variety

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R] (x : ThetaObject X (Spec ⟨R⟩))

/-- The constants of the theta structure of an object `x` over a local ring: the family of
characters `c s` chosen by the field `theta_law` of the family for `x`. -/
noncomputable def thetaConstants [IsLocalRing R] : D.dualTorsion → AddChar D.dualTorsion R :=
  (X.theta_law x x.isGroupBaseChange).choose

end New.ThetaObject

/-!
## Consequences of rigidity: the polarisation kernel and compatible maps

Two consequences of rigidity for objects of a family `New.ThetaFamily` of abelian schemes embedded
by theta coordinates, over a local noetherian ring.

For a class `c`, `c.atPoint y` is `y^* c`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.OnePrime
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Norms, logarithms and first-order deformations of the norm

The algebra behind the family of operators at the auxiliary places. A finite group maps to a ring
`R`, and a congruence `a ≡ b` is an equality `σ a = σ b` after a ring map `σ`. The file treats the
norm `Nm` (the sum of the group elements), the coefficients of a product of first-order deformations
`Nm j + α j ∂ j` of the norms `Nm j` of the factors of a product group (the `α j` are variables
and `∂ j ∈ R`), the first entry on the stabiliser of a line in `GL_N`, and logarithms, that is,
norms weighted by a homomorphism to `ℤ/m`.

## Main definitions and results

* `New.Patching.familyCoeff`, `New.Patching.exists_empty_eq_sum_and_insert_eq_mul`: the coefficients
  of `∏ (Nm j + α j ∂ j)` and their properties.
* `New.Patching.map_top_coeff_mul_C_sub_X_mul_C_eq_zero`,
  `New.Patching.exists_map_pow_mul_family_eq_mul_norm`: this product times any multiple of
  `t - α j r` has top coefficient `≡ 0` when `Nm j t = 0` and `∂ j t ≡ Nm j r`, and suitable
  multiples of the coefficients factor through the norm.
* `New.Patching.transfer_firstEntry`: over a finite field, the transfer to `GL_N` of the first entry
  on the stabiliser of a line is the determinant.
* `New.Patching.map_cosetNorm_mul_weightedSum_mul_cosetNormInv`,
  `New.Patching.map_sub_one_mul_weightedSum_valMinAbs`,
  `New.Patching.exists_map_valMinAbs_mul_sub_one`: three congruences for logarithms.
* `New.Patching.map_valMinAbs_eq_zero_of_shift`: a map on weights that kills all differences
  `f (· - k) - f` kills the logarithm modulo `m / (2 k)`.
* `New.Patching.cosetDerivative`, `New.Patching.exists_map_nsmul_mul_sub_one_eq_sum_mul`: the
  operator `∂` built from a logarithm on a subgroup; `n ∂ (g - 1)` is congruent to a multiple of the
  norm.

Notions from other files:
* `New.LocField w`, `New.LocInt w`, `New.ResField w`: for a finite place `w` of a number field, the
  completion `E_w`, its ring of integers `O_w` and its residue field, which has `w.q` elements.
* `New.localIntGL n w`: the subgroup `GL_n(O_w)` of `GL_n(E_w)`.
-/

/-!
## Congruences, norms and the family
-/

/-!
## The first entry on the stabiliser of a line

The transfer of the first entry over a finite field; then the first entry and the determinant of
the reduction of an integral matrix, and the logarithm on the residue units.
-/

section LineStabiliserLog

open _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.SpecialLinearGroup _root_.Matrix.SpecialLinearGroup

namespace New.Patching

section FiniteField

variable (F : Type) [Field F] (N : ℕ) [NeZero N]

/-- The stabiliser in `GL_N(F)` of the line of the first basis vector. -/
def residueLineStabilizer : Subgroup (GL (Fin N) F) := parabolic fun i : Fin N ↦ min 1 i.val

end FiniteField

end New.Patching

end LineStabiliserLog

/-!
## Logarithms
-/
end GRHReadable
end


