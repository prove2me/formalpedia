-- Prove2me | Definitions.hex_1e.hex_53.Def_GRHReadableT085
-- name    : GRHReadableT085
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:27:51.074616+00:00
-- url     : https://prove2.me/theorems/1e53bb30-be8e-577f-ba79-4879c2895bcc
-- title:
--   Definitions bundle GRHReadableT085 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 27 declarations of that development: 1 definition and 26 theorems. The definitions and types are `GRHReadable.New.Variety.ComparedTheory.rootPairsToProdLine`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.FibreIntegral`, `Lib.Cohomology.ProjectiveLine.ConstantLineFormula`, `Lib.Cohomology.ProjectiveLine.TiltedLineFormula`, `Lib.Cohomology.SmoothBaseChange`, `Lib.Cohomology.TorsionTheories`, `Lib.General.Algebra.PerfectAlgebras`, `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.Descent.AlmostDescent`, `Lib.PadicComparison.Duality.GoodPairs`, `Lib.PadicComparison.Primitive.ComparisonTheorem`, `Lib.PadicComparison.Primitive.Periods`.
--
--   **Imports.** It imports the bundles `GRHReadableT065`, `GRHReadableT068`, `GRHReadableT069` and `GRHReadableT070` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT101`, `GRHReadableT102`, `GRHReadableT103` and `GRHReadableT106`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_20.hex_53.Def_GRHReadableT068
import Definitions.hex_92.hex_46.Def_GRHReadableT069
import Definitions.hex_e7.hex_63.Def_GRHReadableT070

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.FibreIntegral
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.TestFunction end GRHReadable.New.TestFunction
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`IsSlice`): the map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the sense of
`IsSlice.eventually_exists_conj_mem`, and its fibres are the orbits of a closed subgroup `H` of `Γ`.
The file proves two steps of the descent of invariant distributions from `C` to `X`.

* Step 1, images. Integration over the fibres takes a test function `Ψ` on `Γ × G` to a test
  function on `C`. A test function on `G` that extends it is an image of `Ψ` (`IsImage`), and one
  exists (`IsSlice.exists_isImage`).
* Step 2, Haar measure. An invariant distribution on `C` kills the image of `Ψ` as soon as the
  integrals of `Ψ (·, y)` over `Γ` vanish for all `y ∈ X`
  (`IsInvariantDistribution.eq_zero_of_isImage`).

Functions on `Γ × X` and on `C` are handled as restrictions of test functions on `Γ × G` and on `G`.

Notions from other files:
* `TestFunction G`: the locally constant functions of compact support from `G` to `ℂ`.
* `TestFunction.translate (a, b) f`: the test function `x ↦ f (a⁻¹ * x * b)`.
* `compactMean ρ L x`: the mean of the orbit of the vector `x` under a compact subgroup `L`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

open _root_.GRHReadable.Set _root_.Set _root_.Topology _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

lemma TestFunction.hasCompactSupport (f : TestFunction Y) : HasCompactSupport f.1 :=
  f.2.2.1

end Space

/-! ### Invariant distributions -/
open _root_.GRHReadable.New.TestFunction

/-! ### Uniqueness of Haar measure, with a parameter (for Step 2) -/

/-! ### Step 1: slices and images -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tensoring degree-two classes; cohomology theories with ℓ-torsion coefficients

The file works in categories of functors to abelian groups. First, a class in `Ext² (N, K)` between
functors with flat values is restricted along any functor and tensored with any abelian-group-valued
functor, compatibly (`New.Variety.exists_isTensorClass`). Then the cohomology of a space over `X` is
computed on the category of elements of `X`. Last, the file treats cohomology theories with
`ℓ`-torsion coefficients on categories over the test rings, families of ideals, and the theory of
locally constant functions.

## Main definitions and results

* `New.Variety.IsTensorClass`, `New.Variety.exists_isTensorClass`: a family of classes that extends
  `S ⊗ ξ` from functors `S` with flat values to all functors, and its existence.
* `New.Variety.hasUniversalPoints_elements`,
  `New.Variety.isBijective_relFreeAb_tautologicalSection`, `New.Variety.sliceEquiv`: cohomology of a
  space over `X` is computed on the category of elements of `X` (`New.Variety.elementsProj`).
* `New.Variety.InvertsPrime`, `New.Variety.TestOver`: a local absolutely integrally closed ring `A`
  in which `ℓ` is invertible, and the category of test rings over `A`.
* `New.Variety.TorsionCoeff`, `New.Variety.Theory`: coefficients with Zariski descent, and theories,
  where classes also extend from closed loci. `New.Variety.Theory.locallyConstant` is the theory of
  locally constant functions.
* `New.Variety.IdealFamily`, `New.Variety.Theory.onZeros`: a compatible family of ideals, and the
  coefficient that sees only the locus where it is zero.
* `New.Variety.IdealFamily.isCohomEquiv_constToZeros`,
  `New.Variety.TorsionCoeff.pullbackAlong_oneLocConst_surjective`: the map from `ℤ/ℓ` relative to
  the locus where the ideal is the unit ideal to the locally constant functions on the zero locus is
  an equivalence for coefficients with Zariski descent, provided the locally constant functions
  along `g` underlie a theory `Θ`; hence every class on the constant functor `ℤ` with coefficients
  in a `TorsionCoeff g` (killed by `ℓ`, with Zariski descent) comes from one on the locally constant
  functions to `ℤ/ℓ`.

Notions from other files:
* `New.Variety.HasFlatValues F`: every value of `F` is a flat `ℤ`-module.
* `New.Variety.restrictAlong φ`, `New.Variety.freeAb`: the functor `N ↦ N ∘ φ`, and the functor
  sending a set-valued functor `Y` to `ℤ[Y]`, the free abelian group on `Y(A)` at each `A`.
* `New.Variety.relFreeAb U`, `New.Variety.abCoker α`: the functor `ℤ[V]/ℤ[U]` for `U ⊆ V`, whose Ext
  groups are the relative cohomology of `(V, U)`; the cokernel of `α`, formed objectwise.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.Comparison`: a functor φ : C' → C with a map F∘φ → F'; it `IsBijective` along α :
  N' → N∘φ if Ext^n(N, F) → Ext^n(N', F') is bijective for all n. `HasUniversalPoints u`, a
  sufficient condition: the fibres of u over points are representable, with the same coefficients.
* `New.Variety.IsCohomDense`, `New.Variety.HasZariskiDescent`: `U ⊆ Y` is dense for `F` if, for
  every point `h_A → Y`, the inclusion of the preimage of `U` induces bijections on Ext with
  coefficients `F`; `F` has Zariski descent if every `U` that contains `Y` near each maximal ideal
  (`New.Variety.IsZariskiLocallyTop`) is dense for `F`.

## Relation to the literature

Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as Ext.
Only the formal set-up is given, for Ext on test rings. It consists of ℓ-torsion coefficient
theories with closed supports cut out by families of ideals, and a degree-two class between flat
functors tensored with every functor. No Chern class, Künneth formula, Gysin map or Poincaré duality
is stated here. Source: for the setting, Milne, Étale Cohomology, Ch. VI.

See also `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.Duality.GoodPairs`.
-/

noncomputable section

namespace New.Variety

/-!
## Tensoring a degree 2 class between flat functors with every functor

A class `ξ` in `Ext² (N, K)` between functors with flat values is written as a product of two
extension classes of short exact sequences that stay exact after tensoring, and a map.

Conventions: `New.Variety.AbFunctor` is the category of covariant functors to abelian groups,
`New.Variety.H` is `Ext` in it, `New.Variety.TotalH` the sum over all degrees with the Yoneda
product `New.Variety.TotalH.comp`, and `New.Variety.abTensor` the pointwise tensor product.
-/

/-! ## Slices, torsion coefficients, families of ideals and theories -/

section Theories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.QuotientAddGroup _root_.AddCommGrpCat _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.CategoryOfElements _root_.GRHReadable.Ideal _root_.Ideal _root_.CommAlgCat _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.Subtype

export CartesianMonoidalCategory (toUnit)

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type 1} [Category C] [Category C']
  {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1} (φ : C' ⥤ C) {F' N' : AbFunctor C'}
  {c : Comparison F F'}

/-! ### A sieve cut out by a map to an acyclic object -/

/-! ### Slices: the category of elements of a set-valued functor -/

/-! ### Total cohomology over a slice -/

/-! ### Tests over a ring, coefficients, families of ideals, theories -/

variable {A : Type} [CommRing A] {ℓ : ℕ} [InvertsPrime A ℓ] (g : C ⥤ TestOver A)
  (ι : C ⥤ CommRingCat.{0})

variable {g : C ⥤ TestOver A} {ι : C ⥤ CommRingCat.{0}} (I : IdealFamily ι)

/-! ### The theory of locally constant functions -/

variable (Θ : Theory g) (I : IdealFamily (ringOf g)) (M : TorsionCoeff g)

variable [NeZero ℓ] [HasFlatValues N]

/-- For a coefficient `M` along `g` (`M.functor` is `ℓ`-torsion with Zariski descent, `ℓ ≠ 0`), let
L(c) be the group of locally constant functions Spec g(c) → ℤ/ℓ, and let `oneLocConst : ℤ → L` send
the generator to the constant function 1. Then pull-back along `oneLocConst`, from total Ext(L,
M.functor) to total Ext(ℤ, M.functor), is surjective. -/
lemma TorsionCoeff.pullbackAlong_oneLocConst_surjective :
    Surjective (pullbackAlong (G := M.functor) (oneLocConst (g := g))) := by
  -- Take the zero family of ideals `I`, and write `R` for `relFreeAb I.topLocus` and `L` for
  -- `locConstAlong _`. Then `oneLocConst` followed by the quotient `L → I.zerosCoeff L` is the
  -- composite `ℤ → R → R / ℓ → I.zerosCoeff L`, and pull-back along each of these three maps is
  -- onto.
  let I : IdealFamily (ringOf (𝟭 (TestOver A))) := IdealFamily.mk ⊥ (by simp)
  -- Where the zero ideal is everything there is no maximal ideal: the empty subfunctor is dense.
  have h_dense : IsCohomDense M.functor (⊥ : Subfunctor (I.whisker g).topLocus.toFunctor) := by
    refine M.zariski_descent fun c y m hm ↦ ?_
    -- `y` says that the zero ideal of the ring at `c` is the unit ideal
    exact (hm.ne_top (eq_top_mono bot_le y.property)).elim
  -- so the cohomology of the locus where `I` is the unit ideal is that of the empty functor, zero
  have h_acyclic (n : ℕ) (x : H (freeAb.obj (I.whisker g).topLocus.toFunctor) M.functor n) :
    x = 0 :=
    (h_dense.isCohomEquiv n).injective
      ((H.subsingleton_of_id_eq_zero (freeAb.hom_ext nofun) M.functor n).allEq _ _)
  obtain ⟨w, h_short⟩ := relFreeAb.shortExact (I.whisker g).topLocus
  -- the ascription elaborates the term first and only then matches it with the stated type
  have h_rel : IsCohomEquiv M.functor (relFreeAb.π (I.whisker g).topLocus) :=
    (isCohomEquiv_quotient_of_acyclic h_short h_acyclic :)
  have h_j : IsCohomEquiv M.functor (g.whiskerLeft I.constToZeros) :=
    I.isCohomEquiv_constToZeros g .locallyConstant rfl M.zariski_descent
  refine ((h_rel.bijective_pullbackAlong.surjective.comp M.pullbackAlong_abCoker_pi_surjective).comp
      h_j.bijective_pullbackAlong.surjective).forall.2
    fun y ↦ ⟨pullbackAlong (g.whiskerLeft (I.toZerosCoeff _)) y, ?_⟩
  -- each side is one pull-back, and the two composite maps are the same by definition of
  -- `IdealFamily.constToZeros`
  exact (pullbackAlong_pullbackAlong ..).trans
    (.symm ((pullbackAlong_pullbackAlong ..).trans (pullbackAlong_pullbackAlong ..)))

end Theories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

open _root_.LaurentPolynomial hiding C

/-! ### Algebras over a ring with p = 0: colimits and perfection -/

/-! ### Tensor products and blow-up charts -/

/-- The two charts of the blow-up of (f, g), perfected. For S perfect with p = 0 and f, g in a
perfect S-algebra B there are perfect S-algebras B₁, B₂ under B, and B₀, such that (a) g ∣ f in
B₁ and f ∣ g in B₂; (b) B → B₁ × B₂ → B₀ → 0 is an exact sequence of S-modules; (c) the first
map is injective after tensoring over S with any perfect S-algebra. -/
lemma exists_perfect_blowup_charts (hp : (p : S) = 0) [PerfectRing S p] (B : PerfectAlg S)
    (f g : B.obj) :
    ∃ (B₁ B₂ B₀ : PerfectAlg S) (i₁ : B.obj →ₐ[S] B₁.obj) (i₂ : B.obj →ₐ[S] B₂.obj)
        (j : (B₁.obj × B₂.obj) →ₗ[S] B₀.obj),
      i₁ g ∣ i₁ f ∧ i₂ f ∣ i₂ g ∧
      Surjective j ∧ Exact (i₁.prod i₂) j ∧
      ∀ D : PerfectAlg S, Injective ((i₁.prod i₂).toLinearMap.rTensor D.obj) := by
  -- The charts are the perfections `B₁` of `B[X] / (f - g X)`, `B₂` of `B[X] / (g - f X)` and `B₀`
  -- of `B[T, T⁻¹] / (f - g T)`, with `j₁ : X ↦ T`, `j₂ : X ↦ T⁻¹` and `j (y, z) = j₁ y - j₂ z`.
  obtain ⟨B₁, E₁, lift₁, -, rel₁, root₁⟩ := exists_perfection_quotient hp _ (C f - C g * X)
  obtain ⟨B₂, E₂, lift₂, -, rel₂, root₂⟩ := exists_perfection_quotient hp _ (C g - C f * X)
  obtain ⟨B₀, E₀, -, ker₀, rel₀, root₀⟩ := exists_perfection_quotient hp _ (C f - C g * X).toLaurent
  obtain ⟨j₁, j₂, hj₁, hj₂⟩ := exists_blowup_gluing_maps f g E₁ E₂ E₀ rel₀ lift₁ lift₂
  let i₁ : B.obj →ₐ[S] B₁.obj := E₁.comp CAlgHom
  let i₂ : B.obj →ₐ[S] B₂.obj := E₂.comp CAlgHom
  let j : (B₁.obj × B₂.obj) →ₗ[S] B₀.obj := j₁.toLinearMap.coprod (-j₂.toLinearMap)
  refine ⟨B₁, B₂, B₀, i₁, i₂, j, ?_, ?_,
    surjective_blowup_difference hp E₁ E₂ E₀ j₁ j₂ hj₁ hj₂ root₀,
    fun ⟨y, z⟩ ↦ ⟨fun hyz ↦ ?_, fun ⟨r, hr⟩ ↦ by simp [← hr, j, i₁, i₂, hj₁, hj₂]⟩,
    injective_rTensor_of_field_maps_factor hp B (i₁.prod i₂)
      (exists_factor_through_blowup_charts hp f g E₁ E₂ lift₁ lift₂)⟩
  · exact ⟨E₁ X, by simpa [i₁, sub_eq_zero] using rel₁⟩
  · exact ⟨E₂ X, by simpa [i₂, sub_eq_zero] using rel₂⟩
  · have h_glue : j₁ y = j₂ z := by simpa [j, add_neg_eq_zero] using hyz
    obtain ⟨r, hy, hz⟩ :=
      exists_eq_of_blowup_glue_eq f g E₁ E₂ E₀ j₁ j₂ hj₁ hj₂ rel₁ rel₂ root₁ root₂ ker₀ h_glue
    exact ⟨r, Prod.ext hy hz⟩

end PerfectAlgebras

/-! ## Étale algebras over quotients and over perfect rings -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.AlmostDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAdditiveModuleCatAddCommGrpCatModuleCoeff _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCoeffActionPadicTestGenericCoeff _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HasBaseChange end GRHReadable.New.Variety.HasBaseChange
namespace GRHReadable.New.Variety.IsCohomEquiv end GRHReadable.New.Variety.IsCohomEquiv
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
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
/-- Let S be an O^♭-algebra, φ: b → d a map of perfect S-algebras, and Q the functor
D ↦ ℤ[Hom(b,D)]/ℤ[maps factoring through φ] (`New.Variety.relFreeAbOfHom φ`). Let Φ be a functor
from perfect S-algebras to S-modules, and V → A a map of S-algebras with A flat over V. If x in
H^n(Q, V ⊗_S Φ) maps to zero in H^n(Q, A ⊗_S Φ) under the map induced by V → A (`tensorPush`), then
1 ⊗ x = 0 in A ⊗_V H^n(Q, V ⊗_S Φ). -/
lemma one_tmul_eq_zero_of_tensorPush {Φ : PerfectAlg S ⥤ ModuleCat S} [Algebra S V] [Algebra V A]
    [Algebra S A] [IsScalarTower S V A] [Flat V A]
    (x : H (relFreeAbOfHom φ) (moduleCoeff (Φ ⋙ tensorWith V V)) n)
    (hx : tensorPush (algHom S V A).toLinearMap x = 0) :
    (1 : A) ⊗ₜ[V] x = 0 := by
  -- The maps `A ⊗_V H^n(K, F) → H^n(K, A ⊗_V F)` are bijective for the representable fibre
  -- powers of `φ`, so, as `A` is flat, by Čech descent for the image of `φ`, and then for the
  -- quotient by the five lemma.
  have h_cech (m : ℕ) : AllBijective fun n ↦
      baseChangeMap A A (freeAb (cech (reprMap φ) m)) (Φ ⋙ tensorWith V V) n := by
    obtain ⟨D, z_D, hD⟩ := exists_repr_cech φ m
    exact devissage.isClosedClass.freeAb_of_bijective _ hD (baseChangeMap_bijective_freeAb_reprBy D)
  have h_rel : AllBijective fun n ↦ baseChangeMap A A (relFreeAbOfHom φ) (Φ ⋙ tensorWith V V) n :=
    -- the five lemma for `0 → ℤ[im h_d] → ℤ[h_b] → Q → 0`
    (devissage.isClosedClass.right _ (relFreeAb.shortExact _).2
      (devissage.allBijective_freeAb_range_of_cech _ h_cech)).mp
        (baseChangeMap_bijective_freeAb_reprBy b)
  -- The image of `1 ⊗ x` is the push-forward of `x` along `V ⊗ Φ → A ⊗ Φ ≅ A ⊗ (V ⊗ Φ)`.
  let r (D : PerfectAlg S) := (cancelBaseChange S V V A (Φ.obj D)).symm.toLinearMap
  let ρ : Φ ⋙ tensorWith V A ⟶ Φ ⋙ tensorWith V V ⋙ tensorWith V A :=
    { app D := ↟(r D)
      naturality := by
        delta tensorWith
        aesop }
  have h_factor (D : PerfectAlg S) :
      mk V A (V ⊗[S] Φ.obj D) 1 = r D ∘ₗ rTensor _ _ (Algebra.linearMap V A) := by
    ext
    simp [r]
  -- On coefficients, `y ↦ 1 ⊗ y` is the map induced by `V → A`, followed by `ρ`. The coefficients
  -- over `S` and over `V` are the same abelian groups but not the same module functors, so this
  -- equation of coefficient maps is proved inside the `congr` term.
  have h_push : baseChangeMap A A _ (Φ ⋙ tensorWith V V) n (1 ⊗ₜ x) =
      push _ (coeffMap ρ) n (tensorPush (algHom S V A).toLinearMap x) :=
    congr(x.push _ $(by
      ext D ⟨y⟩
      congrm ⟨$(h_factor D) y⟩) n).trans (push_comp ..)
  rw [hx] at h_push
  exact (map_eq_zero_iff _ (h_rel n).injective).mp (h_push.trans (map_zero _))

variable {N} {z : H (relFreeAbOfHom φ) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith S a.obj)) n}

/-! ### Reduction to valuation rings -/

/-- Let z be a class in H^n(Q, D ↦ a ⊗_S D ⊗ N ⊗ 𝔪), Q = `New.Variety.relFreeAbOfHom φ`, and c a
non-empty chain of relations on a, each t in c of the form f, g ↦ ψ_t(f) ∣ ψ_t(g) for a map
ψ_t: a → B_t of perfect S-algebras whose push-forward keeps z nonzero. Then some map χ: a → L of
perfect S-algebras keeps z nonzero, and every relation in c implies χ(f) ∣ χ(g). -/
lemma exists_tensorPush_ne_zero_of_isChain {c : Set (a.obj → a.obj → Prop)}
    (hc_chain : IsChain (· ≤ ·) c) (hc_nonempty : c.Nonempty) {B : c → PerfectAlg S}
    {ψ : ∀ t : c, a.obj →ₐ[S] (B t).obj} (h_ne : ∀ t : c, tensorPush (ψ t).toLinearMap z ≠ 0)
    (h_eq : ∀ t : c, (t : a.obj → a.obj → Prop) = fun f g : a.obj ↦ ψ t f ∣ ψ t g) :
    ∃ (L : PerfectAlg S) (χ : a.obj →ₐ[S] L.obj),
      tensorPush χ.toLinearMap z ≠ 0 ∧ ∀ s ∈ c, s ≤ fun f g : a.obj ↦ χ f ∣ χ g := by
  classical
  -- `L` is the localisation of `∏ B t` at the families that are eventually one.
  let M : Submonoid (∀ t, (B t).obj) :=
    { carrier := {y | ∀ᶠ t in atTop, y t = 1}
      mul_mem' hx hy := hx.mp (hy.mono (by simp +contextual))
      one_mem' := by simp }
  have h_frob : Bijective fun y : ∀ t, (B t).obj ↦ y ^ p :=
    Bijective.piMap fun t ↦ (B t).property.bijective_frobenius
  -- It is perfect, as the `p`-th root of an element of `M` is again eventually one.
  have h_perf : PerfectRing (Localization M) p := by
    have h_reduced : IsReduced (∀ t, (B t).obj) := isReduced_of_perfectRing ⟨h_frob⟩
    refine perfectRing_of_pow_surjective natCast_eq_zero_of_algebra_oFlat fun x ↦ x.ind ?_
    rintro ⟨y, s, hs⟩
    obtain ⟨y, rfl⟩ : ∃ r : ∀ t, (B t).obj, r ^ p = y := h_frob.surjective y
    obtain ⟨s, rfl⟩ : ∃ r : ∀ t, (B t).obj, r ^ p = s := h_frob.surjective s
    have hs_mem : s ∈ M := hs.mono fun t ↦ (powMulEquiv (B t).obj p).map_eq_one_iff.mp
    exact ⟨.mk y ⟨s, hs_mem⟩, mk_pow ..⟩
  let Ψ : a.obj →ₐ[S] ∀ t, (B t).obj := .pi ψ
  refine ⟨⟨.of S (Localization M), h_perf⟩, (algHom S _ (Localization M)).comp Ψ,
    fun h_zero ↦ ?_, fun s hs f g hfg ↦ ?_⟩
  · -- If `z` died, then by flat base change some `s ∈ M` would kill its image over the product;
    -- project to a factor where `s t = 1`.
    obtain ⟨s, hs : tensorPush (mulLeft S s.val) (tensorPush Ψ.toLinearMap z) = 0⟩ :=
      (IsLocalizedModule.eq_zero_iff M (TensorProduct.mk (∀ t, (B t).obj) (Localization M) _ 1)).mp
        (one_tmul_eq_zero_of_tensorPush φ (tensorPush Ψ.toLinearMap z)
          (tensorPush_comp.symm.trans h_zero))
    have h_neBot : (atTop : Filter c).NeBot :=
      atTop_neBot_iff.mpr ⟨hc_nonempty.to_subtype, hc_chain.directedOn.isDirectedOrder⟩
    obtain ⟨t, ht : s.val t = 1⟩ := h_neBot.nonempty_of_mem s.property
    have h_factor : (ψ t).toLinearMap = proj t ∘ₗ mulLeft S s.val ∘ₗ Ψ.toLinearMap := by
      ext x
      simp [Ψ, ht]
    apply h_ne t
    rw [h_factor, tensorPush_comp, tensorPush_comp, hs, map_zero]
  · -- As `ψ t f ∣ ψ t g` for `t ≥ s`, the indicator `e` of the `t` where this holds lies in `M`.
    have h_large (t : c) (ht : s ≤ t) : ψ t f ∣ ψ t g := by
      rw [h_eq t] at ht
      exact ht f g hfg
    let e : ∀ t, (B t).obj := fun t ↦ if ψ t f ∣ ψ t g then 1 else 0
    have he : e ∈ M := (eventually_ge_atTop ⟨s, hs⟩).mono fun t ht ↦ ite_eq_left (h_large t ht)
    have h_dvd : Ψ f ∣ e * Ψ g := pi_dvd_iff.mpr fun t ↦ by simp [Ψ, e, apply_ite (ψ t f ∣ ·)]
    exact (monoidOf M).map_dvd_map.mpr ⟨e, he, h_dvd⟩

/-- Let φ: b → d be a map of perfect S-algebras, a a perfect S-algebra, N an O^♭-module,
Q = ℤ[h_b]/ℤ[im h_d] (`New.Variety.relFreeAbOfHom φ`) and z ≠ 0 a class in H^n(Q, D ↦ a ⊗_S
D ⊗ N ⊗ 𝔪). Consider the relations f, g ↦ ψ(f) ∣ ψ(g) on a, for the maps ψ: a → B of S-algebras, B
perfect, whose push-forward (`New.Variety.tensorPush`) keeps z nonzero. Among them there is a
maximal one m, for the order of implication between relations. -/
lemma exists_maximal_tensorPush_ne_zero (hz : z ≠ 0) :
    ∃ m : a.obj → a.obj → Prop,
      Maximal
        (fun s : a.obj → a.obj → Prop ↦
          ∃ (B : PerfectAlg S) (ψ : a.obj →ₐ[S] B.obj),
            tensorPush ψ.toLinearMap z ≠ 0 ∧ s = fun x y : a.obj ↦ ψ x ∣ ψ y)
        m := by
  -- Zorn's lemma for the relations `ψ f ∣ ψ g` on `a`, over all `ψ` along which `z` survives.
  let good : Set (a.obj → a.obj → Prop) := {s | ∃ (B : PerfectAlg S) (ψ : a.obj →ₐ[S] B.obj),
    tensorPush ψ.toLinearMap z ≠ 0 ∧ s = fun f g ↦ ψ f ∣ ψ g}
  have h_chain (c : Set (a.obj → a.obj → Prop)) (hc : c ⊆ good) (hc_chain : IsChain (· ≤ ·) c)
      (s₀ : a.obj → a.obj → Prop) (hs₀ : s₀ ∈ c) : ∃ ub ∈ good, ∀ s ∈ c, s ≤ ub := by
    choose B ψ h_ne h_eq using fun t : c ↦ hc t.property
    obtain ⟨L, χ, hχ_ne, hχ_ub⟩ :=
      exists_tensorPush_ne_zero_of_isChain φ hc_chain ⟨s₀, hs₀⟩ h_ne h_eq
    exact ⟨fun f g ↦ χ f ∣ χ g, ⟨L, χ, hχ_ne, rfl⟩, hχ_ub⟩
  -- The identity of `a` gives a first member of `good`.
  have h_id : tensorPush (AlgHom.id S a.obj).toLinearMap z = z := by
    rw [tensorPush_apply, AlgHom.toLinearMap_id, tensorCoeffMap_id, coeffMap_id]
    exact z.comp_mk₀_id
  obtain ⟨m, -, h_max⟩ :=
    zorn_le_nonempty₀ good h_chain _ ⟨a, AlgHom.id S a.obj, h_id.trans_ne hz, rfl⟩
  exact ⟨m, h_max⟩

/-- Let S be a perfect O^♭-algebra, i: S → d and k: d → a maps of perfect S-algebras, ρ: V → a a
faithfully flat map of S-algebras, and N an O^♭-module. Then every class x in
H^n(ℤ[h_S]/ℤ[im h_d], D ↦ V ⊗_S D ⊗ N ⊗ 𝔪) is zero; here h_S = Hom(S, –) and im h_d is the set
of maps that factor through i. -/
lemma faithfullyFlat_descent [hS : PerfectRing S p] [Algebra S V] (ρ : V →ₐ[S] a.obj)
    (h_flat : ρ.FaithfullyFlat) (i : { obj := CommAlgCat.of S S, property := hS } ⟶ d) (k : d ⟶ a)
    (x : H (relFreeAbOfHom i) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith V V)) n) :
    x = 0 := by
  -- By faithful flatness and flat base change it is enough that `x` dies with coefficients in `a`.
  -- That map of coefficients factors through `η D : D ⟶ a ⊗ D`, and `η` induces zero on the
  -- relative object, because every `a ⊗ D` receives a map from `d`.
  algebraize [ρ.toRingHom]
  refine (h_flat.one_tmul_eq_zero_iff ..).mp (one_tmul_eq_zero_of_tensorPush i x ?_)
  let E : PerfectAlg S ⥤ PerfectAlg S :=
    lift _ (ι _ ⋙ tensorLeft a.obj) (perfectRing_tensor natCast_eq_zero_of_algebra_oFlat a)
  let η : 𝟭 _ ⟶ E := { app _ := ⟨ofHom TensorProduct.includeRight⟩ }
  -- A push-forward along `whiskerRight η F ≫ β` is a pull-back along `whiskerRight η K`, so it
  -- vanishes when that map is zero.
  have h_push {K F G : AbFunctor (PerfectAlg S)} {y : H K F n} {γ : F ⟶ G} (β : E ⋙ F ⟶ G)
      (hK : whiskerRight η K = 0) (hγ : γ = whiskerRight η F ≫ β) : push K γ n y = 0 := by
    rw [hγ, ← pull_id_eq_push, pull_whiskerRight]
    simp [pull, H.map, hK]
  -- After `η`, every point `S ⟶ D` becomes the point `S ⟶ d ⟶ a ⟶ a ⊗ D`, which factors
  -- through `i`: two maps of `S`-algebras out of `S` agree.
  have h_rel : whiskerRight η (relFreeAbOfHom i) = 0 := by
    refine relFreeAb.hom_ext fun D g ↦
      relFreeAb.mk_eq_zero ⟨⟨k ≫ ⟨ofHom TensorProduct.includeLeft⟩⟩, ?_⟩
    refine ULift.down_injective (ObjectProperty.hom_ext _ ?_)
    ext
  -- The multiplication map `V ⊗ (a ⊗ D) ⊗ N ⊗ 𝔪 → a ⊗ D ⊗ N ⊗ 𝔪`, natural in `D`.
  let r (D : PerfectAlg S) :=
    liftBaseChange V (assoc OFlat S S a.obj D.obj (N ⊗[OFlat] MaxIdealFlat)).toLinearMap
  let β : E ⋙ perfectAlmostCoeff N ⋙ tensorWith V V ⟶ perfectAlmostCoeff N ⋙ tensorWith V a.obj :=
    { app D := ↟(r D)
      naturality D D' _ := by
        refine ModuleCat.hom_ext ?_
        show r D' ∘ₗ _ = _ ∘ₗ r D
        ext
        rfl }
  have h_factor (D : PerfectAlg S) : rTensor S _ (Algebra.linearMap V a.obj) =
      r D ∘ₗ lTensor V V (rTensor OFlat _ (TensorProduct.mk S a.obj D.obj 1)) := by
    ext
    simp [r]
  refine h_push (coeffMap β) h_rel ?_
  ext D ⟨y⟩
  exact congrArg _ (LinearMap.congr_fun (h_factor D) y)

/-- Let S be a perfect O^♭-algebra, φ: b → d a map of perfect S-algebras, a a perfect
S-algebra, and z ≠ 0 a class in H^n(ℤ[h_b]/ℤ[im h_d], D ↦ a ⊗_S D ⊗ N ⊗ 𝔪)
(`New.Variety.relFreeAbOfHom φ`). Suppose that these groups vanish in every degree m < n for every
perfect S-algebra E in place of a. Then z stays nonzero (`New.Variety.tensorPush`) along some map
ψ: a → B of S-algebras, B perfect, such that of any two images under ψ one divides the other. -/
lemma exists_tensorPush_ne_zero_and_dvd_total [PerfectRing S p]
    (h_below : ∀ m < n, ∀ E : PerfectAlg S,
      Subsingleton
        (H (relFreeAbOfHom φ) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith S E.obj)) m))
    (hz : z ≠ 0) :
    ∃ (B : PerfectAlg S) (ψ : a.obj →ₐ[S] B.obj),
      tensorPush ψ.toLinearMap z ≠ 0 ∧ ∀ f g : a.obj, ψ f ∣ ψ g ∨ ψ g ∣ ψ f := by
  -- Take `ψ` with a maximal divisibility relation. The class survives on one of the two charts
  -- on which `ψ g ∣ ψ f`, resp. `ψ f ∣ ψ g`, so by maximality that relation holds in `B`.
  obtain ⟨_, ⟨B, ψ, hψ, rfl⟩, h_maximal⟩ := exists_maximal_tensorPush_ne_zero φ hz
  have h_max {E : PerfectAlg S} (i : B.obj →ₐ[S] E.obj) {f g : a.obj}
      (hi : tensorPush (i.comp ψ).toLinearMap z ≠ 0) : i (ψ f) ∣ i (ψ g) → ψ f ∣ ψ g :=
    h_maximal ⟨E, i.comp ψ, hi, rfl⟩ (fun _ _ ↦ map_dvd i) f g
  refine ⟨B, ψ, hψ, fun f g ↦ ?_⟩
  -- The perfected charts `i₁ : B → B₁`, `i₂ : B → B₂` of the blow-up of `(ψ f, ψ g)`: the sequence
  -- `B → B₁ × B₂ → B₀ → 0` is exact, and injective on the left after tensoring with any `D`.
  obtain ⟨B₁, B₂, B₀, i₁, i₂, j, h₁ : i₁ (ψ g) ∣ i₁ (ψ f), h₂ : i₂ (ψ f) ∣ i₂ (ψ g), h_surj,
    h_exact, h_inj⟩ := exists_perfect_blowup_charts natCast_eq_zero_of_algebra_oFlat B (ψ f) (ψ g)
  let k : B.obj →ₗ[S] B₁.obj × B₂.obj := i₁.toLinearMap.prod i₂.toLinearMap
  -- `k` stays injective on the coefficients `D ⊗ N ⊗ 𝔪`. Tensoring with `D` and the flat module
  -- `𝔪` gives a short exact sequence whose last term `𝔪 ⊗ B₀ ⊗ D` is torsion-free, so flat, as
  -- `B₀ ⊗ D` is reduced; so it stays exact on the left after tensoring with `N`.
  have h_coeff (D : PerfectAlg S) : Function.Injective (k.rTensor (perfectAlmostCoeff N D)) := by
    have hB₀D_reduced : IsReduced (B₀.obj ⊗[S] D.obj) :=
      isReduced_of_perfectRing (perfectRing_tensor natCast_eq_zero_of_algebra_oFlat B₀ D)
    have h_flat : Module.Flat OFlat (MaxIdealFlat ⊗[OFlat] (B₀.obj ⊗[S] D.obj)) :=
      flat_iff_torsion_eq_bot_of_isBezout.2 (Submodule.isTorsionFree_iff_torsion_eq_bot.1
        MaxIdealTensor.isTorsionFree_of_isReduced)
    let kD : B.obj ⊗[S] D.obj →ₗ[OFlat] (B₁.obj × B₂.obj) ⊗[S] D.obj :=
      (k.rTensor D.obj).restrictScalars OFlat
    let jD : (B₁.obj × B₂.obj) ⊗[S] D.obj →ₗ[OFlat] B₀.obj ⊗[S] D.obj :=
      (j.rTensor D.obj).restrictScalars OFlat
    -- `0 → 𝔪 ⊗ (B ⊗ D) → 𝔪 ⊗ ((B₁ × B₂) ⊗ D) → 𝔪 ⊗ (B₀ ⊗ D) → 0` is exact, with a flat last term.
    have h_surj_D : Function.Surjective (jD.lTensor MaxIdealFlat) :=
      lTensor_surjective MaxIdealFlat (rTensor_surjective _ h_surj)
    have h_inj_D : Function.Injective (kD.lTensor MaxIdealFlat) :=
      lTensor_preserves_injective_linearMap kD (h_inj D)
    have h_exact_D : Exact (kD.lTensor MaxIdealFlat) (jD.lTensor MaxIdealFlat) :=
      lTensor_exact _ (rTensor_exact (f := k) D.obj h_exact h_surj :)
    have h_ten_N : Function.Injective ((kD.lTensor MaxIdealFlat).lTensor N) :=
      lTensor_injective_of_exact_of_flat _ h_surj_D _ h_inj_D h_exact_D N
    have h_ten : Function.Injective (kD.rTensor (N ⊗[OFlat] MaxIdealFlat)) := by
      simpa [lTensor_tensor, ← lTensor_inj_iff_rTensor_inj] using h_ten_N
    change Function.Injective (k.rTensor (D.obj ⊗[OFlat] (N ⊗[OFlat] MaxIdealFlat)))
    rw [rTensor_tensor]
    exact (assoc ..).injective.comp (h_ten.comp (assoc ..).symm.injective)
  -- If the class died on both charts, it would die in `B₁ × B₂`, hence in `B` by
  -- `eq_of_tensorPush_eq`.
  have h_chart :
      tensorPush (i₂.comp ψ).toLinearMap z ≠ 0 ∨ tensorPush (i₁.comp ψ).toLinearMap z ≠ 0 := by
    refine not_and_or.mp fun ⟨h₂_zero, h₁_zero⟩ ↦
      hψ (eq_of_tensorPush_eq (f := k) h_exact h_surj h_coeff (fun m hm ↦ h_below m hm B₀) ?_)
    have hk : k ∘ₗ ψ.toLinearMap = inl S B₁.obj B₂.obj ∘ₗ (i₁.comp ψ).toLinearMap +
        inr S B₁.obj B₂.obj ∘ₗ (i₂.comp ψ).toLinearMap := by ext <;> simp [k]
    rw [← tensorPush_comp, hk]
    simp [h₁_zero, h₂_zero, -comp_toLinearMap]
  exact h_chart.imp (fun h ↦ h_max i₂ h h₂) fun h ↦ h_max i₁ h h₁

/-- Let p^♭ kill N and let y : b → b' be a map of perfect O^♭-algebras such that every
map from b to the tilt of a test (`New.Variety.PadicTest`) factors through y. Then h_{b'} → h_b is a
cover (`New.Variety.IsCover`) for the coefficients D ↦ D ⊗ N ⊗ 𝔪; here h_b = Hom(b, –) on perfect
O^♭-algebras, and ι includes them into all O^♭-algebras. This is v-descent for these
coefficients. -/
lemma isCover_of_points (hN : ∀ x : N, pFlat • x = 0) {b b' : PerfectAlg OFlat} (y : b ⟶ b')
    (hy : IsPointwiseSurjective (PadicTest.perfectTilt.whiskerLeft (reprMap y))) :
    IsCover (ι _ ⋙ moduleCoeff (almostCoeff N)) (reprMap y) := by
  -- Work over `b` and suppose `z ≠ 0` is a relative class of least degree. Push it to a valuation
  -- ring `V`, then to a quotient of `V` over which the tilt of a test is faithfully flat. That
  -- point of `b` lifts to `b'`, so the class vanishes there by descent.
  refine isCover_reprMap_of_forall_subsingleton y fun n ↦ ?_
  let i : perfectAlgAlong (𝟙 b) ⟶ perfectAlgAlong y := ⟨structureMap⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine fun E ↦ subsingleton_of_forall_eq 0 fun z ↦ by_contra fun hz ↦ ?_
    -- Two steps make the images of `E` in `B` and of `B` in `B'` totally ordered by divisibility;
    -- then `E → B'` factors as `β ∘ α` through a perfect valuation ring `V`.
    obtain ⟨B, ψ, hψ, hψ_total⟩ := exists_tensorPush_ne_zero_and_dvd_total i ih hz
    obtain ⟨B', k, hk, hk_total⟩ := exists_tensorPush_ne_zero_and_dvd_total i ih hψ
    obtain ⟨V, α, β, h_fac : (k.comp ψ).toLinearMap = β ∘ₗ α, hV_domain, hV_valuation⟩ :=
      exists_perfect_valuationRing_factor (fun hk_zero ↦ hk (by simp [hk_zero])) hψ_total hk_total
    -- `k ∘ ψ = β ∘ α`, so if `α` killed `z` then so would `k ∘ ψ`.
    have hα : tensorPush α z ≠ 0 := fun hα_zero ↦ hk <| by
      rw [← tensorPush_comp, ← comp_toLinearMap, h_fac, tensorPush_comp, hα_zero, map_zero]
    -- If `p^♭` were radical in `V` (say zero or a unit), the class would survive in the zero ring,
    -- which is absurd.
    have h_rad : ¬IsRadical (algebraMap OFlat V.obj pFlat) := fun h_radical ↦
      tensorPush_quotient_ne_zero i hN hα ⊤ (.inr h_radical)
        (by simp [Subsingleton.eq_zero (toLinearMap _)])
    have h_ne : algebraMap OFlat V.obj pFlat ≠ 0 := fun h_zero ↦
      h_rad (by rw [h_zero, zero_isRadical_iff]; infer_instance)
    -- a test `c` and `φ : V → c.TiltRing`, faithfully flat over `V ⧸ ker φ`, with `ker φ ⊆ p^♭ V`
    obtain ⟨c, φ, hφ_flat, hφ_ker⟩ := exists_faithfullyFlat_padicTest (CommAlgCat.of OFlat V.obj)
      h_ne fun h_unit ↦ h_rad h_unit.squarefree.isRadical
    -- The point `b → V → c.TiltRing` lifts to `g : b' → c.TiltRing`. The class survives in
    -- `V ⧸ ker φ`, and it vanishes there by descent along the faithfully flat map
    -- `V ⧸ ker φ → c.TiltRing`, where `c.TiltRing` is a `b`-algebra through `y ≫ g`.
    obtain ⟨⟨g⟩, hg⟩ := hy c ⟨⟨ofHom (φ.comp (algHom ..))⟩⟩
    refine tensorPush_quotient_ne_zero i hN hα (ker φ) (.inl hφ_ker) ?_
    -- `φ` on `V ⧸ ker φ`, and `g` on `b'`, as maps of `b`-algebras
    exact faithfullyFlat_descent (a := perfectAlgAlong (y ≫ g))
      ⟨φ.kerLift, fun s ↦ congr($(hg.symm).down.hom s)⟩ hφ_flat i
      ⟨ofHom ⟨g.hom.hom.toRingHom, fun s ↦ rfl⟩⟩ _

end VDescent

/-!
## Acyclicity of points in tilts

`New.Variety.IsAcyclicAt φ F B` says that the functor Hom(B, φ –) with coefficients F∘φ has
cohomology F(B), in degree 0. `New.Variety.IsAcyclicOnPerfect F` says this for the tilt functor and
every perfect O♭-algebra B.
-/

section AlmostAcyclic

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.freeAb _root_.CategoryTheory.Category _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.TensorProduct.Eqv

variable {C C' D : Type 1} [Category C] [Category C'] [Category D]
  {F : AbFunctor C} {F' : AbFunctor C'} {G : AbFunctor D} {p : ℕ} [ThePrime p]
  {N : Type} [AddCommGroup N] [Module OFlat N]

/-- Almost descent. Let N be an O^♭-module killed by p^♭, and 𝔪 the maximal ideal of O^♭. For b
perfect over O^♭, S ↦ Hom(b, S^♭) on p-adic tests with coefficients S^♭ ⊗ N ⊗ 𝔪 has cohomology
b ⊗ N ⊗ 𝔪, in degree 0. -/
lemma isAcyclicAt_perfectTilt (hN : ∀ x : N, pFlat • x = 0) (b : PerfectAlg OFlat) :
    IsAcyclicAt perfectTilt (ObjectProperty.ι _ ⋙ moduleCoeff (almostCoeff N)) b := by
  -- Every b has a cover b → b' (onto on points in tests) with the claim known for b'
  -- (`exists_isPointwiseSurjective_and_isAcyclicAt`). Čech descent (`bijectiveUpTo_of_cech_pred`)
  -- then gives one more step of `BijectiveUpTo` for b from the fibre powers of b'.
  refine allBijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_
  induction r generalizing b with
  | zero => tauto
  | succ r ih =>
    obtain ⟨b', y, hy, hb'⟩ := exists_isPointwiseSurjective_and_isAcyclicAt (N := N) b
    -- v-descent (`isCover_of_points`): a map that is onto on points in tests is a cover for these
    -- coefficients; this is where `hN` is used
    refine bijectiveUpTo_of_cech_pred rfl (isCover_of_points hN y hy) hy.isCover hb' fun m ↦ ?_
    -- the fibre powers are represented by perfect algebras D, to which induction applies
    obtain ⟨D, z, hz⟩ := exists_repr_cech y m
    exact (bijectiveUpTo_congr (comp_id _) (of_bijective hz)
      (of_bijective fun c ↦ hz (perfectTilt.obj c))).mpr (ih D)

/-- Let `N` be an `OFlat`-module killed by `pFlat`. For every perfect `OFlat`-algebra `b`, the
cohomology of the points of `b` in the tilts of tests, with coefficients `almostCoeff N`, is the
value of the coefficients at `b`, placed in degree zero. -/
lemma isAcyclicOnPerfect_almostCoeff (hN : ∀ x : N, pFlat • x = 0) :
    IsAcyclicOnPerfect (moduleCoeff (almostCoeff N)) := by
  -- Maps of perfect algebras from `b` to a tilt are just maps of algebras; the coefficients agree.
  intro b hb
  let e : tilt ⋙ reprBy b ⟶ perfectTilt ⋙ reprBy ⟨b, hb⟩ := { app _ := ↾fun f ↦ ⟨⟨f.down⟩⟩ }
  have he (c : PadicTest) : Bijective (e.app c) := (Equiv.mk _ fun f ↦ ⟨f.down.hom⟩).bijective
  exact ((isAcyclicAt_perfectTilt hN ⟨b, hb⟩).precomp_of_bijective e rfl he).transfer bijective_id
    fun _ _ _ ↦ rfl

end AlmostAcyclic

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.TiltedLineFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PerfectLine end GRHReadable.New.Variety.PerfectLine
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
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

-- Keeps definitional checks from unfolding the group structure of the Ext groups.
seal addCommGroupH in
/-- A Leray–Hirsch basis over the special fibre. Here `A` is an absolutely integrally closed local
domain in which `ℓ` is invertible (the instance `New.Variety.InvertsPrime A ℓ`), and `g` is a
functor from `D` to tests over `A`. Let `M` be an `ℓ`-torsion coefficient along `g`
(`New.Variety.TorsionCoeff`). It satisfies `New.Variety.IsDetectedAtPoints`: classes in
Extⁿ(ℤ[Hom(c, g –)], M) are detected by their restrictions to the residue fields of c. Also, the
locus of tests where the maximal ideal 𝔪_A of `A` generates the zero ideal is dense
(`New.Variety.IsCohomDense`). Let `L` be the functor of locally constant `ℤ/ℓ`-valued functions. A
homogeneous class of Ext(L ∘ g, M) is a pair (degree, class), and `j` is one of them. Then there is
a set `b` of such classes with two properties: (a) `j ∈ b` if the value of `j` at the constant
function 1 is not zero; (b) the Leray–Hirsch map of `b` is bijective at ℤ[h_c], the free abelian
functor on h_c = Hom(c, −) (`reprBy c`), for every test `c` in which 𝔪_A generates the zero ideal;
this is what `⟨⟩ ∈ IdealFamily.ofMaximalIdeal.botLocus c` says. -/
lemma exists_isLerayHirschBasis_of_isCohomDense [InvertsPrime A ℓ] (M : TorsionCoeff g)
    (h_detect : IsDetectedAtPoints g M.functor)
    (h_dense : IsCohomDense M.functor (IdealFamily.ofMaximalIdeal.botLocus.whisker g))
    (j : (n : ℕ) × H ((restrictAlong g).obj (locConstAlong (𝟭 (TestOver A)))) M.functor n) :
    ∃ b : Set (Σ n : ℕ, H (restrictAlong g (locConstAlong (𝟭 (TestOver A)))) M.functor n),
      -- (a)
      (pullbackAlong oneLocConst j.snd.toTotalH ≠ 0 → j ∈ b) ∧
      -- (b)
      ∀ c : TestOver A,
        ⟨⟩ ∈ IdealFamily.ofMaximalIdeal.botLocus c →
        IsLerayHirschBasis (fun i : b ↦ i.val.snd) (freeAb (reprBy c)) := by
  -- The values `u i = i(1)` of homogeneous classes span the cohomology of the point, a vector
  -- space over `ZMod ℓ`. Let `b` index a basis among them, containing `j` if `u j ≠ 0`.
  have module_zmod {N : AbFunctor D} : Module (ZMod ℓ) (TotalH N M.functor) :=
    AddCommGroup.zmodModule M.nsmul_totalH_eq_zero
  let u (i : Σ n : ℕ, H (locConstAlong g) M.functor n) :
    TotalH (freeAb (onePointFunctor D)) M.functor :=
    pullbackAlong oneLocConst i.snd.toTotalH
  -- `{j} ∩ u.support` is empty if `u j = 0`, and `{j}` with `u j ≠ 0` otherwise.
  have hj : LinearIndepOn (ZMod ℓ) u ({j} ∩ u.support) := by
    by_cases h_uj : u j = 0 <;> simp [h_uj]
  obtain ⟨b, -, h_jb, h_span, h_indep⟩ := exists_linearIndepOn_extension hj (Set.subset_univ _)
  -- Every class of the point is pulled back along `oneLocConst`
  -- (`TorsionCoeff.pullbackAlong_oneLocConst_surjective`), so the `u i` span.
  have h_basis : Bijective (linearCombination (ZMod ℓ) fun i : b ↦ u i) := by
    refine ⟨h_indep, M.pullbackAlong_oneLocConst_surjective.forall.2 fun x ↦ ?_⟩
    refine (range_linearCombination _).ge ?_
    rw [← b.image_eq_range u]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n x => exact h_span ⟨⟨n, x⟩, Set.mem_univ _, rfl⟩
    | add x y hx hy => simpa using add_mem hx hy
  -- A test kills the maximal ideal iff it receives a map, then unique, from the residue field `k₀`.
  -- So `reprBy k₀` is the dense locus, and `reprBy k₀ ⟶ onePointFunctor` is an equivalence for
  -- `M.functor`.
  let k₀ : TestOver A := ⟨of A (ResidueField A), isTest_of_preValuationRing⟩
  let f {c : TestOver A} (hc : ⟨⟩ ∈ IdealFamily.ofMaximalIdeal.botLocus c) : k₀ ⟶ c :=
    ⟨ofHom (Quotient.liftₐ (maximalIdeal A) (Algebra.ofId A c.obj)
      ((map_eq_bot_iff_le_ker _).1 hc))⟩
  -- both are maps of `A`-algebras out of the quotient `A ⧸ 𝔪_A`
  have h_unique {c : TestOver A} (α β : k₀ ⟶ c) : α = β :=
    ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (Quotient.algHom_ext _ (by ext)))
  have hk₀ : IsCohomEquiv M.functor (freeAb.map (toUnit (g ⋙ reprBy k₀))) := by
    -- at each object the map from the preimage of the locus is bijective: one-to-one since maps
    -- out of `k₀` are unique, and onto since `f hc` lies over each point of the locus
    refine h_dense.isCohomEquiv_of_fromPreimage (.of_bijective fun a ↦
      ⟨fun φ φ' _ ↦ Subtype.ext (ULift.down_injective (h_unique _ _)), ?_⟩)
    rintro ⟨_, hc⟩
    exact ⟨⟨⟨f hc⟩, hc⟩, rfl⟩
  -- By `isLerayHirschBasis_of_forall_isField` it suffices to treat a field `k` under `c`; then
  -- `reprBy k ⟶ reprBy k₀ ⟶ onePointFunctor` is an equivalence for `M.functor`.
  refine ⟨b, fun h_ne ↦ h_jb ⟨Set.mem_singleton j, h_ne⟩,
    fun c hc ↦ isLerayHirschBasis_of_forall_isField h_detect fun k φ hk ↦ ?_⟩
  let ψ : k₀ ⟶ k := f (IdealFamily.ofMaximalIdeal.botLocus.map φ hc)
  -- `α` is the map `ℤ[h_k ∘ g] → ℤ[h_k₀ ∘ g] → ℤ[pt]`
  let α : freeAb (g ⋙ reprBy k) ⟶ freeAb (onePointFunctor D) :=
    freeAb.map (g.whiskerLeft (reprMap ψ)) ≫ freeAb.map (toUnit (g ⋙ reprBy k₀))
  have hpt : IsCohomEquiv M.functor α :=
    (h_detect.isCohomEquiv_of_isField k₀ k ψ (Field.toIsField _) hk).comp_iff.2 hk₀
  -- The locally constant functions on a point are the constants.
  have h_domain : IsDomain (testIncl.obj ((TestOver.toTest A).obj ((𝟭 (TestOver A)).obj k))) :=
    hk.isDomain
  let e : ZMod ℓ ≃+ TotalH (freeAb (reprBy k)) (locConstAlong (𝟭 (TestOver A))) :=
    .trans ⟨.ofBijective _ bijective_const_of_isDomain, fun _ _ ↦ rfl⟩
      (sectionEquiv (locConstAlong (𝟭 (TestOver A))) k)
  -- `e 1`, restricted along `g`, is the class of the map `ℤ[h_k ∘ g] → L ∘ g` that sends every
  -- generator to the constant function `1`.
  have h_one : TotalH.map (restrictAlong g) (e 1) = homClass (α ≫ oneLocConst) :=
    -- the two maps out of `ℤ[h_k ∘ g]` agree on generators
    map_homClass.trans (congrArg homClass (freeAb.hom_ext (Y := g ⋙ reprBy k)))
  have h_one_apply
      (x : TotalH ((restrictAlong g).obj (locConstAlong (𝟭 (TestOver A)))) M.functor) :
      comp (TotalH.map (restrictAlong g) (e 1)) x = pullbackAlong (α ≫ oneLocConst) x := by
    rw [h_one]
    rfl
  -- Both sides of the square are sums over `i ∈ b`; the summands agree, since both are additive
  -- in the coefficient `a`, which leaves `a = 1`, where `h_one` applies.
  have h_summand (i : b) (a : ZMod ℓ) :
      comp (TotalH.map (restrictAlong g) (e a)) i.val.snd.toTotalH =
        pullbackAlong α (a • u i.val) := by
    rw [← a.natCast_zmod_val]
    simp only [← nsmul_one, map_nsmul, AddMonoidHom.smul_apply, h_one_apply, smul_assoc, one_smul,
      pullbackAlong_pullbackAlong, u]
    -- the two sides now differ only in the instance of scalar multiplication by `ℕ`
    rfl
  -- Under these two bijections the Leray–Hirsch map is the linear combination of the `u i`.
  refine (Comparison.bijective_iff_of_comm_sq (fun w ↦ ?_) (mapRange.addEquiv e).bijective
      hpt.bijective_pullbackAlong).1 h_basis
  -- Both sides are sums over the support of `w`, with the summands of `h_summand`.
  have h_sum : (w.sum fun (i : b) (a : ZMod ℓ) ↦
        comp (TotalH.map (restrictAlong g) (e a)) i.val.snd.toTotalH) =
      w.sum fun (i : b) (a : ZMod ℓ) ↦ pullbackAlong α (a • u i.val) :=
    sum_congr fun i _ ↦ h_summand i (w i)
  -- `using!`: the restriction of `ℤ[h_k]` along `g` is `ℤ[h_k ∘ g]` by definition.
  simpa [lerayHirsch, mapThenComp, sum_mapRange_index, linearCombination, map_finsuppSum]
    using! h_sum

/-! ## Tests over A: covering points and the projective line -/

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

variable {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} (M : TorsionCoeff g) (Θ : Theory g)
  {S : AbFunctor C} [HasFlatValues S]

-- Keeps definitional checks from unfolding the group structure of the Ext groups.
seal addCommGroupH in
/-- For a theory `Θ` along `g` and `S` with flat values, the projective line formula
(`New.Variety.IsLerayHirschBasis` of `Θ.lineBasis`, the two classes η and 1 indexed by `Bool`) holds
at `S` under two conditions. First, `h_inj`: the product y ↦ y · η is injective, where `η`
(`etaClass g`) is the class in Ext²(ℤ[ℙ¹], 𝕋) with 𝕋 the Tate module, and the map goes from total
Ext(S, F) to total Ext(S ⊗ ℤ[ℙ¹], F). Second, `h_image`: its image contains every `x` on
`S ⊗ ℤ[ℙ¹]` whose slice `sliceEquiv x` times `η`, on the category of points of the line, equals the
restriction of `x` composed with `η` at the tautological point (`Θ.cupClass`). -/
lemma isLerayHirschBasis_lineBasis_of_injective
    (h_inj : Injective (Θ.mulClass (S := S) (etaClass g).toTotalH))
    (h_image : ∀ x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor,
      Θ.onElements.mulClass (S := elementsProj (projLineAlong g) ⋙ S)
          (etaClass (elementsProj (projLineAlong g) ⋙ g)).toTotalH (sliceEquiv x) =
        comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) x) Θ.cupClass.toTotalH →
      x ∈ (Θ.mulClass (etaClass g).toTotalH).range) :
    IsLerayHirschBasis Θ.lineBasis S := by
  -- The product with `η` and evaluation `at_inf` at the base point form a short exact sequence.
  -- It is split by `pull`, the pull-back to the points of the line read through `sliceEquiv`,
  -- and its splitting is the Leray–Hirsch map.
  let at_inf : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor →+ TotalH S Θ.functor :=
    pullbackAlong (tensorPoint (freeAbSectionMap (basePt g)) S)
  let pull : TotalH S Θ.functor →+ TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor :=
    sliceEquiv.symm.toAddMonoidHom.comp
      (TotalH.map (restrictAlong (elementsProj (projLineAlong g))))
  have h_exact : Exact (Θ.mulClass (S := S) (etaClass g).toTotalH).toIntLinearMap
      at_inf.toIntLinearMap := by
    -- One inclusion holds as `η` vanishes at the base point.
    have h_comp (v : TotalH S Θ.functor) : at_inf (Θ.mulClass (etaClass g).toTotalH v) = 0 :=
      (Θ.mulClass_eq_comp_etaAt _ _ rfl v).trans (Θ.comp_etaAt_basePt v)
    refine .of_comp_of_mem_range (funext h_comp) fun x h_inf ↦ h_image x (sliceEquiv.injective ?_)
    -- If `x` vanishes at the base point, `etaAt_swap` over pairs of points of the line exchanges
    -- the two tautological points `a`, `b`; this is the criterion `h_image`.
    let π₁ : (projLineAlong g).Elements ⥤ C := elementsProj (projLineAlong g)
    let π₂ : (projLineAlong (π₁ ⋙ g)).Elements ⥤ (projLineAlong g).Elements :=
      elementsProj (projLineAlong (π₁ ⋙ g))
    let a : (projLineAlong (π₂ ⋙ π₁ ⋙ g)).sections :=
      ⟨fun X ↦ (π₂.obj X).2, fun f ↦ (π₂.map f).2⟩
    let b : (projLineAlong (π₂ ⋙ π₁ ⋙ g)).sections := ⟨fun X ↦ X.2, fun f ↦ f.2⟩
    let x' : TotalH (abTensor (π₂ ⋙ π₁ ⋙ S) (freeAb (projLineAlong (π₂ ⋙ π₁ ⋙ g))))
        Θ.onElements.onElements.functor :=
      TotalH.map (restrictAlong π₂) (TotalH.map (restrictAlong π₁) x)
    -- Evaluation at the base point commutes with the two restrictions, and it kills `x`.
    have h_inf' : pullbackAlong
        (tensorPoint (freeAbSectionMap (basePt (π₂ ⋙ π₁ ⋙ g))) (π₂ ⋙ π₁ ⋙ S)) x' = 0 := by
      have h_restrict :
          TotalH.map (restrictAlong π₂) (TotalH.map (restrictAlong π₁) (at_inf x)) = 0 := by
        rw [show at_inf x = 0 from h_inf, map_zero, map_zero]
      -- `using!`: the restricted base point and evaluation there agree with those of the
      -- restricted line only up to unfolding definitions.
      simpa -dsimp [at_inf, map_pullbackAlong] using! h_restrict
    -- Restriction respects products, and it takes `η` at a point to `η` at that point.
    have h_cup : TotalH.map (restrictAlong π₂)
          (comp (TotalH.map (restrictAlong π₁) x) Θ.cupClass.toTotalH) =
        comp x' (Θ.onElements.onElements.etaAt (freeAbSectionMap a)).toTotalH :=
      (map_comp _).trans (congrArg (comp x') (Θ.onElements.map_etaAt_onElements _ _))
    calc sliceEquiv (Θ.onElements.mulClass (S := π₁ ⋙ S) (etaClass (π₁ ⋙ g)).toTotalH
          (sliceEquiv x))
      _ = comp (TotalH.map (restrictAlong π₂) (sliceEquiv x)) Θ.onElements.cupClass.toTotalH :=
        Θ.onElements.sliceEquiv_mulClass (S := π₁ ⋙ S) _
      _ = comp (pullbackAlong (tensorPoint (freeAbSectionMap a) (π₂ ⋙ π₁ ⋙ S)) x')
          (Θ.onElements.onElements.etaAt (freeAbSectionMap b)).toTotalH :=
        congrArg (fun ξ ↦ comp ξ Θ.onElements.cupClass.toTotalH) map_pullbackAlong
      _ = comp (pullbackAlong (tensorPoint (freeAbSectionMap b) (π₂ ⋙ π₁ ⋙ S)) x')
          (Θ.onElements.onElements.etaAt (freeAbSectionMap a)).toTotalH :=
        etaAt_swap Θ.onElements.onElements x' h_inf' a b
      _ = sliceEquiv (N := π₁ ⋙ S) (X := projLineAlong (π₁ ⋙ g))
          (comp (TotalH.map (restrictAlong π₁) x) Θ.cupClass.toTotalH) :=
        (comp_assoc ..).trans (congrArg (pullbackAlong _) h_cup.symm)
  -- Restriction `r` from the points of the line to the base point undoes the pull-back, and it
  -- corresponds to `at_inf` under `sliceEquiv`.
  let r {N : AbFunctor C} : TotalH (elementsProj (projLineAlong g) ⋙ N)
      (elementsProj (projLineAlong g) ⋙ Θ.functor) →+ TotalH N Θ.functor :=
    TotalH.map (restrictAlong (sectionLift (𝟭 C) (basePt g)))
  have h_res {N : AbFunctor C} (x : TotalH N Θ.functor) :
      r (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) x) = x :=
    (x.map_map (restrictAlong (elementsProj (projLineAlong g)))
      (restrictAlong (sectionLift (𝟭 C) (basePt g)))).trans x.map_id
  have h_base (x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor) :
      r (sliceEquiv x) = at_inf x := map_pullbackAlong.trans (congrArg _ (h_res x))
  have h_section (x : TotalH S Θ.functor) : at_inf (pull x) = x := by
    rw [← h_base]
    exact (congrArg r (sliceEquiv.apply_symm_apply _)).trans (h_res x)
  let split : (TotalH S Θ.functor × TotalH S Θ.functor) ≃ₗ[ℤ]
      TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor :=
    (Exact.splitSurjectiveEquiv h_exact h_inj
      ⟨pull.toIntLinearMap, LinearMap.ext h_section⟩).val.symm
  -- A family indexed by `Bool` is a pair: first the coefficient of `η`, then that of `1`.
  let pair : (Bool →₀ TotalH S Θ.functor) ≃ TotalH S Θ.functor × TotalH S Θ.functor :=
    equivFunOnFinite.trans (.boolArrowEquivProd _)
  refine (Comparison.bijective_iff_of_comm_sq (fun p ↦ ?_) pair.symm.bijective
    sliceEquiv.bijective).1 split.bijective
  -- Both sides are the sum of `π^* p.2` and `π^* p.1 · η`, with `π^*` the restriction to the points
  -- of the line, in opposite orders (`using!` unfolds `restrictAlong` in the type of the groups).
  simpa [split, pair, pull, lerayHirsch, sum_fintype, mapThenComp, TorsionCoeff.lineBasis,
    Θ.sliceEquiv_mulClass, Exact.splitSurjectiveEquiv] using!
    add_comm (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) p.2)
      (comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) p.1) Θ.cupClass.toTotalH)

-- Keeps definitional checks from unfolding the group structure of the Ext groups.
seal addCommGroupH in
open _root_.GRHReadable.TensorProduct _root_.TensorProduct in
/-- The projective line formula holds for a theory `Θ` along `g` if the class `η` is cancelled
(`New.Variety.IsTodaCancellation`) along a map `i`, with `ε` the generator `tateGen` of the Tate
module, and `S ⊗ coker i` is acyclic for the coefficient of `Θ` whenever `S` has flat values. -/
lemma hasLineFormula_of_isTodaCancellation {B K : AbFunctor C} {i : W' ⟶ W} {δ : W ⟶ W}
    {q : W ⟶ freeAb (projLineAlong g)} {j : B ⟶ freeAb (projLineAlong g)}
    {y : freeAb (onePointFunctor C) ⟶ K} {ω : TotalH B K}
    (h_toda : IsTodaCancellation i δ q (etaClass g) (tateGen g) j y ω)
    (h_acyclic : ∀ (S : AbFunctor C) [HasFlatValues S] (n : ℕ),
      Subsingleton (H (abTensor S (cokernel i)) Θ.functor n)) :
    Θ.HasLineFormula := by
  -- Check the two conditions of `isLerayHirschBasis_lineBasis_of_injective`.
  -- It suffices to treat representable `S = ℤ[h_c]`.
  refine isLerayHirschBasis_of_reprBy fun c ↦
    isLerayHirschBasis_lineBasis_of_injective Θ ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_)
      fun x hx ↦ ?_
  · -- If `η v = 0`, take `s = 0` in `h_toda`: the action `m` of the Tate module on `v` pulls
    -- back to `0` along the generator `tateGen`, and that pull-back is `v`.
    let Φ : AbFunctor C ⥤ AbFunctor C := abTensor (freeAb (reprBy c))
    let m : TotalH (Φ (tateModule g)) Θ.functor :=
      comp (TotalH.map (abTensor.flip _) v) Θ.tateAction.toTotalH
    have h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ (etaClass g).toTotalH) m) =
        comp (TotalH.map Φ ω) 0 := by
      rw [show comp (TotalH.map Φ (etaClass _).toTotalH) m = 0 from hv, map_zero, map_zero]
    have h_pull : pullbackAlong (tensorPoint (tateGen _) _) m = 0 :=
      (h_toda.pullbackAlong_comp_map_eq Φ (h_acyclic _) (tensorPoint (𝟙 _) _) m 0 h_eq).trans
        (map_zero _)
    exact (Θ.pullbackAlong_tensorPoint_comp_tateAction v).symm.trans h_pull
  -- Write `j^* x = ω w`; the preimage of `x` is `y^* w`. Check this over the points of `ℙ¹`.
  let S : AbFunctor C := freeAb (reprBy c)
  let L : AbFunctor C := freeAb (projLineAlong g)
  obtain ⟨w, hw⟩ : ∃ w : TotalH (abTensor S K) Θ.functor,
      comp (TotalH.map (abTensor S) ω) w = pullbackAlong ((abTensor S).map j) x :=
    h_toda.surjective (abTensor S) (h_acyclic S) _
  refine ⟨pullbackAlong (tensorPoint y _) w, sliceEquiv.injective ?_⟩
  -- Over the points of `ℙ¹`, apply `h_toda` to the functor `Φ`, with `m` the action of the Tate
  -- module on `x` and `s = w η`.
  let π : (projLineAlong g).Elements ⥤ C := elementsProj (projLineAlong g)
  let Φ : AbFunctor C ⥤ AbFunctor (projLineAlong g).Elements := restrictAlong π ⋙ abTensor (π ⋙ S)
  let m : TotalH (Φ (tateModule g)) Θ.onElements.functor :=
    comp (TotalH.map (abTensor.flip (tateModule (π ⋙ g))) (sliceEquiv x))
      Θ.onElements.tateAction.toTotalH
  let s : TotalH (Φ K) Θ.onElements.functor :=
    comp (TotalH.map (restrictAlong π) w) Θ.cupClass.toTotalH
  -- The hypothesis `j^* (η m) = ω s` of `h_toda` follows from `hx` and `hw`.
  have h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ (etaClass g).toTotalH) m) =
      comp (TotalH.map Φ ω) s := by
    have h_eta : comp (TotalH.map Φ (etaClass g).toTotalH) m =
        comp (TotalH.map (restrictAlong π) x) Θ.cupClass.toTotalH := by
      -- `erw`: the left side is the product by `η` of `hx` only up to unfolding `Φ` and `m`.
      erw [← TotalH.map_map, map_restrictAlong_etaClass, hx]
    have h_restrict :
        comp (TotalH.map (restrictAlong π) (pullbackAlong ((abTensor S).map j) x))
          Θ.cupClass.toTotalH =
        comp (TotalH.map (restrictAlong π) (comp (TotalH.map (abTensor S) ω) w))
          Θ.cupClass.toTotalH := by rw [hw]
    rw [h_eta]
    -- `using!`: restriction along the points of `ℙ¹` matches `Φ` only up to unfolding.
    simpa -dsimp [Φ, s, map_comp_assoc, TotalH.map_map, Ext.mapExactFunctor_mk₀] using! h_restrict
  -- Acyclicity over the points of `ℙ¹` is that of `h_c × ℙ¹`, after swapping two tensor factors.
  have h_acyclic_Φ (n : ℕ) : Subsingleton (H (Φ (cokernel i)) Θ.onElements.functor n) := by
    let swap : abTensor (abTensor S L) (cokernel i) ≅
        abTensor (abTensor S (cokernel i)) L :=
      NatIso.ofComponents (fun _ ↦ (rightComm ℤ _ _ _).toAddCommGrpIso) fun _ ↦ by
        refine addCommGrp_tensor_hom_ext fun t ↦ ?_
        induction t using TensorProduct.inductionOn with
        | tmul x l => exact fun r ↦ rfl
        | add x x' h₁ h₂ => exact fun r ↦ by simp only [add_tmul, map_add, h₁ r, h₂ r]
    have h_line (k : ℕ) : Subsingleton (H (abTensor (abTensor S L) (cokernel i)) Θ.functor k) :=
      h_acyclic (abTensor S L) k
    have h_swapped : Subsingleton (TotalH (abTensor (abTensor S (cokernel i)) L) Θ.functor) :=
      (IsCohomEquiv.of_isIso swap.hom).bijective_pullbackAlong.injective.subsingleton
    have h_total : Subsingleton (TotalH (Φ (cokernel i)) Θ.onElements.functor) :=
      (sliceEquiv (N := abTensor S (cokernel i))).symm.injective.subsingleton
    exact (DirectSum.of_injective (β := H (Φ (cokernel i)) Θ.onElements.functor) n).subsingleton
  calc sliceEquiv (Θ.mulClass (S := S) (etaClass g).toTotalH (pullbackAlong (tensorPoint y S) w))
    _ = pullbackAlong (tensorPoint (𝟙 _) (π ⋙ S) ≫ Φ.map y) s := by
      -- `erw`: restriction of `tensorPoint y S` is this composite only up to unfolding.
      erw [Θ.sliceEquiv_mulClass, map_pullbackAlong, comp_assoc]
      rfl
    _ = pullbackAlong (tensorPoint (𝟙 _) (π ⋙ S) ≫ Φ.map (tateGen g)) m :=
      (h_toda.pullbackAlong_comp_map_eq Φ h_acyclic_Φ _ m s h_eq).symm
    _ = sliceEquiv x := Θ.onElements.pullbackAlong_tensorPoint_comp_tateAction (S := π ⋙ S) _

open _root_.AddMonoidAlgebra _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.freeAb in
/-- On the cover of the perfect projective line by two discs glued along the torus (`gluing`), the
class `η` is cancelled, with `ε` the generator `tateGen` of the Tate module. That is, some `δ`, `q`,
`j`, `y`, `ω` satisfy `IsTodaCancellation`. So after any exact functor making `coker gluing`
acyclic, product with `ω` is onto and `j^*(η m)` determines `ε^* m`. -/
lemma exists_isTodaCancellation_etaClass [Algebra A ℂ_[ℓ]] :
    ∃ (δ : freeAb twoDiscs ⟶ freeAb twoDiscs)
      (q : freeAb twoDiscs ⟶ freeAb (projLineAlong (genericTestOver A)))
      (B K : AbFunctor PadicTest) (j : B ⟶ freeAb (projLineAlong (genericTestOver A)))
      (y : freeAb (onePointFunctor PadicTest) ⟶ K) (ω : TotalH B K),
      IsTodaCancellation gluing δ q (etaClass (genericTestOver A)) (tateGen (genericTestOver A))
        j y ω := by
  -- The gluing map commutes with the operators `1 - charTwist χ _` (`oneSub_comp_gluing`); read `η`
  -- on this square by `exists_isTodaCancellation_etaClass_of_squares`. First, the character `χ` of
  -- `ℚ` with values in the tilt that lifts the roots of unity `compatibleRootsOfUnity`, which are
  -- `1` at `1`.
  have h_root : (compatibleRootsOfUnity (A := A)).val (.ofAdd 1) = 1 :=
    (compatibleRootsOfUnity (A := A)).property.left
  obtain ⟨χ, hχ⟩ := exists_tilt_lift_compatibleRootsOfUnity (A := A)
  -- The row `(1 + x.1 * x.2, x.2)` is the unit `ε x` times the chosen row of its class. `F c x` is
  -- this frame, a unit and a point of `ℙ¹`; it is natural in `c`.
  let R : PadicTest ⥤ CommRingCat := ringOf (genericTestOver A)
  have h_row : ∀ (B : CommRingCat) (x : B × B),
      ∃ ε : Bˣ, (1 + x.1 * x.2, x.2) = ε.val • unimodularRow ⟨⟦x⟧⟩ :=
    fun _ x ↦ exists_unit_smul_unimodularRow x
  choose ε hε using h_row
  let F (c : PadicTest) (x : R c × R c) : (cocycle (genericTestOver A)).extension.X₂ c :=
    (⟨ε (R.obj c) x⟩, .of ⟨⟦x⟧⟩)
  have F_nat (c d : PadicTest) (f : c ⟶ d) (x : R c × R c) :
      (cocycle _).extension.X₂.map f (F c x) = F d (R.map f x.1, R.map f x.2) := by
    -- `R.map f` sends `ε x` times the row of `⟦x⟧`, that is `(1 + x.1 * x.2, x.2)`, to the row of
    -- the image pair.
    have h_image : Prod.map (R.map f) (R.map f) ((ε (R.obj c) x).val • unimodularRow ⟨⟦x⟧⟩) =
        (1 + R.map f x.1 * R.map f x.2, R.map f x.2) := by
      rw [← hε (R.obj c) x]
      simp only [Prod.map_apply, RingHom.map_add, RingHom.map_one, RingHom.map_mul]
    have h_row := hε (R.obj d) (R.map f x.1, R.map f x.2)
    exact Prod.ext (add_rowUnit_eq (R.map f) _ (h_image.trans h_row)) rfl
  -- The untilt `ρ` is natural, and it sends a constant `s` from `OFlat` to the untilt of `s`.
  let ρ (c : PadicTest) : PadicTest.tilt c →*₀ c.GenericRing :=
    .comp (.ofClass (algebraMap ..)) (Perfection.teichmuller₀ ..)
  have ρ_nat (c d : PadicTest) (f : c ⟶ d) (x : PadicTest.tilt c) :
      R.map f (ρ c x) = ρ d (tiltMap f.1 x) := by
    -- `erw` and `rfl`: these lemmas match `R.map f` and `ρ` only up to unfolding definitions.
    erw [c.mapGeneric_algebraMap, ← untilt_tiltMap]
    rfl
  have ρ_const (c : PadicTest) (s : OFlat) :
      ρ c (algebraMap _ _ s) = c.genericStructureMap s.untilt := by
    -- `erw` and `rfl`: as for `ρ_nat`, these lemmas match only up to unfolding definitions.
    erw [c.genericStructureMap_coe, ← untilt_tiltMap c.structureMap s]
    rfl
  -- With `X` the untilt of the coordinate, `f` is `[(1, 0)] - [(X, 1)]` on the disc `true` and
  -- `[(1, 0)] - [(1, X)]` on the other one.
  let f : freeAb twoDiscs ⟶ (cocycle (genericTestOver A)).extension.X₂ := desc
    (fun c y ↦ F c (0, 0) -
      F c (cond y.fst.down (fun X ↦ (X - 1, 1)) (fun X ↦ (0, X))
        (ρ c (y.snd.down.hom (single 1 1)))))
    (by
      -- On each disc, `twoDiscs.map` keeps the disc and composes the point, by definition.
      rintro _ _ c ⟨⟨_ | _⟩, y⟩
      · simp only [Bool.cond_false, AddMonoidHom.map_sub, F_nat, RingHom.map_zero, ρ_nat]
        rfl
      · simp only [Bool.cond_true, AddMonoidHom.map_sub, F_nat, RingHom.map_zero, RingHom.map_sub,
          RingHom.map_one, ρ_nat]
        rfl)
  -- `α` sends a point `t` of the torus to `pow c t`, the untilts of the powers of the coordinate.
  let pow (c : PadicTest) (t : (PadicTest.tilt ⋙ reprBy (monoidAlg ℚ)).obj c) :
      (kummerSeq (genericTestOver A)).X₂ c :=
    .comp (.mk' ULift.up fun _ _ ↦ rfl)
      ((ρ c).toMonoidHom.comp
        (t.down.hom.toRingHom.toMonoidHom.comp (of OFlat ℚ))).toHomUnits.toAdditiveRight
  let α : freeAb (tiltPointsSum pointOrTorus) ⟶ (kummerSeq (genericTestOver A)).X₂ :=
    projFirst ≫ desc pow fun c d φ t ↦ AddMonoidHom.ext fun s ↦ Gm.ext.2 (ρ_nat c d φ _).symm
  let κ : freeAb twoDiscs ⟶ (kummerSeq (genericTestOver A)).X₁ :=
    projFirst ≫ freeAb.map (toUnit _) ≫ tateGen _
  -- The three squares that `exists_isTodaCancellation_etaClass_of_squares` needs, each checked on
  -- the generators of a free functor.
  have h_torus : (α ≫ (kummerSeq (genericTestOver A)).g) ≫
      (cocycle (genericTestOver A)).extension.f = gluing ≫ f := by
    -- On the torus the frames `(X, 1)` and `(1, X⁻¹)` differ by the unit `X`.
    refine hom_ext ?_
    rintro c ⟨⟨_ | _⟩, y⟩
    · simp [f, α, AddMonoidHom.map_zero, MonoidWithZeroHom.map_zero, -map_zero, -Functor.comp_obj]
    · let X : R c := ρ c (y.down.hom (single 1 1))
      let X' : R c := ρ c (y.down.hom (single (-1) 1))
      let v : (cocycle (genericTestOver A)).extension.X₂ c :=
        ((cocycle (genericTestOver A)).extension.f.app c).hom
          (((kummerSeq (genericTestOver A)).g.app c).hom (pow c y))
      -- The first component of `v` is the unit `X`, with inverse `X'`.
      have h_rows : (v + F c (0, X')).1.down.val • unimodularRow (B := R c) ⟨⟦(0, X')⟧⟩ =
          (F c (X - 1, 1)).1.down.val • unimodularRow (B := R c) ⟨⟦(X - 1, 1)⟧⟩ := by
        -- `erw`: the rows of the two frames match `hε` only up to unfolding definitions.
        erw [mul_smul, ← hε, ← hε]
        simpa only [zero_mul, add_zero, Prod.smul_mk, smul_eq_mul, mul_one, add_sub_cancel,
          Prod.mk.injEq] using ⟨rfl, Units.mul_inv _⟩
      obtain ⟨h_unit, h_point⟩ := eq_and_eq_of_smul_unimodularRow_eq h_rows
      have h_frame : v + F c (0, X') = F c (X - 1, 1) :=
        Prod.ext (ULift.down_injective h_unit)
          ((zero_add _).trans (congrArg FreeAbelianGroup.of h_point))
      -- `using!`: the two sides of the square are these terms up to unfolding `v`, `X`, `X'`.
      simpa [f, α, -Functor.comp_obj] using! eq_sub_of_add_eq h_frame
  have h_disc : oneSub (discTwist χ) ≫ f = 0 := by
    -- `charTwist χ` fixes `X`, as the roots of unity are trivial at `1` and `-1`.
    refine hom_ext ?_
    rintro c ⟨⟨_ | _⟩, y⟩ <;>
      simp [f, discTwist, charTwist, ρ_const, hχ, h_root, -coe_algebraMap, -Functor.comp_obj]
  have h_kummer : oneSub (pointOrTorusTwist χ) ≫ α =
      gluing ≫ κ ≫ (kummerSeq (genericTestOver A)).f := by
    -- `charTwist χ` multiplies the untilted powers by the roots of unity of `tateGen`.
    refine hom_ext ?_
    rintro c ⟨⟨_ | _⟩, y⟩
    · simp [α, κ, pointOrTorusTwist, -Functor.comp_obj]
    · simp [α, pow, κ, pointOrTorusTwist, charTwist, ← neg_eq_iff_eq_neg, -Functor.comp_obj]
      refine sub_eq_of_eq_add (AddMonoidHom.ext fun s ↦ Gm.ext.2 ?_)
      -- The twist sends the power `X^s` to `χ s · X^s`, whose untilt is the root of unity at `s`
      -- times the untilt of `X^s`.
      have h_twist : ρ c (y.down.hom (lift OFlat OFlat[ℚ] ℚ
            (((algebraMap OFlat OFlat[ℚ] : OFlat →* OFlat[ℚ])).comp χ * of OFlat ℚ)
            (of OFlat ℚ (.ofAdd s)))) =
          c.genericStructureMap (algebraMap A ℂ_[ℓ]
              ((compatibleRootsOfUnity (A := A)).val (.ofAdd s) : A)) *
            ρ c (y.down.hom (of OFlat ℚ (.ofAdd s))) := by
        rw [lift_of, MonoidHom.mul_apply, map_mul, map_mul, ← hχ, ← ρ_const]
        exact congrArg (fun z ↦ ρ c z * _) (y.down.hom.commutes _)
      refine h_twist.trans ?_
      -- `erw` and `rfl`: `tateGen` is the family of these roots of unity by definition.
      erw [desc_of]
      rfl
  have h_gen : origin ⟨true⟩ ≫ κ = tateGen (genericTestOver A) := hom_ext fun _ _ ↦ rfl
  exact exists_isTodaCancellation_etaClass_of_squares χ f α κ h_torus h_disc h_kummer h_gen

open _root_.GRHReadable.New.Period in
/-- Let `O^♭` be the inverse limit of `O_C/ℓ` along `x ↦ x^ℓ`, `M` an `O^♭`-module, and `ℂ_ℓ` an
`A`-algebra. Suppose every perfect `O^♭`-algebra `b` is acyclic for `M` (`h_acyclic_perfect`): on
`ℓ`-adic tests, the functor `S ↦ Hom(b, S^♭)` with coefficients `S ↦ S^♭ ⊗_{O^♭} M` has cohomology
`b ⊗_{O^♭} M`, concentrated in degree 0. Then the tilted theory `tiltTheory` (on `ℓ`-adic tests
along `R ↦ R[1/ℓ]`, with coefficients `R ↦ R^♭ ⊗_{O^♭} M`) satisfies the projective line formula
`H(ℙ¹ × S) = H(S) ⊕ η H(S)`: the classes `1` and `η` are a basis over the cohomology of every
`S`. -/
lemma hasLineFormula_tiltTheory (M : ModuleCat OFlat) [Algebra A ℂ_[ℓ]]
    (h_acyclic_perfect : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    (tiltTheory A M h_acyclic_perfect).HasLineFormula := by
  -- Cancel `η` on the cover of the perfect projective line by two discs.
  obtain ⟨δ, q, B, K, j, y, ω, h_toda⟩ := exists_isTodaCancellation_etaClass (A := A)
  -- Every flat `S ⊗ coker gluing` is acyclic for the coefficient, so `h_toda` applies.
  let Θ : Theory (genericTestOver A) := tiltTheory A M h_acyclic_perfect
  have h_acyclic (S : AbFunctor PadicTest) [HasFlatValues S] (n : ℕ) :
      Subsingleton (H (abTensor S (cokernel gluing)) Θ.functor n) :=
    subsingleton_H_cokernel_gluing (F := Θ.functor)
      (fun c ↦ (isCohomEquiv_gluing_tilt c h_acyclic_perfect).right.right) S n
  exact hasLineFormula_of_isTodaCancellation Θ h_toda h_acyclic

end New.Variety

end TiltedLineFormula
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ConstantLineFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The projective line formula over a coefficient `S` with flat values, from a family that contains
η. Let Θ be a theory along g and θ a family of classes on the points of ℙ¹ over g, of degrees `d`,
whose member `θ i` is η (`hθ_eta`). If θ is a Leray–Hirsch basis over `S` (`h_base`) and over
`S ⊗ ℤ[ℙ¹]` (`h_line`), then so is the family (1, η) = `New.Variety.TorsionCoeff.lineBasis`, that
is, the projective line formula holds over `S`. -/
lemma isLerayHirschBasis_lineBasis_of_basis (Θ : Theory g) {I : Type*} {S : AbFunctor C}
  [HasFlatValues S]
    {d : I → ℕ} (θ : ∀ i : I,
      H (restrictAlong (elementsProj (projLineAlong g)) Θ.functor)
        Θ.toTorsionCoeff.onElements.functor (d i))
    (i : I) (hθ_eta : (θ i).toTotalH = Θ.cupClass.toTotalH)
    (h_base : IsLerayHirschBasis θ S)
    (h_line : IsLerayHirschBasis θ ((abTensor.obj S).obj (freeAb (projLineAlong g)))) :
    IsLerayHirschBasis Θ.lineBasis S := by
  classical
  -- By `isLerayHirschBasis_lineBasis_of_injective` it suffices that the product with η is injective
  -- on `S`, and that `x` is such a product as soon as `hx` holds over the points of ℙ¹.
  refine isLerayHirschBasis_lineBasis_of_injective Θ (fun v w hvw ↦ ?_) fun x hx ↦ ?_
  · -- As `θ i` is η, the product `v · η` is the Leray–Hirsch image of the family with `v` at `i`.
    have h_single : lerayHirsch θ S (single i v) = lerayHirsch θ S (single i w) := by
      rw [lerayHirsch_single, lerayHirsch_single, hθ_eta, ← Θ.sliceEquiv_mulClass,
        ← Θ.sliceEquiv_mulClass, hvw]
    exact single_injective i (h_base.injective h_single)
  -- Expand `sliceEquiv x` in the basis θ; the coefficient at `i` is the preimage of `x`.
  obtain ⟨w, hw⟩ := h_base.surjective (sliceEquiv x)
  -- On ℙ¹ × ℙ¹ the product with η in the second factor commutes with each `θ j`, and `hx` turns
  -- the result into the image of the family with `x` at `i`.
  have h_prod :
      lerayHirsch θ _ (w.mapRange (Θ.mulClass (etaClass g).toTotalH) (map_zero _)) =
        lerayHirsch θ _ (single i x) := by
    refine (lerayHirsch_naturality θ _ (fun _ _ ↦ Θ.mulClass_naturality ..) w).trans ?_
    rwa [lerayHirsch_single, map_restrictAlong_etaClass, hw, hθ_eta]
  -- By `h_line` the two families agree; their coefficients at `i` give the preimage `w i` of `x`.
  have h_coeff : w.mapRange (Θ.mulClass (etaClass g).toTotalH) (map_zero _) = single i x :=
    h_line.injective h_prod
  have h_coeff_i : Θ.mulClass (etaClass g).toTotalH (w i) = x := by
    simpa using DFunLike.congr_fun h_coeff i
  exact ⟨w i, h_coeff_i⟩

/-! ### Tests over an algebraically closed field -/

end

/-! ### A valuation ring as a test over itself -/

/-! ### The projective line formula over a valuation ring -/
-- Without the seal, unification unfolds these two functors and runs out of heartbeats.
seal locConstCoeff projLine in
/-- If every non-zero element of A is a unit in every test g(d) (so every g(d) lies over the generic
point of A) and `New.Variety.etaOneClass` vanishes at the residue field of A at its generic point
(`residueTest (TestOver.ofSelf A) ⊥`, with A seen as a test over itself), then y · η = 0 over the
points of ℙ¹ for every class y of M on the point; here y · η is the Leray–Hirsch map of (1,
η) = `New.Variety.TorsionCoeff.lineBasis` at (y at `false`, 0). -/
lemma lerayHirsch_lineBasis_single_false_eq_zero_of_etaOneClass_eq_zero {C : Type _} [Category C]
    {ℓ : ℕ} (A : Type) [CommRing A] {g : C ⥤ TestOver A} [InvertsPrime A ℓ] [PreValuationRing A]
    (hg : ∀ d : C, ∀ a ≠ (0 : A), IsUnit (algebraMap A (g d).obj a)) (M : TorsionCoeff g)
    (h_generic : etaOneClass (ℓ := ℓ) (residueTest (TestOver.ofSelf A) ⊥).right = 0)
    (y : TotalH (freeAb.obj (onePointFunctor C)) M.functor) :
    lerayHirsch M.lineBasis (freeAb (onePointFunctor C)) (Finsupp.single false y) = 0 := by
  -- The residue field at the generic point maps to every `g d`, naturally in `d`.
  let toTest (d : C) : (residueTest (TestOver.ofSelf A) ⊥).right ⟶ g.obj d :=
    ⟨ofHom (ResidueField.liftₐ _ structureMap.hom bot_le (hg d))⟩
  have h_natural {d d' : C} (f : d ⟶ d') : toTest d ≫ g.map f = toTest d' := by
    -- Both are `A`-algebra maps out of the residue field; such maps agree on the image of `A`.
    ext1
    refine congrArg ofHom (ResidueField.algHom_ext ?_)
    ext
  let u : onePointFunctor C ⟶ g ⋙ reprBy (residueTest (TestOver.ofSelf A) ⊥).right :=
    sectionMap ⟨fun d ↦ ULift.up (toTest d), fun f ↦ congrArg ULift.up (h_natural f)⟩
  -- Every class on the point is the value at 1 of some `T`
  -- (`pullbackAlong_oneLocConst_surjective`); then y · η is `etaOneClass` at the generic point,
  -- pulled back along `u`, composed with `T`.
  obtain ⟨T, rfl⟩ := M.pullbackAlong_oneLocConst_surjective y
  rw [lerayHirsch_single, map_comp_assoc, map_homClass]
  -- `erw`: the goal has `pullbackAlong oneLocConst` only after unfolding the restriction of
  -- `oneLocConst` to the points of ℙ¹.
  erw [← comp_pull_etaOneClass_eq_pullbackAlong_oneLocConst u, h_generic]
  simp

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.GoodPairs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.New.Variety.relFreeAb end GRHReadable.New.Variety.relFreeAb
namespace GRHReadable.New.Variety.testSpec end GRHReadable.New.Variety.testSpec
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

open _root_.IsLocalization _root_.IsLocalization.Away _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra in
/-- Let `L` be a localization of `T` away from `a`. Then the functor of points of `L` on tests over
`A` is isomorphic to the unit locus `testUnitLocus a` of `a` in Spec `T`. -/
lemma testUnitLocus.nonempty_testSpec_iso_of_isLocalization_away (a : T) (L : Type) [CommRing L]
    [Algebra A L] [Algebra T L] [IsScalarTower A T L] [Away a L] :
    Nonempty (testSpec A L ≅ (testUnitLocus a).toFunctor) :=
  -- The universal property of the localization: a map out of `L` is the same as a map out of `T`
  -- that sends `a` to a unit.
  ⟨NatIso.ofComponents fun c ↦ Equiv.toIso
    { toFun φ := ⟨⟨ofHom (algHom A T L) ≫ φ.down⟩, (algebraMap_isUnit a).map φ.down.hom⟩
      invFun ψ := ⟨ofHom (liftAlgHom a ψ.property)⟩
      -- Two maps out of `L` that agree on `T` are equal.
      left_inv φ := ULift.down_injective <| CommAlgCat.hom_ext <|
        algHom_ext (.powers a) (AlgHom.ext (lift_eq (S := L) _))
      right_inv ψ := Subtype.ext <| ULift.down_injective <| CommAlgCat.hom_ext <|
        AlgHom.ext fun t ↦ IsLocalization.lift_eq .. }⟩

/-- `nonempty_testSpec_iso_of_isLocalization_away` with `L := Localization.Away a` unless `L` is
given: the functor of points of `L` is isomorphic to the unit locus `testUnitLocus a`. -/
lemma testUnitLocus.nonempty_iso_away (a : T) (L : Type := Localization.Away a) [CommRing L]
    [Algebra A L] [Algebra T L] [IsScalarTower A T L] [IsLocalization.Away a L] :
    Nonempty (testSpec A L ≅ (testUnitLocus a).toFunctor) :=
  testUnitLocus.nonempty_testSpec_iso_of_isLocalization_away a L

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

/-- If `u` is injective on every test, then two points of `E` with the same image under `u` are
equal, so they have the same class and the locus `sameClassLocus u U` is all of `fibreProd u u`;
in particular it is everything Zariski-locally. -/
lemma isZariskiLocallyTop_sameClassLocus_of_injective (u : E ⟶ Y) (U : Subfunctor Y)
    (hu : ∀ c : TestOver A, Function.Injective (u.app c)) :
    IsZariskiLocallyTop (ringOf (𝟭 (TestOver A))) (sameClassLocus u U) := by
  rintro c ⟨⟨a, b⟩, h_image⟩ m hm
  obtain rfl : a = b := hu c h_image
  exact ⟨1, m.one_notMem, fun B f _ ↦ rfl⟩

namespace ComparedTheory

/-! ### Excision and the Thom retraction -/

variable [Algebra A R] (P : StandardEtalePair R)

open _root_.AdjoinRoot _root_.Ideal.Quotient _root_.GRHReadable.New.Variety.testSpec _root_.Finsupp

/-! ### Standard étale charts -/

/-- For a standard étale pair `P = (f, g)` over `R`, the map from `rootPairs P` to `Y × ℙ¹`, where
`Y = Spec (R[X] / f)[1 / g]`, that sends a pair `(y, x)` to `(y, (x - y : 1))`. -/
def rootPairsToProdLine :
    (rootPairs P).toFunctor ⟶
      (testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
        projLineAlong (𝟭 (TestOver A)) where
  app c := ↾fun ⟨(w, ψ), _⟩ ↦ (w, affinePt (asAlgHom ψ.val X - asAlgHom w.val (root _)))
  naturality _ _ f := by
    refine congr(↾fun _ ↦ (_, $(?_)))
    -- `erw`: the component of the map of tests matches `map_affinePt` only after unfolding.
    erw [map_affinePt, map_sub]
    rfl

/-- The map `(y, x) ↦ (y, (x - y : 1))` from `rootPairs P` to `Y × ℙ¹` is injective on every test:
`y` and `x - y` determine `x`. -/
lemma rootPairsToProdLine_app_injective (c : TestOver A) :
    Function.Injective ((rootPairsToProdLine P).app c) := by
  rintro ⟨⟨w, ψ, _⟩, _, hψ⟩ ⟨⟨w', χ, _⟩, _, hχ⟩ h
  obtain rfl : w = w' := congrArg Prod.fst h
  congr
  -- `ψ` and `χ` agree on `R`, and on `X` since `x - y` and `y` determine `x`.
  have h_X : asAlgHom ψ X = asAlgHom χ X := by simpa using affinePt_injective (congrArg Prod.snd h)
  exact ULift.down_injective
    (CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun r ↦ (hψ r).symm.trans (hχ r)) h_X))

/-! ### Principal open sets of affine space and standard étale charts -/

end ComparedTheory

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.SmoothBaseChange
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Let `Y` be over `Spec R` and `A` an `R`-algebra. For any coefficient `F` on test rings, the map
induced by `algToBaseChange`, from the cohomology of the base change `Y_A` to the cohomology of the
points of `Y` on tests over `A` (`New.Variety.TestOver`: test rings with an `A`-algebra structure),
is bijective in every degree. -/
lemma isBijective_algToBaseChange (F : AbFunctor TestRing) :
    (Comparison.restrict (TestOver.toTest A) F).IsBijective
      (freeAbMap (Y := testIncl ⋙ (geomPoints R A).obj Y)
        ((ι _).whiskerLeft (algToBaseChange A Y))) := by
  -- A point `y` of the base change over a test ring `c` includes a ring map `A → c`. The ring `c`
  -- with this algebra structure, with the point of `Y` given by `y`, is universal over `y`.
  refine Comparison.HasUniversalPoints.isBijective fun c y ↦ ?_
  -- The second component of `y`, a ring map `A → c`, makes `c` a test `B` over `A`.
  let algebra_c : Algebra A c.obj := y.val.2.down.hom'.toAlgebra
  let B : TestOver A := ⟨.of A c.obj, c.property⟩
  let x : (ι _ ⋙ algPointsOf A R Y).obj B :=
    ⟨Over.homMk _ (Spec.homEquiv.eq_symm_apply.2 congr($(y.property).down))⟩
  refine ⟨B, x, 𝟙 c, ?_, fun d z f hzf ↦ ?_, ?_⟩
  · -- The point `x` lies over `y`.
    aesop
  · -- The ring map of `f` is a map of `A`-algebras, by the second component of `hzf`.
    have h_commutes (a : A) : f.hom.hom (algebraMap A c.obj a) = algebraMap A d.obj a :=
      congr($(hzf).val.2.down.hom' a).symm
    let g : B ⟶ d := ⟨CommAlg.homOfRingHom _ h_commutes⟩
    -- It carries `x` to `z`, by the first component of `hzf`; it is unique, its ring map being
    -- `f`.
    refine ⟨g, ⟨congrArg _ (Over.OverMorphism.ext congr($(hzf).val.1.down).symm), rfl⟩, ?_⟩
    bound
  · -- On coefficients the comparison is the identity of `F c`.
    change Bijective (F.map (𝟙 c))
    rw [F.map_id]
    exact bijective_id

end BaseChange

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.ComparisonMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- For every N and every y in O_C with p dividing y^N, there is an A_inf-algebra structure on
A_max, satisfying `New.Variety.CrysPeriodAlgebra`, such that (a) ℤ_p acts on A_max through A_inf as
it does directly, (b) the structure map commutes with the action of the monoid
`New.Period.FrobGal` generated by Frobenius and G_p, and (c) the map O_C → A_max/𝔡(A_max) of
`New.Variety.integersToPdQuotient` kills y. -/
lemma exists_crysPeriodAlgebra {N : ℕ} {y : OC} (hy : ↑p ∣ y ^ N) :
    ∃ h : CrysPeriodAlgebra,
      -- (a)
      IsScalarTower ℤ_[p] Ainf Amax ∧
      -- (b)
      (∀ (m : FrobGal) (a : Ainf), m • h.algebraMap a = h.algebraMap (m • a)) ∧
      -- (c)
      integersToPdQuotient y = 0 := by
  -- Let `Ainf` act through `σ = φ ^ max N 3` followed by the usual map to `Amax`.
  -- The usual map sends the ideal `(p, ξ)` into `(p)`, and its powers into the powers of `(p)`.
  have p_dvd_algebraMap_of_mem {a : Ainf} (ha : a ∈ span {↑p, xi}) :
      (p : Amax) ∣ algebraMap Ainf Amax a := by
    simpa using p_pow_dvd_of_mem_pow (n := 1) (by rwa [pow_one])
  let σ : FrobGal := (.ofAdd (N ⊔ 3), 1)
  -- `σ μ = [ε] ^ p ^ max N 3 - 1` lies in `(p, ξ) ^ max N 3`, as `[ε] ≡ 1` modulo `ξ`.
  have h_xi_dvd : xi ∣ teichmuller p epsTilt - 1 := Dvd.intro tau xi_mul_tau
  have hmu : σ • mu ∈ span {↑p, xi} ^ (N ⊔ 3) := by
    simpa [σ, mu, FrobGal.smul_def] using pow_p_pow_sub_mem_of_xi_dvd h_xi_dvd (N ⊔ 3)
  let twisted : Algebra Ainf Amax := compHom Amax (MulSemiringAction.toRingHom FrobGal Ainf σ)
  -- Both `τ` and `μ` divide `μ`, so their images under `σ` become units of B_max.
  let h : CrysPeriodAlgebra :=
    { toAlgebra := twisted
      isCompleteTorsionFree := { regular := .of_ne_zero NeZero.out, complete := {} }
      dvd_xi := p_dvd_algebraMap_of_mem (smul_xi_mem_span σ)
      isUnit_tau := isUnit_smul_of_dvd_mu σ (Dvd.intro_left xi xi_mul_tau)
      p_cube_dvd_mu := p_pow_dvd_of_mem_pow (pow_le_pow_right le_sup_right hmu)
      isUnit_mu := isUnit_smul_of_dvd_mu σ dvd_rfl }
  refine ⟨h, .of_algebraMap_eq fun x ↦ ?_, ?_, ?_⟩
  · -- `σ` fixes `ℤ_[p]`
    rw [compHom_algebraMap_eq]
    aesop
  · -- `σ` is central in `FrobGal`
    simp [σ, compHom_algebraMap_eq, smul_smul, mul_comm]
  · -- Write `y = t♯`; its image is the class of `σ [t]`, which is in `(p, ξ)` since the constant
    -- coefficient `σ t` has untilt `y ^ p ^ max N 3`, a multiple of `y ^ N`, hence of `p`.
    obtain ⟨t, rfl⟩ := untilt_surjective_of_isAbsIntegrallyClosed (p := p) y
    have hσt : σ • (teichmuller p t : Ainf) ∈ span {↑p, xi} := by
      -- Compare constant coefficients, then their untilts; that of `ξ` divides `p`.
      grw [Witt.mem_span_pair_iff, ← untilt_dvd_iff, untilt_constantCoeff_xi_dvd_p, hy]
      simp [σ, untilt_frobGal_smul, smul_teichmuller, pow_dvd_pow,
        (Nat.lt_pow_self Fact.out).le.trans']
    rw [integersToPdQuotient_untilt t]
    exact eq_zero_iff_mem.mpr (mem_of_dvd _ (p_dvd_algebraMap_of_mem hσt) h.p_mem_pdIdeal)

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

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.ComparisonTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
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

set_option backward.isDefEq.respectTransparency false

omit [ThePrime p] [Algebra Ω ℂ_[p]] in
/-- The points of a proper `Y` over `R` on tests over `Ω` have flat base change: the functor is
covered by affine pieces (`isAffinelyCovered_algPointsOf`). -/
lemma hasFlatBaseChange_algPointsOf [InvertsPrime Ω p] (Y : Over (Spec R)) [IsProper Y.hom] :
    HasFlatBaseChange
      (freeAb (ObjectProperty.ι _ ⋙ algPointsOf Ω R Y) : AbFunctor (TestOver Ω)) :=
  (isAffinelyCovered_algPointsOf (·.2.2) Y).hasFlatBaseChange

end New.Variety

/-! ## Finite generation of p-adic cohomology and continuity of the Galois action -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.Periods
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The primitive comparison with period coefficients

The primitive comparison, passed from coefficients modulo `p` to period coefficients. For a `p`-adic
test `c` with ring `R`, let `L` be the ring of locally constant `𝔽_p`-valued functions on
`Spec R[1/p]` (for a test ring `A`, the same ring on `Spec A`; a `p`-adic test gives `A = R[1/p]`).
`New.Variety.primitiveMap` is the natural map of `O♭`-algebras from `O♭ ⊗ L` to the tilt `R♭`; on
`1 ⊗ L` it restricts to `locConstToTilt : L → R♭`, `ℓ ↦ primitiveMap (1 ⊗ ℓ)`. Let `S` be an
`A_inf`-algebra and `K` an `S`-algebra, and let `Ψ` be isomorphic (by `θ`) to the period
coefficients `c ↦ K ⊗ (S ⊗ W(R♭))^`, where `^` is `p`-adic completion.

* `New.Variety.primitivePeriodMap`: the natural map `K ⊗ W(L) → Ψ` induced by
  `New.Variety.primitiveMap`.
* `New.Variety.primitivePeriodMap_isBijective`: this map is bijective on cohomology under several
  conditions. `S` and `K` form a period ring pair, and `K` is flat over `S`. `N` and `N'` have flat
  base change. The cohomology of `N` with coefficients `ℤ_p` is finite over `ℤ_[p]`. The map that
  `New.Variety.primitiveMap` induces on the coefficients `b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪` is bijective on
  cohomology.
* `New.Variety.exists_primitive_period_comparison`: the same, in existential form.

Notions from other files:
* `New.Variety.CoeffCompBijective β α F`: the comparison of cohomology groups along `β` and `α` is
  bijective in every degree for the coefficients `F`.
* `New.Variety.HasFlatBaseChange N`: the cohomology of `N` commutes with flat extension of the
  coefficients.
* `New.Variety.IsPeriodRingPair`: `S` is `p`-torsion-free and `p`-complete, `p` divides the image of
  `ξ` in `S`, and `τ` is a unit in `K`.
* `New.Variety.almostCoeff`: for an `O♭`-module `N`, the functor `b ↦ b ⊗ N ⊗ 𝔪` on `O♭`-algebras,
  `𝔪` the maximal ideal of `O♭`.
* `New.Variety.oFlatLocConst`: the functor from test rings to `O♭`-algebras sending `A` to
  `O♭ ⊗_{𝔽_p} LC(A)`, `LC(A)` the locally constant functions `Spec A → 𝔽_p`.
* `New.Variety.ellAdicCoeff`: the coefficient `ℤ_ℓ` (here `ℓ = p`): a test ring `A` goes to the Witt
  vectors of the ring of locally constant functions `Spec A → 𝔽_ℓ`.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.TensorProduct.AlgebraTensorModule _root_.WittVector _root_.PadicInt _root_.ZMod _root_.GRHReadable.New.Variety.Comparison

variable {p : ℕ} [ThePrime p] {S : Type} [CommRing S] [Algebra Ainf S] [Algebra ℤ_[p] S]
  [IsScalarTower ℤ_[p] Ainf S] (b : Type*) [CommRing b] [Algebra (ZMod p) b]
  (K : Type) [CommRing K] [Algebra S K] [Module.Flat S K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] S K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)

attribute [local instance] GRHReadable.New.Variety.instAlgebraPadicInt_solutions
attribute [local instance] GRHReadable.New.Variety.instIsScalarTowerPadicIntZMod_solutions
/-- For every test ring `A`, the `O♭`-algebra `O♭ ⊗_{𝔽_p} LC(A)` is perfect, and `pFlat` (the class
of `ξ` modulo `p`) is a non-zero-divisor on it. -/
lemma isPerfectTorsionFree_oFlatLocConst (A : TestRing) :
    IsPerfectTorsionFree (oFlatLocConst.obj A) := by
  -- A tensor product over `𝔽_p` of the perfect rings `O♭` and `LC(A)` is perfect.
  refine ⟨perfectRing_tensor (ZMod.natCast_self p) ⟨.of _ OFlat, inferInstance⟩
    ⟨_, perfectRing_locConstAlg _⟩, ?_⟩
  -- `O♭ ⊗ LC(A)` is torsion-free over the domain `O♭`, and `pFlat ≠ 0`.
  exact .of_ne_zero (M := _ ⊗ _) pFlat_ne_zero

end New.Variety
end GRHReadable
end


