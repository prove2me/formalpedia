-- Prove2me | Definitions.hex_1b.hex_a9.Def_GRHReadableT058
-- name    : GRHReadableT058
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:19:59.366318+00:00
-- url     : https://prove2.me/theorems/1ba90140-da6d-551a-8fcb-34ee141f29ab
-- title:
--   Definitions bundle GRHReadableT058 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 67 declarations of that development: 9 definitions, 2 instances and 56 theorems. The definitions and types are `GRHReadable.New.ThetaTori.IsHermitianAction.torsionAction`, `GRHReadable.New.Variety.CutsOutLocus.galoisCover`, `GRHReadable.New.Variety.constMap`, `GRHReadable.New.Variety.snocRel`, `GRHReadable.New.Variety.snocRel.dropLast`, `GRHReadable.New.Variety.snocRel.firstPoint`, `GRHReadable.New.Variety.snocRel.lastPoint`, `GRHReadable.New.Variety.snocRel.split`, `GRHReadable.New.Variety.unimodularSup`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Etale.EllAdicCohomology`, `Lib.Cohomology.Etale.ProperFunctors`, `Lib.Cohomology.Hodge.FixedPointFormula`, `Lib.Cohomology.Hodge.GrothendieckSymbol`, `Lib.Cohomology.PointClass.ProjectiveSpace`, `Lib.General.Geometry.GaloisCovers`, `Lib.PadicComparison.HodgeTate.GenericFibre`, `Lib.Shimura.ArcExtension`, `Lib.Shimura.GoodReduction.GaussSums`, `Lib.Shimura.GoodReduction.MultiplicativeNorm`, `Lib.Shimura.GoodReduction.TorsionSizes`, `Lib.Shimura.ThetaModuli.PELThetaTori`, `Lib.Shimura.ThetaNormality.NormalGeneration`, `Lib.Shimura.Uniformisation.HolomorphicFamilies`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT034`, `GRHReadableT035`, `GRHReadableT038`, `GRHReadableT039`, `GRHReadableT040`, `GRHReadableT041` and `GRHReadableT042` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT072`, `GRHReadableT073`, `GRHReadableT074` and `GRHReadableT075`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_98.hex_7a.Def_GRHReadableT034
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_3a.hex_a5.Def_GRHReadableT038
import Definitions.hex_a0.hex_10.Def_GRHReadableT039
import Definitions.hex_10.hex_d5.Def_GRHReadableT040
import Definitions.hex_04.hex_0d.Def_GRHReadableT041
import Definitions.hex_9e.hex_b7.Def_GRHReadableT042

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.EllAdicCohomology
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# ℓ-adic cohomology with its Galois action; finiteness and bijectivity from coefficients mod ℓ

`ℓ`-adic cohomology is defined as `Ext` on test rings, with coefficients in the Witt vectors of the
locally constant `𝔽_ℓ`-valued functions on the spectrum.

* `New.Variety.ellAdicCoeff`: the coefficient `ℤ_ℓ`; `New.Variety.ellAdicPull`: pull-back on
  cohomology, over `ℚ_ℓ`.
* `New.Variety.ellAdicCohom`, `New.Variety.ellAdicCohom.galoisAction`: cohomology of the base change
  to `Ω`, and the action of `Γ`.
* `New.Variety.exists_ellAdicCoeff_modShortExact_pow`,
  `New.Variety.exists_ellAdicCoeff_modShortExact`: reduction modulo `ℓ ^ k` and `ℓ`; completeness.
* `New.Variety.finite_H_ellAdicCoeff`, `New.Variety.IsCohomEquiv.bijective_ellAdicPull`: finiteness
  and bijectivity lift from `𝔽_ℓ`.

Notions from other files:
* `New.Variety.ModShortExact`: `ModShortExact a q` says that `0 → Φ → Φ → G → 0`, formed by
  multiplication by `a` and by `q`, is short exact.
* `New.Variety.TestRing`: The category of test rings (`New.Variety.IsTest`), as a full subcategory
  of commutative rings; `New.Variety.testIncl` is its inclusion functor.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits`, `Lib.PadicComparison.Completion` and
`Lib.PadicComparison.Primitive.ComparisonTheorem` for sources.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.LocallyConstant _root_.WittVector _root_.GRHReadable.Function _root_.Function _root_.AddCommGrpCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Pi _root_.CategoryTheory.Pi

variable {ℓ : ℕ} [ThePrime ℓ] {n : ℕ} (R : CommRingCat)
  (Ω : Type) [CommRing Ω] [Algebra R Ω]
  (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

/-! ### Definitions -/

/-- Pull-back along a map `f : X ⟶ Y` of `R`-schemes commutes with the action of `Γ`. -/
lemma ellAdicCohom.map_galoisAction {X Y : Over (Spec R)} (f : X ⟶ Y) (g : Γ)
    (x : ((ellAdicCohom R Ω n).obj (Opposite.op Y))) :
    (ellAdicCohom R Ω n).map f.op (galoisAction R Ω Γ Y n g x) =
      galoisAction R Ω Γ X n g ((ellAdicCohom R Ω n).map f.op x) := by
  -- both sides are pull-backs along a composite, and the two composites are the same map (the two
  -- composites have the same type only after unfolding `geomPoints`)
  repeat erw [ellAdicPull.comp, ← freeAb.map_comp]
  rfl

/-! ### Comparison with finite coefficients -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.ProperFunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instEmbeddedNumberFieldOfNumberFieldOfAlgebraΩ _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsCyclotomicExtensionSingletonNatSetRatSubtypeΩMemIntermediateFieldCycloField _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local-to-global principle, density criteria and proper functors for cohomology on test rings

This file studies the cohomology `Hⁿ(Y) = Extⁿ(ℤ[Y], F)` of set-valued functors `Y` on rings,
computed on test rings, with `F = New.Variety.locConstCoeff Λ` the locally constant `Λ`-valued
functions. Two criteria for density, for affine maps and for finitely many affine subfunctors, are
tested on points in valuation rings of algebraically closed fields.

## Main definitions and results

* `New.Variety.IsTestCohomEquiv.of_connected`: the local-to-global principle. A map
  `u : X ⟶ Y` that induces isomorphisms on cohomology (`New.Variety.IsTestCohomEquiv`) over every
  connected piece of `Y` induces them over `Y`. This needs `X` and `Y` cohomologically continuous
  (`New.Variety.IsCohomContinuous`). The pieces are loci `U a` of a zero-locus family `U` with
  `U (span {e}) ⊔ U (span {1 - e})` dense for every idempotent `e`.
* `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts`: an affine map that is onto on such points
  has dense image.
* `New.Variety.IsCohomDense.of_affine_cover`: `U` is dense if each such point lies in one of
  finitely many affine subfunctors whose points in test rings belong to `U`.
* `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`: a map of proper functors, onto on
  geometric points, has dense image (`New.Variety.IsCohomDense`) for locally constant coefficients
  `New.Variety.locConstCoeff Λ`.
* A density criterion for finitely many maps `P i : Y ⟶ Z` into a proper functor:
  `New.Variety.IsProperOver.isCohomDense_of_coincidences`. It is
  `New.Variety.IsCohomDense.of_affine_cover` for the closed loci on which prescribed pairs of the
  maps agree.
* `New.Variety.ellAdicCohom.transfer`: let `c : W ⟶ Y` be a Galois covering of proper schemes with
  finite group `Δ`. Then the `ℓ`-adic cohomology of `Y` embeds in that of `W` and reaches all
  `Δ`-invariant classes.

Notions from other files:
* `New.Variety.IsRelAffine`: The property of a map X → Y of set-valued functors on rings that its
  pull-back along every point h_A → Y is representable, of the form h_B → h_A.
* `New.Variety.IsCohomDense`: The subfunctor U of Y is dense for F: for every point h_A → Y, the
  inclusion of the preimage of U in h_A is an equivalence for F.
* `New.Variety.reprBy`: The functor h_A = Hom(A,−) represented by the object A.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.IsProperOver`: The functor Z on rings is proper over D: its diagonal is closed, and
  it satisfies a valuative criterion for valuation rings of algebraically closed fields.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.Cohomology.ProperBaseChange.Theorem` for
sources.
-/

/-!
## Zorn's lemma, Mayer–Vietoris and reduction to connected pieces

The local-to-global principle is proved by Zorn's lemma over the ideals of a ring `R` and by
Mayer–Vietoris for subfunctors `U, V ≤ W` of a set-valued functor `Y` with `U ⊔ V` dense in `W`.
Here `U.whisker testIncl` is `U` restricted to test rings, `homOfLe h` is the inclusion map given
by `h : U ≤ W`, and `TestCohomology.map Λ f n` is the pull-back `Hⁿ(W) → Hⁿ(U)` along `f`.
-/

/-!
## Density criteria tested on points in valuation rings

Each local ring of a test ring is a valuation ring of an algebraically closed field
(`New.Variety.IsTest.exists_valuationSubring_atPrime`). This is why it suffices to test the
criteria on points in such valuation rings.
-/

/-!
## Proper functors on rings: base change, dense images, continuity

Formal properties of proper functors on rings. `New.Variety.IsProperOver s`, for `s : Z ⟶ reprBy D`,
says that equality of two points is cut out by an ideal (`diagonal_closed`), and that one point of
`Z` specialises to every geometric point whose structure map lands in a valuation ring, through that
ring (`valuative_cover`).
-/

/-! ## Density of subfunctors holding the points that keep the coincidences at a geometric point -/

/-! ## Transfer for Galois coverings -/

section Transfer

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Fintype _root_.GRHReadable.Set _root_.Set

attribute [local instance low] Fintype.ofFinite

/-- Let `c : W ⟶ Y` be a Galois covering of proper `R`-schemes (`IsGaloisCovering`: `Δ` acts on `W`
over `Y` through `a`, `c` is onto, and `Δ` acts simply transitively on fibres over fields of
characteristic zero), and `Ω` the fixed algebraic closure of `ℚ` as an `R`-algebra. After base
change to `Ω` (`geomPoints`), `c` has dense image for locally constant `Λ`-valued coefficients. -/
lemma New.Variety.IsGaloisCovering.hasCohomDenseImage_geomPoints {R : CommRingCat}
    [Algebra R Ω] {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ →* End W}
    [IsProper W.hom] [IsProper Y.hom] (h : IsGaloisCovering c a) (Λ : Ab.{0}) :
    HasCohomDenseImage Λ ((geomPoints R Ω).map c) := by
  -- `W`, `Y` are proper, so it suffices that `c` is onto on geometric points.
  refine ((isProperOver_pointsToBase _).baseChange _).hasCohomDenseImage_of_surjective
    ((isProperOver_pointsToBase _).baseChange _) fun k _ _ ⟨⟨⟨y_pt⟩, ω⟩, hy⟩ ↦ ?_
  -- lift the scheme point `y_pt` of `Y` to a point `x` of `W`, and keep the map `ω` out of `Ω`
  obtain ⟨x, hx⟩ : ∃ x : Spec (CommRingCat.of k) ⟶ W.left, x ≫ c.left = y_pt :=
    exists_point_over _ (h.surjective.surj _)
  have h_over : x ≫ W.hom = y_pt ≫ Y.hom := by simp [← hx]
  have h_base : (pointsToBase W.hom).app (CommRingCat.of k) ⟨x⟩ =
      (pointsToBase Y.hom).app (CommRingCat.of k) ⟨y_pt⟩ :=
    congr(ULift.up (Spec.preimage $h_over))
  exact ⟨⟨(⟨x⟩, ω), h_base.trans hy⟩, Subtype.ext (Prod.ext (congrArg ULift.up hx) rfl)⟩

/-- Let `c : W ⟶ Y` be a Galois covering of `R`-schemes with finite group `Δ` and `W` proper. After
base change to `Ω` (`geomPoints`), the pairs in `W ×_Y W` whose `Δ`-orbits agree up to a permutation
of `Δ` (`permutedPairs`) are dense, for locally constant `Λ`-valued coefficients. -/
lemma New.Variety.IsGaloisCovering.isCohomDense_permutedPairs {R : CommRingCat}
    [Algebra R Ω] {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ →* End W}
    [IsProper W.hom] (h : IsGaloisCovering c a) (Λ : Ab.{0}) :
    IsCohomDense (locConstCoeff Λ)
      (permutedPairs (fun g : Δ ↦ mapOnTests ((geomPoints R Ω).map (a g).asHom))
        (mapOnTests ((geomPoints R Ω).map c))) := by
  -- It suffices to treat points `x` in which the `g (x i)` keep the coincidences of the
  -- `g (z i)` for a geometric point `z` of `W ×_Y W`. Now `z 1 = d (z 0)` for some `d ∈ Δ`,
  -- so `g (z 1) = (g * d) (z 0)`, the same holds for `x`, and `· * d` permutes `Δ`.
  refine ((isProperOver_pointsToBase _).baseChange _).isCohomDense_of_coincidences
    (fun g : Fin 2 × Δ ↦
      cech.proj ((geomPoints R Ω).map c) 1 g.fst ≫ (geomPoints R Ω).map (a g.snd).asHom)
    fun {k} _ _ z B x hx ↦ ?_
  -- the scheme points `z₀ z₁` of `W` of the two components of `z`, which lie over one point of
  -- `Y` and carry the same map out of `Ω`
  set z₀ : Spec (CommRingCat.of k) ⟶ W.left := (z.val 0).val.fst.down
  set z₁ : Spec (CommRingCat.of k) ⟶ W.left := (z.val 1).val.fst.down
  have h_over : z₀ ≫ c.left = z₁ ≫ c.left := congr($(z.property 0 1).val.fst.down)
  have h_ω : (z.val 0).val.snd = (z.val 1).val.snd := congr($(z.property 0 1).val.snd)
  have h_charZero : CharZero k := (z.val 0).val.snd.down.hom.toAlgebra.charZero_of_charZero
  obtain ⟨d, hd, -⟩ : ∃! d : Δ, z₀ ≫ (a d).asHom.left = z₁ := h.torsor k z₀ z₁ h_over
  have h_mul (g : Δ) : z₀ ≫ (a (g * d)).asHom.left = z₁ ≫ (a g).asHom.left := by
    rw [map_mul, End.mul_def, Over.comp_left, ← Category.assoc, hd]
  refine ⟨Equiv.mulRight d, fun g ↦ ?_⟩
  -- at `z`, the maps indexed by `(0, g * d)` and `(1, g)` agree, hence also at `x`
  have h_z : ((geomPoints R Ω).map (a (g * d)).asHom).app _ (z.val 0) =
      ((geomPoints R Ω).map (a g).asHom).app _ (z.val 1) :=
    Subtype.ext (Prod.ext (congrArg ULift.up (h_mul g)) h_ω)
  exact (hx (0, g * d) (1, g) h_z).symm

open _root_.GRHReadable.TensorProduct _root_.TensorProduct in
/-- Let `c : W ⟶ Y` be a Galois covering of proper `R`-schemes with finite group `Δ` acting through
`a` (`IsGaloisCovering`: `Δ` acts over `Y`, `c` is onto, and `Δ` acts simply transitively on the
fibres over fields of characteristic zero), `Ω` the fixed algebraic closure of `ℚ` as an `R`-algebra
and `ℓ` a prime. Then pull-back along `c` on `ℓ`-adic cohomology `ellAdicCohom R Ω n` is (a)
injective, and (b) every class on `W` fixed by `Δ` lies in its image. -/
lemma New.Variety.ellAdicCohom.transfer {R : CommRingCat} [Algebra R.carrier Ω]
    {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* End W} [IsProper W.hom]
    [IsProper Y.hom] (h : IsGaloisCovering c a) (ℓ : ℕ) [ThePrime ℓ] (n : ℕ) :
    Function.Injective ((ellAdicCohom (ℓ := ℓ) R Ω n).map c.op) ∧
    ∀ y : (ellAdicCohom (ℓ := ℓ) R Ω n).obj (Opposite.op W),
      (∀ g : Δ.toGrp, (ellAdicCohom (ℓ := ℓ) R Ω n).map (a g).asHom.op y = y) →
        y ∈ range ((ellAdicCohom (ℓ := ℓ) R Ω n).map c.op) := by
  -- On the free abelian functors of points, `exists_transfer_map` factors `c = m ≫ l` and
  -- `∑ g = m ≫ ν` with `ν ≫ c = |Δ| • l`. Two density conditions make `l^*` bijective; then
  -- `N = |Δ|⁻¹ ν^*` has `N ∘ c^* = l^*`, and `m^* ∘ N` is the average over `Δ`.
  -- each element of `Δ` acts over `Y`
  have h_comm (g : Δ.toGrp) :
      (geomPoints R Ω ⋙ onTests).map (a g).asHom ≫ (geomPoints R Ω ⋙ onTests).map c =
        (geomPoints R Ω ⋙ onTests).map c := by
    rw [← Functor.map_comp, h.comp_eq g]
  obtain ⟨Q, m, l, ν, h_ml, h_mν, h_νc, h_eqv⟩ := exists_transfer_map h_comm
  dsimp [ellAdicCohom] at *
  -- By `h_eqv`, `l` is an equivalence for `𝔽_ℓ`-coefficients, as two subfunctors are dense: the
  -- image of `c`, and the pairs in `W ×_Y W` whose `Δ`-orbits agree up to a permutation.
  have h_bij : Function.Bijective (ellAdicPull (ℓ := ℓ) n l) :=
    (h_eqv (locConstCoeff ⟨ZMod ℓ⟩) (h.hasCohomDenseImage_geomPoints _)
      (h.isCohomDense_permutedPairs _)).bijective_ellAdicPull
  let N : ℚ_[ℓ] ⊗[ℤ_[ℓ]] H (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj W)) ellAdicCoeff n →ₗ[ℚ_[ℓ]]
      ℚ_[ℓ] ⊗[ℤ_[ℓ]] H Q ellAdicCoeff n :=
    (card Δ : ℚ)⁻¹ • ellAdicPull n ν
  have h_left
      (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]] H (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y)) ellAdicCoeff n) :
      N (ellAdicPull n (freeAb.map (mapOnTests ((geomPoints R Ω).map c))) x) =
        ellAdicPull n l x := by
    simp [N, ellAdicPull.comp, ← Nat.cast_smul_eq_nsmul ℚ, h_νc]
  refine ⟨fun x x' hx ↦ h_bij.injective ?_, fun y hy ↦ ?_⟩
  · -- `l^* x = N (c^* x) = N (c^* x') = l^* x'`
    exact (h_left x).symm.trans ((congrArg N hx).trans (h_left x'))
  obtain ⟨x, hx⟩ : N y ∈ range (ellAdicPull n l) := h_bij.surjective (N y)
  -- `c^* x = m^* (l^* x) = m^* (N y)` is the average of the `g^* y = y`
  have h_pull : ellAdicPull n m (ellAdicPull n l x) = ellAdicPull n (m ≫ l) x :=
    ellAdicPull.comp m l x
  rw [h_ml] at h_pull
  refine ⟨x, h_pull.symm.trans ?_⟩
  have hy_fixed : ∀ g : Δ.toGrp,
      ellAdicPull n (freeAb.map (testIncl.whiskerLeft ((geomPoints R Ω).map (a g).asHom))) y =
        y := hy
  simp [N, ellAdicPull.comp, ← Nat.cast_smul_eq_nsmul ℚ, hx, h_mν, hy_fixed]

end Transfer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.GrothendieckSymbol
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.witnessed end GRHReadable.New.Variety.witnessed
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Grothendieck's symbol [dT/T], cut-out loci and Hodge classes of points

Let `k` be a field (of characteristic zero for `symbolClass_succ`). Spaces are functors `X` from
`k`-algebras to sets. `New.Variety.HodgeH (relFreeAb U) d` is the Hodge cohomology of `X` relative
to a subfunctor `U`, and `New.Variety.offPoints s` is the complement of a set `s` of `k`-points;
`ComesFromPoints s K x` says that `x ∈ X(K)` is the image of some `z ∈ s`. Grothendieck's symbol
`New.Variety.symbolClass` is a class in the Hodge cohomology of affine d-space relative to the
complement of the origin. `[dg / g]` denotes its pull-back along a tuple of functions `g`.

## Main definitions and results

* `New.Variety.CutsOutLocus X P x f` says that the elements `f i` of `R` cut out the locus of
  `Spec R` where the point `x` of `X(R)` satisfies `P`.
* `New.Variety.symbolClass`: the class, given by the cocycle (v, l_1, …, l_d) ↦ det(l) · dT(v).
* `New.Variety.symbolClass_transformation`: the transformation law between the pull-backs along two
  tuples.
* `New.Variety.symbolClass_succ`: the class in degree d + 1 restricts to the product of the classes
  in degrees d and 1.
* `New.Variety.IsPointSum`: near each `z ∈ s`, a relative class is `n z • [dg / g]` for functions
  `g` that cut out `z`; `New.Variety.pointClass` is the image of a chosen class of multiplicity `1`.
* `New.Variety.IsPointSum.map_eq_smul_pointClass`, `New.Variety.IsPointSum.map_eq_sum_pointClass`:
  on a separated `X`, a class with support in a finite set `s` and multiplicities `n` maps to
  `∑ z ∈ s, n z • pointClass d z`. The proof is by excision for one point and by Mayer–Vietoris for
  several.

Notions from other files:
* `New.Variety.unimodular`: The subfunctor of affine d-space of vectors whose entries generate the
  unit ideal.
* `New.Variety.pointMap`: The map Hom(A, −) → Y given by a point y of Y(A) (Yoneda).
* `New.Variety.IsSeparatedFunctor`: X is separated: for x, y in X(A) there is an ideal J of A such
  that φ: A → B makes x and y equal exactly when φ kills J.
* `New.Variety.HodgeTest`: a test for Hodge cohomology over k, namely a commutative k-algebra A and
  a finite index set ι, standing for the pair (A, M) with M = A^ι.
* `New.Variety.HodgeTest.sqZeroExt`: The functor sending a pair (A, M) to the square-zero extension
  A ⊕ M, as a k-algebra.
* `New.Variety.hodgeCoeff`: The functor (A, M) ↦ ⋀_A M to abelian groups, the coefficients.
* `New.Variety.EtaleChart`: A chart of X: a k-algebra R with finitely many étale coordinates and a
  point of X(R) that embeds Spec R as an open subfunctor (its image is `a.locus`).
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` and
`Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Functions cutting out a locus of points, and its complement

* `New.Variety.CutsOutLocus.preimage_fieldLocus_not`: the locus where `P` fails at every field point
  pulls back to the locus where `g` is a unimodular vector.
-/

/-!
## Grothendieck's symbol [dT/T] and its product formula

A point v of (A ⊕ M)^d off the origin has a witness: a linear form l ∈ A^d with value 1 on the
A-part of v (`New.Variety.jouanolouRel`). Points with several witnesses turn cocycles into relative
classes. The cocycle condition and the product formula are Laplace expansions
(`New.Variety.sum_minor_eq_mul_det`).

* `New.Variety.symbolClass_one`: in degree 1 the class is the boundary of dT/T.
-/

section GrothendieckSymbol

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.RingHom _root_.TrivSqZeroExt _root_.GRHReadable.Matrix _root_.Matrix _root_.exteriorPower _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.Fin _root_.Matrix.Fin _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.New.Variety.witnessed _root_.GRHReadable.New.Variety.HodgeTest _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.freeAb

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]
  {d : ℕ} {V : HodgeTest k ⥤ Type 1} (f : V ⟶ HodgeTest.sqZeroExt ⋙ affineSpace k d)

/-! ### Witnesses and the cocycle of the symbol -/

variable {R : Subfunctor (V ⊗ CategoryTheory.Functor.mk (·.baseAlg) (·.fst) ⋙ affineSpace k d)}
  (ω : freeAb.obj V ⟶ hodgeCoeff) {c : HodgeTest k}

section

variable (k : Type) [Field k] (d : ℕ)

/-! ### Product formula -/

/-- The subfunctor of 𝔸^d × 𝔸^1 of the pairs (v, x) in which v or x is unimodular, that is, has
entries that generate the unit ideal. -/
abbrev unimodularSup : Subfunctor (affineSpace k d ⊗ affineSpace k 1) :=
  (unimodular (d := d)).preimage
      (CartesianMonoidalCategory.fst (affineSpace k d) (affineSpace k 1)) ⊔
    (unimodular (d := 1)).preimage
      (CartesianMonoidalCategory.snd (affineSpace k d) (affineSpace k 1))

/-- If v or x is unimodular, then so is the tuple (v, x) ∈ 𝔸^(d+1) obtained by appending x to v:
the entries of v, and the entry of x, are among its entries. -/
lemma unimodularSup_le_preimage_snoc :
    unimodularSup k d ≤ unimodular.preimage (affineSpace.snoc k d) := by
  rintro A ⟨v, x⟩ (hv | hx)
  · refine eq_top_mono (span_mono ?_) hv
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, snoc_castSucc (α := fun _ ↦ A) (x.down 0) v.down i⟩
  · refine eq_top_mono (span_mono ?_) hx
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨last d, snoc_last (α := fun _ ↦ A) (x.down 0) v.down⟩

/-- For a test (A, M) and a pair (v, x) ∈ 𝔸^d × 𝔸^1 with entries in A ⊕ M, the subfunctor of the
pairs ((v, x), l) in which l ∈ A^(d+1) has dot product 1 with the A-part of the tuple (v, x) and
the last entry of l is 0 unless x is unimodular. -/
abbrev snocRel :
    Subfunctor ((sqZeroExt ⋙ (affineSpace k d ⊗ affineSpace k 1 : CommAlg k ⥤ Type 1)) ⊗
      ((.mk (·.baseAlg) (·.fst) : HodgeTest k ⥤ CommAlg k) ⋙ affineSpace k d.succ)) :=
  jouanolouRel (sqZeroExt.whiskerLeft (affineSpace.snoc k d)) ⊓
    { obj c := {p | p.fst.snd ∈ (unimodular.whisker sqZeroExt).obj c ∨ p.snd.down (last d) = 0}
      map φ _ hx := hx.imp ((unimodular.whisker sqZeroExt).map φ ·) fun h_last ↦ by
        simpa using! congrArg φ.fst h_last }

end

section

variable {k : Type} [Field k] {d : ℕ} {c : HodgeTest k}

/-- Let V be a functor from tests to sets, G a subfunctor, x a point of V over the test c, and [x]
its class in ℤ[V]/ℤ[G]. For a and b in an abelian group B, a ⊗ [x] = b ⊗ [x] as soon as x ∉ G
implies a = b, since [x] = 0 when x ∈ G. -/
lemma relFreeAb.tmul_mk_congr {V : HodgeTest k ⥤ Type 1} {c : HodgeTest k} {G : Subfunctor V}
    {B : Ab.{1}} {x : V.obj c} {a b : B} (h_eq : x ∉ G.obj c → a = b) :
    a ⊗ₜ[ℤ] relFreeAb.mk G x = b ⊗ₜ[ℤ] relFreeAb.mk G x := by
  by_cases hx_mem : x ∈ G.obj c
  · simp [relFreeAb.mk_eq_zero hx_mem]
  · rw [h_eq hx_mem]

/-- The first d coordinates v of a point (v, x) ∈ 𝔸^d × 𝔸^1 with m witnesses for `snocRel`. -/
abbrev snocRel.firstPoint {m : ℕ} (t : (witnessed (snocRel k d) m).obj c) :
    (sqZeroExt ⋙ affineSpace k d).obj c :=
  t.val.fst.fst

/-- The last coordinate x of a point (v, x) ∈ 𝔸^d × 𝔸^1 with m witnesses for `snocRel`. -/
abbrev snocRel.lastPoint {m : ℕ} (t : (witnessed (snocRel k d) m).obj c) :
    (sqZeroExt ⋙ affineSpace k 1).obj c :=
  t.val.fst.snd

/-- Let t be a point (v, x) with m witnesses for `snocRel`. If x is not unimodular, the last entry
of each witness is 0, and dropping it gives m witnesses for v. -/
def snocRel.dropLast {m : ℕ} (t : (witnessed (snocRel k d) m).obj c)
    (hx : lastPoint t ∉ (unimodular.whisker sqZeroExt).obj c) :
    (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) m).obj c :=
  ⟨(firstPoint t, fun i ↦ ⟨init (t.val.snd i).down⟩), fun i ↦ by
    have h_last : (t.val.snd i).down (last d) = 0 := (t.property i).right.resolve_left hx
    simpa [h_last] using! (sum_univ_castSucc _).symm.trans (t.property i).left⟩

end

section

variable (k : Type) [Field k] (d : ℕ)

open scoped _root_.Classical in
/-- The map of chains that sends a point (v, x) with m witnesses l for `snocRel` to
(v, init l) ⊗ [x], where init l drops the last entry of each witness and [x] is the class of x in
ℤ[𝔸^1]/ℤ[unimodular points]. It is 0 when x is unimodular. -/
def snocRel.split (m : ℕ) : freeAb.obj (witnessed (snocRel k d) m) ⟶
    (abTensor.flip.obj (relFreeAb ((unimodular (d := 1)).whisker sqZeroExt))).obj
      (freeAb.obj (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) m)) :=
  desc
    (fun c t ↦
      (if hx : lastPoint t ∈ (unimodular.whisker sqZeroExt).obj c then 0 else .of (dropLast t hx))
        ⊗ₜ relFreeAb.mk (unimodular.whisker sqZeroExt) (lastPoint t))
    fun _ _ φ t ↦ relFreeAb.tmul_mk_congr fun hx ↦ by
      erw [dite_eq_right hx, dite_eq_right fun h ↦ hx ((unimodular.whisker sqZeroExt).map φ h)]
      rfl

/-- The maps `snocRel.split` commute with reindexing the witnesses along g : Fin m → Fin n. -/
lemma snocRel.reindexWitness_comp_split (m n : ℕ) (g : Fin m → Fin n) :
    freeAb.map (reindexWitness (snocRel k d) g) ≫ split k d m =
      split k d n ≫ (abTensor.flip.obj (relFreeAb (unimodular.whisker sqZeroExt))).map
        (freeAb.map (reindexWitness (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) g)) := by
  refine hom_ext fun c t ↦ relFreeAb.tmul_mk_congr fun hx ↦ ?_
  -- For `x` not unimodular, both sides are `dropLast` of the reindexed point.
  rw [dite_eq_right hx, dite_eq_right (show lastPoint t ∉ (unimodular.whisker sqZeroExt).obj c
    from hx)]
  rfl

end

end GrothendieckSymbol

/-! ## Point classes, excision and classes supported at finitely many points -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.FixedPointFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.relFreeAb end GRHReadable.New.Variety.relFreeAb
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Reduced coincidences and the fixed point formula in Hodge cohomology

Let `W`, `X` be functors from `k`-algebras to sets (`New.Variety.CommAlg k ⥤ Type 1`), standing for
schemes, and let `u c : W ⟶ X` be two maps. A coincidence is a point `x` of `W` with `c x = u x`.
The file proves the fixed point formula in Hodge cohomology `Hdg^d(W)`, that is
`HodgeH (freeAb.obj W) d`, computed on square-zero extensions `A ⊕ M`: a pulled-back diagonal class
is a sum of point classes `New.Variety.pointClass d w` over the coincidences, weighted by Jacobian
determinants. If `k` is algebraically closed, `X` is separated, every `k[ε]`-valued coincidence is
constant and finitely many charts of `W` contain all field-valued coincidences, then the
coincidences form a finite set of rational points, which carry these local terms.

## Main definitions and results

* `New.Variety.ConstIfCoincident`, `New.Variety.IsCoincidenceSet`: reduced coincidences, and a
  finite set of rational points that lists them all.
* `New.Variety.HasJacobianRatio`: the local term, the determinant of `(t du - dc) (du - dc)⁻¹`.
* `New.Variety.IsTangentPoly.hasJacobianRatio_eval_div`: a tangent polynomial `P` with `P 1 ≠ 0`
  gives this term as `P t / P 1`; by `New.Variety.IsTangentPoly.constIfCoincident` the coincidences
  at that point are then reduced.
* `New.Variety.scaledGraph`: the graph of `(u, c)` twisted by the scaling of `M` by `t` in the first
  factor.
* `New.Variety.exists_diagonal_local_terms`: the class `δ` of the diagonal, pulled back along this
  twisted graph, is `∑ n w • pointClass d w` over the coincidences `w` of `u` and `c`, where `n w`
  is the determinant of a matrix `N` with `t du - dc = N (du - dc)` at `w`
  (`New.Variety.HasJacobianRatio`).
* `New.Variety.IsPointSum.cup_pointClass`: the external product of the class of a point of `X` and
  the class of a point of a curve is the class of the product point.

Notions from other files:
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.
* `New.Variety.symbolClass`: The Grothendieck symbol [dT/T] in Hdg^d(𝔸^d, 𝔸^d ∖ 0); its pull-back
  along a tuple f of functions is the symbol [df/f].
* `New.Variety.IsPointSum`: A relative class has multiplicity n z at each z in s: on some chart
  containing z it restricts to n z times the symbol [dg / g] of functions g that cut out z.
* `New.Variety.IsTangentPoly`: at a point `y ∈ W(k)`, the tangent map `dc` on the tangent space of
  dimension `d` is injective, `du = dc ∘ B`, and `P t = P 0 * det (1 - t B)`.
* `New.Variety.HasAtlas`: X is separated and has finitely many charts, each with exactly d étale
  coordinates, that contain every field-valued point.
* `New.Variety.offPoints`: for a set s of k-points of X, the subfunctor of the points none of whose
  values in fields comes from s.
* `New.Variety.exteriorAlg`, `CategoryTheory.Functor.mulPairing`: the exterior algebra ⋀_A M of a
  pair (A, M), and the pairing given by its multiplication (the wedge product of coefficients in the
  cup product).
* `New.Variety.freeAb.prod`: for set-valued functors X, Y, the map ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y], [(x,
  y)] ↦ [x] ⊗ [y].

## Relation to the literature

Known result: the fixed point formula in Hodge cohomology, with local terms computed by
Grothendieck symbols. Here the setting is characteristic 0 and smooth separated varieties with a
finite atlas, with cohomology taken as Ext of functors. The class of the diagonal and Künneth
surjectivity for X×X are not proved here; they come from `exists_diagonal_class` and `kunneth` in
other files. Here the point classes are multiplied for a product with a curve, and the pull-back of
the diagonal class along reduced coincidences is given as a weighted sum of point classes. Source:
Stacks Project, tags 0BEC (Künneth) and 0G82 (Gysin maps); A. Chatzistamatiou, K. Rülling, Higher
direct images of the structure sheaf in positive characteristic, Algebra & Number Theory 5 (2011)
693-775, sections 2-3; V. Srinivas, Gysin maps and cycle classes for Hodge cohomology, Proc. Indian
Acad. Sci. Math. Sci. 103 (1993) 209-247; Hartshorne, Residues and Duality (1966) III.9 for the
symbol.

See also `Lib.Cohomology.WoodsHole` and `Lib.Cohomology.PointClass.LinearIndependence`.
-/

namespace New.Variety

/-!
## Reduced coincidences and their Jacobian determinants

A chart `New.Variety.EtaleChart d X` is an affine open of `X` with `d` étale coordinates, given by a
ring `R` and a point of `X` in `R`; its locus `New.Variety.EtaleChart.locus` is the open subfunctor
of the points that come from `R`. Tangent vectors are `k[ε]`-points; `New.Variety.SqZeroExt.fst` is
the map `k ⊕ M → k` (so `k[ε] → k`) and `New.Variety.structureMap` the structure map of a
`k`-algebra.
-/

/-!
## Local terms of the diagonal class at simple coincidences

The pull-back of the diagonal class along the twisted graph `scaledGraph t u c` is a sum of point
classes over the coincidences of `u` and `c`. Near one coincidence the computation is the
transformation law `New.Variety.symbolClass_transformation` for Grothendieck symbols.
-/

section FixedPointFormula

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.TrivSqZeroExt _root_.CommAlgCat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.HodgeTest _root_.Field

variable {k : Type} [Field k] [CharZero k] {d : ℕ} {W X : CommAlg k ⥤ Type 1}

/-- For a `k`-point `z` of `X`, the constant map `W ⟶ X` that sends every `A`-point of `W` to
the image of `z` in `X(A)`. -/
def constMap (z : X (of k k)) : W ⟶ X where
  app A := ↾fun _ ↦ X.map structureMap z

omit [CharZero k] in
/-- Carrying a chart expression along a map of algebras. Let `A` be a chart of `X` and `v` a map
from `W` to `X`. If `χ` expresses the point `v y` in the coordinates of `A`, then `χ` followed by
`α : B ⟶ C` expresses the point `v (α y)`. -/
lemma map_comp_map_point_eq_app_map_of_map_point_eq {E : Type} [Field E] [Algebra k E]
    {W : CommAlg E ⥤ Type 1} {A : EtaleChart d X} {v : W ⟶ restrictAlg k E ⋙ X} {B C : CommAlg E}
    {χ : A.coordRing ⟶ (restrictAlg k E).obj B} {y : W.obj B}
    (h_map : X.map χ A.point = v.app B y) (α : B ⟶ C) :
    X.map (χ ≫ (restrictAlg k E).map α) A.point = v.app C (W.map α y) := by
  rw [v.naturality_apply, ← h_map]
  exact X.map_comp_apply ..

omit [CharZero k] in
/-- The tangent step of the transformation law. `φ`, `ψ` write `u`, `c` on the chart `a` in the
coordinates `xᵢ` of `A`, `f` is their difference, `ν` a section of
`a.coordRing ⊕ a.coordRing ^ d → a.coordRing`, and `t du - dc = Q (du - dc)` at
`w = W.map ζ a.point` (as in `HasJacobianRatio`). Then `ζ` kills
`t (ν (φ xᵢ))ⱼ - (ν (ψ xᵢ))ⱼ - ∑ l, Q i l (ν (f l))ⱼ` for all `i`, `j`. -/
lemma apply_tangent_sub_sum_eq_zero {E : Type} [Field E] [Algebra k E]
    {W : CommAlg E ⥤ Type 1} {u c : W ⟶ restrictAlg k E ⋙ X} {t : E} {A : EtaleChart d X}
    {a : EtaleChart d W} {ζ : a.coordRing ⟶ of E E}
    {φ ψ : A.coordRing ⟶ (restrictAlg k E).obj a.coordRing}
    (hφ : X.map φ A.point = u.app a.coordRing a.point)
    (hψ : X.map ψ A.point = c.app a.coordRing a.point) {f : Fin d → a.coordRing}
    (hf : f = (φ ∘ A.coordinate : Fin d → a.coordRing) - (ψ ∘ A.coordinate : Fin d → a.coordRing))
    (ν : a.coordRing ⟶ sqZeroExt.obj (⟨a.coordRing, Fin d⟩ : HodgeTest E))
    (ν_fst : Function.LeftInverse TrivSqZeroExt.fst ν) {Q : Matrix (Fin d) (Fin d) E}
    (hQ_tan : ∀ (v : W.obj (of E (DualNumber E)))
      (α γ : A.coordRing ⟶ (restrictAlg k E).obj (of E (DualNumber E))),
      W.map SqZeroExt.fst v = W.map ζ a.point → X.map α A.point = u.app (of E (DualNumber E)) v →
        X.map γ A.point = c.app (of E (DualNumber E)) v →
          t • (fun i : Fin d ↦ (α (A.coordinate i)).snd) -
              (fun i : Fin d ↦ (γ (A.coordinate i)).snd) =
            Q.mulVec ((fun i : Fin d ↦ (α (A.coordinate i)).snd) -
              (fun i : Fin d ↦ (γ (A.coordinate i)).snd)))
    (i j : Fin d) :
    ζ (t • (ν (φ (A.coordinate i))).snd j - (ν (ψ (A.coordinate i))).snd j -
      ∑ l : Fin d, Q.map (algebraMap E a.coordRing) i l * (ν (f l)).snd j) = 0 := by
  -- Apply `hQ_tan` to the `j`-th coordinate tangent vector `ν ≫ μ` at `w`.
  let P : HodgeTest E := ⟨a.coordRing, Fin d⟩
  let μ := (withIndex _ ⋙ sqZeroExt).map ζ ≫ ofHom (TrivSqZeroExt.map (.proj j))
  have μ_snd (x : sqZeroExt.obj P) : (μ x).2 = ζ (x.snd j) := zero_add _
  have h_base : W.map SqZeroExt.fst (W.map (ν ≫ μ) a.point) = W.map ζ a.point := by
    refine (W.map_comp_apply (_ ≫ μ) ..).symm.trans ?_
    congr with x
    exact (add_zero _).trans (congrArg ζ (ν_fst x))
  have h_tan := congrFun (hQ_tan _ _ _ h_base
    (map_comp_map_point_eq_app_map_of_map_point_eq hφ _)
    (map_comp_map_point_eq_app_map_of_map_point_eq hψ _)) i
  -- `using!` lets `simpa` unfold `P`, `μ` and the components of `TrivSqZeroExt.map`.
  simpa [sub_eq_zero, ← μ_snd, hf, P] using! h_tan

omit [CharZero k] in
/-- Let `z`, `z'` be two `k`-points of `X` at which every map from `X` to the affine line takes
the same value. Then every Hodge class `x` on `X`, of any degree `a`, has the same restriction to
`z` and to `z'`: the same pull-back along the constant maps from the one-point functor `𝟙_`. -/
lemma map_constMap_eq_of_forall_affine_eq {z z' : X.obj (of k k)}
    (h_val : ∀ g : X ⟶ affineSpace k 1, (g (of k k) z).down 0 = (g (of k k) z').down 0)
    {a : ℕ} (x : HodgeH (freeAb.obj X) a) :
    H.map hodgeCoeff (freeAb.map
        (sqZeroExt.whiskerLeft (constMap (W := 𝟙_ (CommAlg k ⥤ Type 1)) z))) a x =
      H.map hodgeCoeff (freeAb.map
        (sqZeroExt.whiskerLeft (constMap (W := 𝟙_ (CommAlg k ⥤ Type 1)) z'))) a x := by
  -- The point is represented by the pair `P = (k, 0)`. So it has no cohomology in positive degree,
  -- and a class of degree 0 is determined by its value at `P`.
  let P : HodgeTest k := ⟨of k k, Empty⟩
  obtain ⟨h_proj, eval_bij⟩ :=
    -- `P` represents the one-point functor: each of its points comes from exactly one map.
    projective_and_eval_bijective (Y := sqZeroExt ⋙ 𝟙_ _) hodgeCoeff (B := P) ⟨⟩ fun _ ↦
      ⟨fun ⟨_⟩ ⟨_⟩ _ ↦ congrArg _ (hom_ext (by ext) nofun), fun _ ↦ ⟨⟨structureMap, 0⟩, rfl⟩⟩
  cases a with
  | succ a =>
    -- `h_proj` makes the cohomology of the point vanish in positive degree.
    subsingleton
  | zero =>
    rw [← x.mk₀_homEquiv₀_apply]
    -- In degree `0` the pull-back of the class of a map is the class of the composite; `erw`
    -- unfolds the definition of `H.map`.
    have map_mk₀ (w : X.obj (of k k)) :
        H.map hodgeCoeff (freeAb.map
            (sqZeroExt.whiskerLeft (constMap (W := 𝟙_ (CommAlg k ⥤ Type 1)) w))) 0
            (mk₀ (homEquiv₀ x)) =
          mk₀ (freeAb.map (sqZeroExt.whiskerLeft (constMap (W := 𝟙_ (CommAlg k ⥤ Type 1)) w)) ≫
            homEquiv₀ x) := by
      erw [H.map, bilinearComp_apply_apply, mk₀_comp_mk₀]
    refine (map_mk₀ z).trans ((congrArg mk₀ ?_).trans (map_mk₀ z').symm)
    refine eval_bij.1 (ULift.down_injective (formBasis.ext_elem fun i ↦ ?_))
    -- On the pairs `(A, 0)` the class `x` is a natural map from `X A` to forms; its `i`-th
    -- coordinate is a map to the affine line, to which `h_val` applies.
    let incl : 𝟭 (CommAlg k) ⟶ HodgeTest.withIndex Empty ⋙ HodgeTest.sqZeroExt :=
      ⟨fun _ ↦ ofHom (inlAlgHom ..), by intros; ext; exact ext rfl (funext nofun)⟩
    let form : X ⟶ ((Functor.whiskeringRight (CommAlg k) AddCommGrpCat (Type 1)).obj
      (forget AddCommGrpCat)).obj (withIndex Empty ⋙ hodgeCoeff) :=
        freeAb.homEquiv X _ (Functor.whiskerRight incl
      (freeAb.obj X) ≫ (HodgeTest.withIndex Empty).whiskerLeft (homEquiv₀ x))
    exact h_val (form ≫ ⟨fun A ↦ ↾(⟨fun _ ↦ formBasis.repr ·.down i⟩), fun _ _ _ ↦ by
      ext; congrm ⟨fun _ ↦ $(repr_withIndex_map ..)⟩⟩)

end FixedPointFormula

end New.Variety

/-!
## The product of a point class with a point class of a curve

`New.Variety.IsPointSum.cup_pointClass`: in Hodge cohomology (`New.Variety.HodgeH`) the external
product (`New.Variety.cup`) of the classes `New.Variety.pointClass` of a point of `X` and a point of
a curve `Y` is the class of the product point. On a product chart this is
`New.Variety.symbolClass_succ`, the product rule for the symbols `[dT / T]`; excision carries it to
`X × Y`.
-/

section PointClassProduct

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.GRHReadable.New.Variety.relFreeAb

set_option backward.isDefEq.respectTransparency false

/-- Let `x` be a class of degree `d` on `X` relative to `U`, `y` a class of degree `1` on `Y`
relative to `W`, and `s`, `t` points of `X` and `Y` with values in `R` that map `T` into `U` and
`S` into `W`. The pull-back of the external product of `x` and `y` along the point `(s, t)` of
`X × Y` is the external product of the pull-backs of `x` along `s` and `y` along `t`, pulled back
along the diagonal of `Spec R` (`lift (𝟙 _) (𝟙 _)`). -/
lemma New.Variety.pull_cup_along_pair {k : Type} [Field k] [CharZero k] {d : ℕ} {R : CommAlg k}
    {X Y : CommAlg k ⥤ Type 1} {U : Subfunctor X} {W : Subfunctor Y} {T S : Subfunctor (reprBy R)}
    (s : X.obj R) (t : Y.obj R) (hT : T ≤ U.preimage (pointMap s))
    (hS : S ≤ W.preimage (pointMap t)) (x : HodgeH (relFreeAb U) d) (y : HodgeH (relFreeAb W) 1) :
    HodgeH.map (relFreeAb.map (pointMap (Y := X ⊗ Y) (A := R) (s, t)) (sup_le_sup hT hS))
        (HodgeH.map (relFreeAb.prod U W) (cup exteriorAlg.mulPairing x y (add_comm 1 d) :)) =
      HodgeH.map (relFreeAb.map (lift (𝟙 (reprBy R)) (𝟙 (reprBy R))) le_rfl ≫ relFreeAb.prod T S)
        (cup exteriorAlg.mulPairing (x.map (relFreeAb.map (pointMap s) hT))
          (y.map (relFreeAb.map (pointMap t) hS)) (add_comm 1 d) :) := by
  rw [← HodgeH.map_comp]
  exact cup_map _ x y _ (whiskerLeft _ (relFreeAb.map _ hT)) (whiskerLeft _ (relFreeAb.map _ hS))
    (hom_ext (U := (T ⊔ S).whisker _))

end PointClassProduct
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GenericFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring R[1/p] of a p-adic test and the square-zero extension W(R♭)[1/p]/(ker θ)²

Let `c` be a p-adic test with ring R = `c.ProdRing`, a product of valuation rings over O_C. Put K =
R[1/p] (`New.Variety.PadicTest.GenericRing`) and B = W(R♭)[1/p]/(ker θ)², where θ is Fontaine's map.
Since p is not a zero divisor in R, the map R → K is injective. B is a square-zero extension of K by
K, and the map ℚ̄_p → K lifts uniquely to B over ℤ_p. Both constructions are functorial in `c`.

## Main definitions and results

* `New.Variety.genericOver`, `New.Variety.thickeningOver`: `c ↦ K` and `c ↦ B` as functors to
  `k`-algebras.
* `New.Variety.thickeningOver.exact_mulMu_proj`: `0 → K → B → K → 0` is exact; the first map comes
  from multiplication by `μ` (`New.Period.mu`).
* `New.Variety.exists_periodAlg_iso_genericAlg`, `New.Variety.hasZariskiDescent_genericOver`: `K` as
  a completed tensor product; Zariski descent.

Notions from other files:
* `New.Variety.PadicTest.TiltRing`: The tilt R♭, the inverse limit of R/p along Frobenius.
* `New.Period.Ainf`: The ring A_inf of p-typical Witt vectors over the tilt O♭ of O_C.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

/-! ## The ring R[1/p] and injectivity of R → R[1/p] -/

/-! ## The square-zero extension W(R♭)[1/p]/(ker θ)² of R[1/p] -/

section GenericFibreTests

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.IsLocalization _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.New.Variety.PadicTest _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.Quot _root_.Algebra.FormallySmooth _root_.RingHom.FormallySmooth _root_.Algebra.FormallyUnramified _root_.RingHom.FormallyUnramified

section

variable {p : ℕ} [ThePrime p] (c : PadicTest)

namespace PadicTest

/-- `O_C → ℂ_p → R[1/p]` is a scalar tower: on `O_C`, `genericStructureMap` is the structure map
`O_C → R` followed by `R → R[1/p]` (`genericStructureMap_coe`). -/
instance instIsScalarTowerOCPadicComplexGenericRing : IsScalarTower OC ℂ_[p] c.GenericRing :=
  .of_algebraMap_eq fun x ↦ (c.genericStructureMap_coe x).symm

/-! ### Maps induced by a morphism of tests -/

/-! ### The functors `c ↦ c.GenericRing` and `c ↦ c.Thickening` -/

end PadicTest

/-! ### Comparison with completed tensor products, and Zariski descent -/

end

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

namespace thickeningOver

/-! ### The square-zero extension `0 → c.GenericRing → c.Thickening → c.GenericRing → 0` -/

/-- `ξ` is not a zero divisor in `W(R♭)[1/p]`. -/
lemma isLeftRegular_xi {p : ℕ} [ThePrime p] (c : PadicTest) :
    IsLeftRegular (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi) := by
  -- As the localisation is flat, it is enough to show that `ξ x = 0` in `W(R♭)` forces `x = 0`.
  refine IsSMulRegular.of_flat (R := WittVector p c.TiltRing) (x := algebraMap Ainf _ xi)
    (.of_right_eq_zero_of_smul fun x hx ↦ by_contra fun x_ne ↦ ?_)
  -- Otherwise `x` is a `j`-fold Verschiebung of some `y` with nonzero zeroth coordinate.
  obtain ⟨j, y, hy, rfl⟩ :
      ∃ (j : ℕ) (y : WittVector p c.TiltRing), y.coeff 0 ≠ 0 ∧ x = verschiebung^[j] y :=
    verschiebung_nonzero x_ne
  -- The `j`-th coordinate of `ξ x` is `y.coeff 0` times the `p ^ j`-th power of the zeroth
  -- coordinate of `ξ`, the image of `pFlat`, which is regular in `c.TiltRing`.
  refine hy (IsLeftRegular.pow (R := c.TiltRing) (p ^ j) c.isPerfectTorsionFree_tilt.right ?_)
  -- The `j`-th coordinate of `ξ x = 0`, by the formula for products of Verschiebungs.
  have h_coeff :
      (algebraMap Ainf (WittVector p c.TiltRing) xi).coeff 0 ^ p ^ j * y.coeff 0 = 0 := by
    simpa [← smul_eq_mul, hx] using
      (iterate_verschiebung_mul_coeff (algebraMap Ainf (WittVector p c.TiltRing) xi) y 0 j).symm
  show tiltMap c.structureMap pFlat ^ p ^ j * y.coeff 0 = tiltMap c.structureMap pFlat ^ p ^ j * 0
  rw [mul_zero]
  -- The zeroth coordinate of `ξ` in `W(R♭)` is the image of `pFlat`.
  have h_xi_coeff : (algebraMap Ainf (WittVector p c.TiltRing) xi).coeff 0 =
      tiltMap c.structureMap pFlat := rfl
  rwa [h_xi_coeff] at h_coeff

end thickeningOver

end New.Variety

end GenericFibreTests

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Function end GRHReadable.Function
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

/-- Over a local ring `A`, a vector whose entries generate the unit ideal has a unit entry. -/
lemma exists_isUnit_of_span_eq_top [IsLocalRing A] (hv : span (Set.range v) = ⊤) :
    ∃ i : Fin (d + 1), IsUnit (v i) := by
  -- Otherwise all entries lie in the maximal ideal, and so does the unit ideal.
  by_contra h_none
  have h_le : span (Set.range v) ≤ maximalIdeal A := by
    simpa [span_le, range_subset_iff] using h_none
  exact (maximalIdeal.isMaximal A).ne_top (eq_top_mono h_le hv)

/-! ### The map `ℙ^d × ℙ¹ → ℙ^(d+1)` -/

/-- Let `v`, `u` be unimodular vectors over a local algebra over a field of characteristic `0`, with
`(u 1 - i * u 0) * v i = 0` for all `i`. Then for some `j`, `v j` and `u 0` are units,
`j * u 0 = u 1`, and `v i = 0` for `i ≠ j`. -/
lemma exists_isUnit_coord_of_mul_eq_zero [CharZero k] [IsLocalRing A] {u : Fin 2 → A}
    (hv : span (Set.range v) = ⊤) (hu : span (Set.range u) = ⊤)
    (h_mul_eq_zero : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    ∃ j : Fin (d + 1), IsUnit (v j) ∧ IsUnit (u 0) ∧ j * u 0 = u 1 ∧ ∀ i ≠ j, v i = 0 := by
  -- In a local ring some coordinate `v j` is a unit, which forces `u = [1 : j]`.
  -- As `i - j` is invertible in `k` for `i ≠ j`, all other `v i` vanish.
  obtain ⟨j, hj⟩ := exists_isUnit_of_span_eq_top hv
  have hu1 : j * u 0 = u 1 := (sub_eq_zero.mp (hj.mul_left_eq_zero.mp (h_mul_eq_zero j))).symm
  -- `u 0` divides `u 1 = j * u 0`, so it generates the unit ideal.
  have h_le : span (Set.range u) ≤ span {u 0} := by
    simp [span_le, range_subset_iff, mem_span_singleton, ← hu1]
  have hu0 : IsUnit (u 0) := span_singleton_eq_top.mp (eq_top_mono h_le hu)
  refine ⟨j, hj, hu0, hu1, fun i hij ↦ by_contra fun hi ↦ hij ?_⟩
  -- Put `u 1 = j * u 0` in `h_mul_eq_zero i`; cancel the unit `u 0` and the nonzero `v i`.
  have h_mul : u 0 * ((i : k) • v i) = u 0 * ((j : k) • v i) := by grind [Nat.cast_smul_eq_nsmul]
  have h_cast : (i : k) = j := smul_left_injective k hi (hu0.mul_left_cancel h_mul)
  exact Fin.ext (Nat.cast_injective h_cast)

/-- Let `v`, `u` be unimodular vectors over a local algebra over a field of characteristic `0`,
of lengths `d + 1` and `2`, with `(u 1 - i * u 0) * v i = 0` for all `i`. Then the first
coordinate `u 0 * ∑ i, v i` of `New.Variety.projSpace.lineProductMap` at `([v], [u])` is a unit. -/
lemma isUnit_mul_sum_of_mul_eq_zero [CharZero k] [IsLocalRing A] {u : Fin 2 → A}
    (hv : span (Set.range v) = ⊤) (hu : span (Set.range u) = ⊤)
    (h_mul_eq_zero : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    IsUnit (u 0 * ∑ i : Fin (d + 1), v i) := by
  -- The sum is `v j`, as the other entries vanish.
  obtain ⟨j, hj, hu0, -, h_zero⟩ := exists_isUnit_coord_of_mul_eq_zero hv hu h_mul_eq_zero
  simpa only [Fintype.sum_eq_single j h_zero] using hu0.mul hj

variable (k d)

/-- In characteristic 0: if `v` and `u` are unimodular, so is the vector with entries
`u 0 * ∑ i, v i` and `(u 1 - i * u 0) * v i`. -/
lemma span_range_cons_mul_eq_top [CharZero k] {u : Fin 2 → A} (hv : span (Set.range v) = ⊤)
    (hu : span (Set.range u) = ⊤) :
    span (Set.range
      (cons (u 0 * ∑ i : Fin (d + 1), v i) fun i : Fin (d + 1) ↦ (u 1 - i * u 0) * v i :
        Fin (d + 2) → A)) = ⊤ := by
  -- It suffices that no map `ψ` to a field kills all entries; if it kills the later entries,
  -- `isUnit_mul_sum_of_mul_eq_zero` says that it sends the first one to a unit.
  rw [← (span _).map_id]
  refine (map_eq_top_iff_forall_isField _ (𝟙 A)).mpr fun K ψ hK h_le ↦ ?_
  let fieldK : Field K := hK.toField
  obtain ⟨h_first, h_rest⟩ : ψ (u 0) * ∑ i : Fin (d + 1), ψ (v i) = 0 ∧
      ∀ i : Fin (d + 1), (ψ (u 1) - i * ψ (u 0)) * ψ (v i) = 0 := by
    simpa [span_le, insert_subset_iff, range_subset_iff] using h_le
  have h_unit : IsUnit (ψ (u 0) * ∑ i : Fin (d + 1), ψ (v i)) :=
    isUnit_mul_sum_of_mul_eq_zero
      (unimodular.map ψ (a := ⟨v⟩) hv) (unimodular.map ψ (a := ⟨u⟩) hu) h_rest
  exact h_unit.ne_zero h_first

end New.Variety.projSpace

end ProjectiveSpace

/-!
## Injectivity of pull-back along a Noether normalisation

The proof of `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective` is a transfer
argument (`New.Variety.exists_transfer_map`) over the Galois hull
`New.Variety.CutsOutLocus.IsNoetherNormalization.exists_galois_closure`; its two density conditions
are checked near each maximal ideal of a test ring.
-/

section NormalizationPullback

open _root_.MvPolynomial _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory

/-- A test ring `A` over `k` with a prime `m` has a geometric point `κ` that sees `A` near `m`:
finitely many equations that hold under `κ` hold in `A` after multiplication by one element
outside `m`. -/
lemma New.Variety.CutsOutLocus.exists_geometric_point_near_prime {k A : Type} [Field k] [CommRing A]
    [Algebra k A] (hA : IsTest A) (m : Ideal A) [m.IsPrime] :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (κ : A →ₐ[k] K),
      ∀ {σ : Type} [Finite σ] {r s : σ → A},
      (∀ l : σ, κ (r l) = κ (s l)) → ∃ a ∉ m, ∀ l : σ, a * r l = a * s l := by
  -- the local ring at `m` is a valuation ring of an algebraically closed field `K`
  obtain ⟨-, -, K, _, hK, O, _, h_loc⟩ := hA.exists_valuationSubring_atPrime m
  algebraize [(O.subtype.comp (algebraMap A O)).comp (algebraMap k A)]
  -- `κ` is the map `A → O ⊆ K`
  let κ : A →ₐ[k] K := ⟨O.subtype.comp (algebraMap A O), fun _ ↦ rfl⟩
  refine ⟨K, inferInstance, hK, inferInstance, κ, fun {σ} _ r s h_eq ↦ ?_⟩
  -- `r` and `s` agree in the localisation `O` of `A` at `m`
  obtain ⟨⟨a, ha⟩, h_smul⟩ : ∃ a : m.primeCompl, a • r = a • s :=
    (IsLocalizedModule.pi m.primeCompl fun _ ↦ Algebra.linearMap A O).exists_of_eq
      (funext fun l ↦ Subtype.ext (h_eq l))
  exact ⟨a, ha, fun l ↦ congrFun h_smul l⟩

/-- Let `f : k[X] → B` be finite and injective, `A` a test ring (reduced, absolutely integrally
closed, and any `a`, `b` admit an idempotent `e` with `a ∣ e b` and `b ∣ (1 − e) a`) with a prime
`m`, and `w` a point of affine space over `A`. Near `m` the point lifts to `B`: there are `a ∉ m`
and a map of sets `s : B → A` such that, for each `ψ : A → C` that inverts `a`, `ψ ∘ s` is a
`k`-algebra map `v` with `v ∘ f ∘ X = ψ ∘ w`. -/
lemma New.Variety.CutsOutLocus.exists_lift_near_prime {k A B σ : Type} [Field k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Finite σ] (hA : IsTest A) (m : Ideal A) [m.IsPrime]
    {f : MvPolynomial σ k →ₐ[k] B} (h_fin : f.toRingHom.Finite) (h_inj : Function.Injective f)
    (w : σ → A) :
    ∃ a ∉ m, ∃ s : B → A, ∀ (C : CommAlg k) (ψ : A →ₐ[k] C), IsUnit (ψ a) → ∃ v : B →ₐ[k] C,
      v ∘ f ∘ X = ψ ∘ w ∧ ∀ y : B, v y = ψ (s y) := by
  -- Lift the point to `B` at a geometric point `κ` that sees `A` near `m`. The images of
  -- generators of `B` are integral over `A`, so they come from `A`; the finitely many relations
  -- then hold in `A` after multiplication by some `a ∉ m`.
  obtain ⟨K, _, _, _, κ, h_near⟩ := exists_geometric_point_near_prime (k := k) hA m
  obtain ⟨φ, hφ⟩ : ∃ φ : B →ₐ[k] K, φ.comp f = κ.comp (aeval w) :=
    exists_algHom_comp_eq_of_integral f (κ.comp (aeval w)) h_fin.to_isIntegral
      (comap_bot_le_of_injective _ h_inj)
  -- a finite presentation `π` of `B` over `k[X]`, with finitely many relations `rel`
  obtain ⟨N, π, h_surj, rel, h_ker⟩ :=
    (RingHom.FinitePresentation.of_finiteType.mp h_fin.finiteType).out
  -- `π` is a map of algebras over `k[X]`, for the algebra structure on `B` given by `f`; as a map
  -- of `k`-algebras it is the evaluation `q` at the images `y` of the variables
  let algebraB : Algebra (MvPolynomial σ k) B := f.toRingHom.toAlgebra
  let y : Fin N → B := π ∘ X
  let q : MvPolynomial (Fin N) (MvPolynomial σ k) →ₐ[k] B := aevalTower f y
  have h_q (x : MvPolynomial (Fin N) (MvPolynomial σ k)) : q x = π x := by
    rw [aeval_unique π]
    rfl
  replace h_surj : Surjective q := fun b ↦ (h_surj b).imp fun x hx ↦ (h_q x).trans hx
  replace h_ker : span (rel : Set _) = RingHom.ker q := by simp [h_ker, Ideal.ext_iff, h_q]
  -- `y i` is integral over `k[X]`, so `φ (y i)` is integral over the image of `φ ∘ f = κ ∘ aeval w`
  have h_int (i : Fin N) : κ.toRingHom.IsIntegralElem (φ (y i)) := by
    have h_comp : (φ.comp f).toRingHom.IsIntegralElem (φ (y i)) :=
      (h_fin.to_isIntegral (y i)).map _
    rw [hφ] at h_comp
    exact .of_comp h_comp
  -- `A` is absolutely integrally closed, so elements integral over `κ` lie in its range
  have h_range (i : Fin N) : ∃ r : A, κ r = φ (y i) := hA.mem_range_of_isIntegralElem (h_int i)
  choose r hr using h_range
  let θ : MvPolynomial (Fin N) (MvPolynomial σ k) →ₐ[k] A := aevalTower (aeval (R := k) w) r
  have h_comm : κ.comp θ = φ.comp q := by
    ext i : 2
    · simp [θ, q, ← φ.comp_apply, hφ]
    · simpa [θ, q] using hr i
  have h_rel (x : rel) : κ (θ x) = κ 0 := by
    simpa [RingHom.mem_ker.mp (h_ker.le (subset_span x.prop))] using DFunLike.congr_fun h_comm x.val
  obtain ⟨a, ha, h_mul⟩ : ∃ a ∉ m, ∀ l : rel, a * θ l = a * 0 := h_near h_rel
  refine ⟨a, ha, θ ∘ surjInv h_surj, fun C ψ hψ ↦ ?_⟩
  -- `ψ ∘ θ` kills the relations, since `ψ a` is a unit, and so factors through `q`
  have h_kill : RingHom.ker q ≤ RingHom.ker (ψ.comp θ) := by
    rw [← h_ker, span_le]
    intro x hx
    have h_ax : ψ a * ψ (θ x) = 0 := by simpa using congrArg ψ (h_mul ⟨x, hx⟩)
    exact hψ.mul_right_eq_zero.mp h_ax
  let v : B →ₐ[k] C := q.liftOfSurjective h_surj (ψ.comp θ) h_kill
  have h_fac (x : MvPolynomial (Fin N) (MvPolynomial σ k)) : v (q x) = ψ (θ x) :=
    q.liftOfSurjective_apply h_surj (ψ.comp θ) h_kill x
  refine ⟨v, funext fun j ↦ ?_, fun x ↦ ?_⟩
  · simpa [θ, q] using h_fac (.C (X j))
  · simpa [surjInv_eq] using h_fac (surjInv h_surj x)

/-- Suppose that some solution `v` of the homogeneous equations of `g` has `v i ≠ 0`. Then every
solution `u` whose coordinate `u i` is a unit is a coordinate vector of a point of `Y`. -/
lemma New.Variety.CutsOutLocus.exists_point_of_isUnit_coord {k ι F : Type} [Field k] [Field F]
    {R : CommRingCat} [Algebra R k] [Finite ι] [Algebra k F] {Y : Over (AlgebraicGeometry.Spec R)}
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (CommAlgCat.of k F)}
    {g : ι → F} (hξ : IsCoordsWithUnit L ξ g) {A C : CommAlg k} {v : ι → A} {u : ι → C} {i : ι}
    (hv : IsHomogeneousSolution k g v) (hi : v i ≠ 0) (hu : IsHomogeneousSolution k g u)
    (h_unit : IsUnit (u i)) :
    ∃ y : PointsIn Y C, IsCoordsWithUnit L y u := by
  -- the point is the image of the universal point of `IsCoordsWithUnit.exists_universal_chart`
  obtain ⟨D, y, j, G, -, h_rep⟩ := hξ.exists_universal_chart hv hi
  obtain ⟨φ, -, hφ⟩ := h_rep hu h_unit
  exact ⟨y.map φ, hφ⟩

/-- The Galois cover of a Noether normalisation, as a functor on `k`-algebras. A point over `A` is
a family `y` of points of `Y` indexed by `G` with a map `v : B → A` of `k`-algebras, such that
`v ∘ b σ` is a coordinate vector of `y σ` with a unit entry for each `σ`, and the values
`v (f (X j))` generate the unit ideal. -/
def New.Variety.CutsOutLocus.galoisCover {k ι G : Type} [Field k] {R : CommRingCat}
    [Algebra R.carrier k] [Finite ι] {Y : Over (AlgebraicGeometry.Spec R)}
    (L : LineBundle Y.left ι) [Fact (L.IsProjEmbedding Y.hom)] {B : CommAlg k} {d : ℕ}
    (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B) (b : G → ι → B) : CommAlg k ⥤ Type 1 :=
  .mk
    (fun A ↦
      {x : (G → PointsIn Y A) × (B →ₐ[k] A) //
        (∀ σ : G, IsCoordsWithUnit L (x.fst σ) (x.snd ∘ b σ)) ∧
          span (Set.range (x.snd ∘ f ∘ X)) = ⊤})
    fun φ ↦
      ↾fun x ↦
        ⟨(_, φ.hom.comp x.val.snd), fun σ ↦ (x.property.left σ).comp φ,
          unimodular.map φ (a := ⟨_⟩) x.property.right⟩

/-- Let `L` embed `Y` in projective space, and let `ξ` be an `F`-point of `Y` with coordinates `g`,
some `g i` a unit. Take a prime `m` of a test ring `A`, i.e. `A` is reduced and absolutely
integrally closed, and any `a, b` admit an idempotent `e` with `a ∣ e b` and `b ∣ (1 − e) a`. A
point `[w]` of projective space, with `w` generating the unit ideal, lifts near `m` to the Galois
cover of a Noether normalisation. Here `f : k[X₀, …, X_d] → B` is finite and injective, and each
`b σ` solves the homogeneous equations of `g` and is taken by `Λ` to `f ∘ X`. For some `a ∉ m`,
after every `ψ : A → C` that inverts `a`, there are `v : B → C` with `v ∘ f ∘ X = ψ ∘ w` and points
of `Y` with coordinate vectors `v ∘ b σ`. -/
lemma New.Variety.CutsOutLocus.exists_cover_point_near_prime {k ι F G : Type} [Field k] [Field F]
    [Fintype G] {R : CommRingCat} [Algebra R k] [Finite ι] [Algebra k F]
    {Y : Over (AlgebraicGeometry.Spec R)} {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    {ξ : PointsIn Y (CommAlgCat.of k F)} {g : ι → F} (hξ : IsCoordsWithUnit L ξ g) {d : ℕ}
    {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)} {B : CommAlg k}
    {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B} {b : G → ι → B}
    (hb_hom : ∀ σ : G, IsHomogeneousSolution k g (b σ))
      (hb_forms : ∀ σ : G, evalForms Λ (b σ) = f ∘ X)
    (h_fin : f.toRingHom.Finite) (h_inj : Injective f) {A : CommAlg k} (hA : IsTest A)
    (m : Ideal A) [hm : m.IsPrime] {w : Fin (d + 1) → A} (hw : span (Set.range w) = ⊤) :
    ∃ a ∉ m, ∀ (C : CommAlg k) (ψ : A ⟶ C), IsUnit (ψ a) →
      ∃ (y : G → PointsIn Y C) (v : B →ₐ[k] C),
        (∀ σ : G, IsCoordsWithUnit L (y σ) (v ∘ b σ)) ∧ v ∘ f ∘ X = ψ ∘ w := by
  -- Lift `w` to `B` near `m` through a map of sets `s`. Each `b σ` has an entry `b σ (i σ)` whose
  -- lift does not lie in `m`; where all these lifts are units, each `v ∘ b σ` has a unit entry and
  -- so is a coordinate vector of a point of `Y`.
  obtain ⟨a, ha, s, h_lift⟩ := exists_lift_near_prime hA m h_fin h_inj w
  obtain ⟨v, hv, hv_s⟩ :
      ∃ v : B →ₐ[k] m.ResidueField, v ∘ f ∘ X = algebraMap A m.ResidueField ∘ w ∧
        ∀ y : B, v y = algebraMap A m.ResidueField (s y) :=
    h_lift (.of k m.ResidueField) (IsScalarTower.toAlgHom k A m.ResidueField) (by simpa using ha)
  -- In the residue field no `v ∘ b σ` vanishes: otherwise the forms `Λ` vanish there, so the
  -- entries of `w` lie in `m`.
  have h_ne (σ : G) : v ∘ b σ ≠ 0 := by
    intro h_zero
    have h_forms : v ∘ f ∘ X = 0 := by
      rw [← hb_forms σ, ← evalForms_map, h_zero]
      simpa [← Pi.zero_def] using evalForms_smul Λ (u := (0 : m.ResidueField)) (v := 0)
    rw [hv] at h_forms
    have h_le : span (Set.range w) ≤ m := by
      rw [span_le, Set.range_subset_iff]
      exact fun j ↦ algebraMap_residueField_eq_zero.mp (congrFun h_forms j)
    exact hm.ne_top (eq_top_mono h_le hw)
  choose i hi using fun σ : G ↦ ne_iff.mp (h_ne σ)
  have h_notMem (σ : G) : s (b σ (i σ)) ∉ m := fun h_mem ↦
    hi σ ((hv_s _).trans (algebraMap_residueField_eq_zero.mpr h_mem))
  refine ⟨a * ∏ σ : G, s (b σ (i σ)), m.primeCompl.mul_mem ha (prod_mem fun σ _ ↦ h_notMem σ),
    fun C ψ h_unit ↦ ?_⟩
  obtain ⟨ha_unit, h_unit_s⟩ : IsUnit (ψ a) ∧ ∀ σ : G, IsUnit (ψ (s (b σ (i σ)))) := by
    simpa using h_unit
  obtain ⟨v', hv', hv'_s⟩ : ∃ v' : B →ₐ[k] C, v' ∘ f ∘ X = ψ ∘ w ∧ ∀ y : B, v' y = ψ (s y) :=
    h_lift C ψ.hom ha_unit
  have h_unit' (σ : G) : IsUnit (v' (b σ (i σ))) := by simpa only [hv'_s] using h_unit_s σ
  have h_point (σ : G) : ∃ y : PointsIn Y C, IsCoordsWithUnit L y (v' ∘ b σ) :=
    exists_point_of_isUnit_coord (A := .of k m.ResidueField) (v := v ∘ b σ) (u := v' ∘ b σ) hξ
      ((hb_hom σ).map v) (hi σ) ((hb_hom σ).map v') (h_unit' σ)
  choose y hy using h_point
  exact ⟨y, v', hy, hv'⟩

/-- Near a prime `m` of a test ring `A` (reduced, absolutely integrally closed, and any `a`, `b`
admit an idempotent `e` with `a ∣ e b` and `b ∣ (1 − e) a`), two families of points over one point
of projective space differ by a shift in the finite group `G`, given that `h_conj` says this at
geometric points. If `u • v₀ ∘ f ∘ X = v₁ ∘ f ∘ X` for a unit `u`, and `y₀ σ`, `y₁ σ` are points of
`Y` with coordinate vectors `v₀ ∘ b σ`, `v₁ ∘ b σ`, then for some `a ∉ m` and `τ ∈ G`, `y₀ (τ * ρ)`
and `y₁ ρ` agree after every `ψ : A → C` that inverts `a`. -/
lemma New.Variety.CutsOutLocus.exists_map_mul_eq_map_near_prime {k ι G : Type} [Field k] [Group G]
    [Finite G] {R : CommRingCat} [Algebra R k] [Finite ι] {Y : Over (AlgebraicGeometry.Spec R)}
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} {B : CommAlg k}
    {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B} {b : G → ι → B}
    (h_conj : ∀ {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K),
      u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ))
    {A : CommAlg k} (hA : IsTest A) (m : Ideal A) [m.IsPrime] {y₀ y₁ : G → PointsIn Y A}
    {v₀ v₁ : B →ₐ[k] A} (hy₀ : ∀ σ : G, IsCoordsWithUnit L (y₀ σ) (v₀ ∘ b σ))
    (hy₁ : ∀ σ : G, IsCoordsWithUnit L (y₁ σ) (v₁ ∘ b σ)) {u : Aˣ}
    (hu : u • v₀ ∘ f ∘ X = v₁ ∘ f ∘ X) :
    ∃ a ∉ m, ∃ τ : G, ∀ (C : CommAlg k) (ψ : A ⟶ C), IsUnit (ψ a) → ∀ ρ : G,
      (y₀ (τ * ρ)).map ψ = (y₁ ρ).map ψ := by
  -- At a geometric point `κ` that sees `A` near `m` the coordinate vectors differ by a shift `τ`
  -- (`h_conj`); these finitely many equations then hold in `A` after multiplication by `a ∉ m`.
  obtain ⟨K, _, _, _, κ, h_near⟩ := exists_geometric_point_near_prime (k := k) hA m
  have h_κ : κ u • κ.comp v₀ ∘ f ∘ X = κ.comp v₁ ∘ f ∘ X :=
    funext fun j ↦ by simpa [Units.smul_def] using congrArg κ (congrFun hu j)
  obtain ⟨τ, hτ⟩ : ∃ τ : G, ∀ σ : G, κ.comp v₁ ∘ b σ = κ u • κ.comp v₀ ∘ b (τ * σ) :=
    h_conj (κ.comp v₀) (κ.comp v₁) (κ u) h_κ
  have h_eq_κ (l : G × ι) : κ (v₁ (b l.fst l.snd)) = κ (u * v₀ (b (τ * l.fst) l.snd)) := by
    simpa using congrFun (hτ l.fst) l.snd
  obtain ⟨a, ha, h_mul⟩ : ∃ a ∉ m, ∀ l : G × ι,
      a * v₁ (b l.fst l.snd) = a * (u * v₀ (b (τ * l.fst) l.snd)) :=
    h_near h_eq_κ
  refine ⟨a, ha, τ, fun C ψ h_unit ρ ↦ ?_⟩
  -- after inverting `a` the coordinate vectors are proportional, so the points of `Y` agree
  have h_coord : ψ ∘ v₁ ∘ b ρ = u.map ψ.hom.toMonoidHom • ψ ∘ v₀ ∘ b (τ * ρ) := by
    funext l
    have h_l : ψ a * ψ (v₁ (b ρ l)) = ψ a * (ψ u * ψ (v₀ (b (τ * ρ) l))) := by
      simpa using congrArg ψ (h_mul (ρ, l))
    exact h_unit.mul_left_cancel h_l
  refine ((hy₀ (τ * ρ)).map_unit_smul ψ (u.map ψ.hom.toMonoidHom)).ext ?_
  rw [← h_coord]
  exact (hy₁ ρ).comp ψ

/-- Let `ν ≫ α = n • l` for maps `α : N' ⟶ N`, `ν : Q ⟶ N'` and `l : Q ⟶ N` of abelian functors,
where `n ≠ 0` and `l` is an equivalence for a coefficient functor `F` (`IsCohomEquiv`: each
`H.map F l m`, pull-back on the cohomology `H^m(·, F)`, is bijective) on which the field `k` of
characteristic zero acts. Then pull-back along `α` is injective on `H^m(·, F)`. -/
lemma New.Variety.injective_H_map_of_comp_eq_nsmul {C : Type 1} [Category C] (k : Type) [Field k]
    [CharZero k] {F : AbFunctor C} [CoeffAction k F] {N N' Q : AbFunctor C} {α : N' ⟶ N}
    {ν : Q ⟶ N'} {l : Q ⟶ N} {n : ℕ} (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (h_l : IsCohomEquiv F l) (m : ℕ) :
    Injective (H.map F α m) := by
  -- `H(ν) ∘ H(α) = n • H(l)`, and multiplication by `n` is injective on a vector space over `k`.
  have h_fun : H.map F ν m ∘ H.map F α m = fun x ↦ n • H.map F l m x := by
    funext x
    rw [Function.comp_apply, ← H.map_comp]
    have h_hom : H.mapHom F Q N m (ν ≫ α) = n • H.mapHom F Q N m l := by rw [h_comp, map_nsmul]
    exact DFunLike.congr_fun h_hom x
  have h_torsionFree : HasUniqueDiv (H Q F m) := .of_isTorsionFree k (H Q F m)
  refine Injective.of_comp (f := H.map F ν m) ?_
  rw [h_fun]
  exact (nsmul_right_injective hn).comp (h_l m).injective

end NormalizationPullback

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.HolomorphicFamilies
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Holomorphic families of complex points, jets, uniformisations and theta coordinates

Except in `New.Uniformisation.hasSignature_iff`, where `O` is any commutative ring acting on `A`,
`O` is a valuation ring with fraction field `ℂ` (`New.ValuativeArc`), for example `ℂ` itself. This
file develops calculus for families of complex points of schemes over `O` without an
analytification: holomorphic families, jets and a chain rule. These notions are applied to a
uniformisation `V / L ≅ A(O)` of a commutative group scheme `A`, which yields a count of its torsion
points. The file also treats linear systems whose homogeneous coordinates are theta functions, and
their behaviour under operations on line bundles.

## Main definitions and results

* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: jets exist and are
  unique, and they obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`: on a smooth commutative group scheme, if `n • φ`
  is constant to first order in a direction, for some `n ≠ 0`, then so is `φ`.
* `New.Uniformisation.hasSignature_iff`: the condition `New.HasSignature` on the matrices of the
  action of `O` in algebraic coordinates holds iff the space `V` of a uniformisation has a common
  eigenvector `Y ≠ 0` of the maps `F a`, with eigenvalues `ρ a`, such that `F b - ρ c` maps `V` into
  the line of `Y`.
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: pull-back, power, translation and tensor product.
* `New.HasThetaCoords.riemannForm_eq_of_isFrame`: if `N ⊗ M⁻¹` has a frame, the Riemann forms and
  the multipliers of `N` and `M` agree, and along the family the frame is a constant times
  exp((B − B′)(z, z)/2)·θ′/θ.

Notions from other files:
* `New.PointFn`: a function on the points of a scheme X; it assigns to each point Spec R → X, for
  every ring R, an element of R, with no compatibility required.
* `New.LandsIn`: the point t : Spec R → X lands in the open U when all of Spec R maps into U.
* `New.IsAppellHumbert`: Appell–Humbert data (B, χ) for a lattice L: Re B is symmetric, and on L one
  has |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), where E(u, v) = Im(B(u, v) − B(v, u))/(2π) is
  the Riemann form of B (`New.RealComplexForm.riemannForm`).
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with f(z + l) = χ(l)·exp(B(l,
  z) + B(l, l)/2)·f(z) for l in L.
* `New.LineBundle.IsHomogeneousCoords`, `New.LineBundle.IsLinearSystem`: v is a vector of
  homogeneous coordinates of the point t for the line bundle N when t lands in the chart U_j exactly
  when v_j is a unit, and then g_jk(t) = v_k/v_j. N is a linear system when each transition function
  g_ij is regular on U_i and zero at the points outside U_i, and the g_ij(t), j varying, are
  homogeneous coordinates of every point t of U_i.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ArcExtension` for sources.
-/

noncomputable section

namespace New

/-!
## Complex points over a valuation ring, holomorphic families and uniformisations

The analytic vocabulary for schemes over a valuation ring `O` with fraction field `ℂ`
(`New.ValuativeArc`; the case `O = ℂ` is included).
-/

section Uniformisation

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.PointFn

/-! ### Valuation rings of `ℂ` and sections over them -/

open _root_.GRHReadable.New.ValuativeArc _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.UniversallyClosed _root_.CategoryTheory.CartesianMonoidalCategory

/-! ### Holomorphic families of points and their jets -/

/-! ### Uniformisations and theta coordinates -/

end Uniformisation

/-!
## Germs, jets and tangent vectors of families of complex points

Families `φ` of complex points of a scheme are treated without an analytification. Sections over an
open set are functions on ring-valued points (`New.PointFn.ofSection`), and they are pulled back
along `φ`. For `New.HolomorphicAt`, `Q` is analyticity at `w₀`.

* `New.HasGermAt.of_isHomogeneousCoords`, `New.HasGermAt.of_jointly_mono`: on a projective scheme,
  `HasGermAt` can be tested on homogeneous coordinates (`New.LineBundle.IsHomogeneousCoords`) or on
  maps that separate points.
* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: a holomorphic
  family has exactly one jet for each linear map on differentials, and jets obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`, `New.Uniformisation.hasSignature_iff`: on a
  smooth commutative group scheme, if `n • φ` is constant to first order in a direction for some
  `n ≠ 0`, so is `φ`; and the signature condition on the tangent action can be read on the space
  of a uniformisation.
-/

section HolomorphicFamily

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.CartesianMonoidalCategory _root_.Filter _root_.Topology _root_.CommRingCat _root_.TrivSqZeroExt _root_.GRHReadable.New.Variety _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.PointFn _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.ContinuousLinearMap _root_.GRHReadable.Matrix _root_.Matrix

attribute [local instance low] Fintype.ofFinite

/-! ### Germs of families of points -/

section Germs

variable {X Y : Scheme} {ι : Type} {T : Type*} {U : X.Opens} {Q : (T → ℂ) → Prop}
  {N : LineBundle X ι} [TopologicalSpace T] {φ : T → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : T}

namespace HasGermAt

variable [hQ : GermClass Q w₀] [Finite ι] {R : CommRingCat} {p : T → ι → ℂ}

/-- Let `Q` be a germ class at `w₀` and `U` an affine open set. Suppose that near `w₀` the family
stays in `U`, and that every section over `U` pulls back to a function of class `Q`. Then the family
is of class `Q`. -/
lemma of_affine (hU : IsAffineOpen U) (h_near : ∀ᶠ w : T in 𝓝 w₀, LandsIn (φ w) U)
    (h_sec : ∀ s : Γ(X, U), Q fun w : T ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) :
    HasGermAt Q φ w₀ := by
  -- Near `φ w₀` the function `f` is a quotient `G / H ^ n` of sections over `U`, hence an analytic
  -- function of the values of `G` and `H`, which lie in the class.
  intro W f hf hW
  obtain ⟨H, basic_le, mem_basic⟩ :=
    hU.exists_basicOpen_le ⟨_, landsIn_iff_mem.mp hW⟩ (landsIn_iff_mem.mp h_near.self_of_nhds)
  obtain ⟨a, ha⟩ := (hf.mono basic_le).exists_ofSection
  obtain ⟨n, G, hG⟩ := exists_eq_pow_mul_of_isAffineOpen _ _ hU _ a
  let p (w : T) (i : Fin 2) : ℂ := PointFn.ofSection (![G, H] i) _ (φ w)
  obtain ⟨p_cont, p_comp⟩ := hQ.comp (p := p) fun i ↦ h_sec _
  have H_ne : p w₀ 1 ≠ 0 := by
    simpa [p, h_near.self_of_nhds, landsIn_basicOpen] using landsIn_iff_mem.mpr mem_basic
  have quotient : ∀ᶠ w : T in 𝓝 w₀, LandsIn (φ w) W ∧ p w 0 / p w 1 ^ n = f _ (φ w) := by
    filter_upwards [h_near, (p_cont.apply_nhds 1).eventually_ne H_ne] with w hw H_ne_w
    have in_basic : LandsIn (φ w) (X.basicOpen H) := by simp_all [p, landsIn_basicOpen]
    -- Evaluate `G = H ^ n * a`, an equation on the basic open set of `H`, at the point `φ w`.
    have h_eval := congrArg (evalSection (φ w) in_basic) hG
    rw [map_mul, map_pow] at h_eval
    have ev_G : p w 0 = p w 1 ^ n * f _ (φ w) := by
      simpa [p, ← ofSection_eq in_basic, ofSection_map _ _ in_basic, ha _ _ in_basic,
        TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] using h_eval
    exact ⟨in_basic.mono basic_le, by rw [ev_G, mul_div_cancel_left₀ _ (pow_ne_zero n H_ne_w)]⟩
  have analytic : AnalyticAt ℂ (fun q : Fin 2 → ℂ ↦ q 0 / q 1 ^ n) (p w₀) :=
    ContDiffAt.analyticAt (by fun_prop (disch := exact pow_ne_zero n H_ne))
  exact (eventually_and.mp quotient).imp_right (p_comp analytic)

/-- Let `N` embed `X` in projective space over `Spec R`, and let all points `φ w` lie over one
complex point `b` of `Spec R`. If near `w₀` the points `φ w` have homogeneous coordinates `p w`
whose components lie in the class `Q`, then `φ` has a germ of class `Q` at `w₀`. -/
lemma of_isHomogeneousCoords {s : X ⟶ Spec R} {φ : T → (Spec (CommRingCat.of ℂ) ⟶ X)}
    {b : Spec (CommRingCat.of ℂ) ⟶ Spec R} (hN : N.IsProjEmbedding s) (hp : ∀ i : ι, Q (p · i))
    (h_coords : ∀ᶠ w : T in 𝓝 w₀, N.IsHomogeneousCoords (φ w) (p w))
    (h_over : ∀ w : T, φ w ≫ s = b) : HasGermAt Q φ w₀ := by
  -- The chart `N.opens i` with `p w₀ i ≠ 0` is affine, its sections are polynomials `π F` in the
  -- affine coordinates, and these are `p w j / p w i` at `φ w`.
  obtain ⟨i, hi⟩ : ∃ i : ι, p w₀ i ≠ 0 := h_coords.self_of_nhds.exists_ne_zero
  obtain ⟨affine, π, π_surj, -, ev_π⟩ := hN.exists_affine_chart i
  obtain ⟨p_cont, p_comp⟩ := hQ.comp hp
  have near : ∀ᶠ w : T in 𝓝 w₀, p w i ≠ 0 := (p_cont.apply_nhds i).eventually_ne hi
  have coord (j : ι) : AnalyticAt ℂ (fun q : ι → ℂ ↦ q j / q i) (p w₀) :=
    ContDiffAt.analyticAt (by fun_prop (disch := exact hi))
  have in_chart : ∀ᶠ w : T in 𝓝 w₀, LandsIn (φ w) (N.opens i) := by
    filter_upwards [near, h_coords] with w p_ne coords_w using (coords_w i).left.mpr p_ne.isUnit
  refine of_affine affine in_chart (π_surj.forall.mpr fun F ↦ ?_)
  have ev_F : ∀ᶠ w : T in 𝓝 w₀,
      MvPolynomial.aeval (fun j ↦ p w j / p w i) (F.map (preimage b).hom) =
        PointFn.ofSection (π F) (CommRingCat.of ℂ) (φ w) := by
    filter_upwards [near, h_coords, in_chart] with w p_ne coords_w in_chart_w
    have affine_coords (j : ι) : N.transition i j (CommRingCat.of ℂ) (φ w) = p w j / p w i := by
      rw [(coords_w i).right j p_ne.isUnit, Ring.inverse_eq_inv', div_eq_mul_inv]
    rw [ev_π in_chart_w, h_over, funext affine_coords]
    simp [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map]
  exact p_comp (.aeval_mvPolynomial coord (F.map (preimage b).hom)) ev_F

end HasGermAt

end Germs

/-! ### Immersions and tangent vectors of group schemes -/

end HolomorphicFamily

end New

/-!
## Linear lifts, lattice indices and counting torsion points

A uniformisation (`New.Uniformisation`) identifies the sections of A with V modulo its period
lattice `lattice`, the kernel of `expMap`.

* `New.Uniformisation.linear_ext`: a continuous ℂ-linear map into V is determined by its composite
  with the uniformising map.
* `New.relIndex_comap_eq_det_mul_conj_det`: for an injective ℂ-linear F preserving a lattice L, the
  index of L in F⁻¹(L) is |det F|².
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
-/

section TorsionOfTorus

open _root_.Int _root_.Complex _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.LinearMap _root_.ComplexConjugate _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Module

namespace New

variable {O : Type} [CommRing O] [ValuativeArc O]
  {A : Over (AlgebraicGeometry.Spec (CommRingCat.of O))} [AddObj A] {V : Type} {V' : Type*}
  [FinComplexSpace V] [FinComplexSpace V'] (u : Uniformisation (O := O) A V)

/-- Let O be a valuation ring with fraction field ℂ, A a commutative group scheme over O, and u a
uniformisation, with V / u.lattice ≅ A(O) and dim V = d. For m ≠ 0, exactly m^{2d} points of A(O)
are killed by m. -/
lemma Uniformisation.card_torsion (u : Uniformisation A V) {m : ℕ} (hm : m ≠ 0) :
    Nat.card {y : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of O))) ⟶ A // m • y = 0} =
      m ^ (finrank ℂ V * 2) := by
  -- The `m`-torsion is the image under `u.expMap` of `F⁻¹ L`, for `F` the multiplication by `m` on
  -- `V` and `L = u.lattice` the kernel of `u.expMap`. So its order is the index of `L` in `F⁻¹ L`,
  -- `|det F|²`.
  let F : V →ₗ[ℂ] V := (m : ℂ) • 1
  have hF (z : V) : F z = m • z := Nat.cast_smul_eq_nsmul ℂ m z
  have h_ker : u.expMap.ker = u.lattice.toAddSubgroup := (AddSubgroup.ext u.eq_zero_iff).symm
  have h_comap : (nsmulAddMonoidHom m).ker.comap u.expMap = u.lattice.toAddSubgroup.comap F :=
    AddSubgroup.ext fun z ↦ by simp [hF]
  have h_card : Nat.card {y : 𝟙_ _ ⟶ A // m • y = 0} =
      relIndex u.lattice.toAddSubgroup (u.lattice.toAddSubgroup.comap F) := by
    rw [← h_comap, ← h_ker, relIndex_ker, map_comap_eq_self_of_surjective u.surjective]
    rfl
  have h_index : relIndex u.lattice.toAddSubgroup (u.lattice.toAddSubgroup.comap F) = F.det * conj
    F.det :=
    relIndex_comap_eq_det_mul_conj_det (fun z hz ↦ by simpa only [hF] using nsmul_mem hz m)
      (lsmul_injective (Nat.cast_ne_zero.mpr hm))
  have h_det : F.det = (m : ℂ) ^ finrank ℂ V := by simp [F]
  rw [h_card, ← Nat.cast_inj (R := ℂ), h_index, h_det]
  simp [pow_mul, sq]

end New

end TorsionOfTorus

/-!
## Theta coordinates under operations on line bundles

Line bundles `New.LineBundle` are given by a cover and a cocycle; a section `w` is a family of
functions on points, one for each chart, and a frame is a section that vanishes nowhere.

* `New.Uniformisation.atGeneric_add`, `New.Uniformisation.atGeneric_add_of_mem`: on complex
  points the uniformising map turns addition into translation and is periodic for its lattice.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: theta coordinates under pull-back, powers, translation and tensor
  product.
* `New.HasThetaCoords.exists_theta_of_isSection`: a section of `N ⊗ M⁻¹` is given by a theta
  function of the quotient type.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.LineBundle _root_.Submodule

variable {O : Type} [CommRing O] [ValuativeArc O]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of O))} {ι κ V : Type} {V' : Type}
  [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V}
  {B B' : ThetaTori.LatticeForm L} {χ χ' : V → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}
  {S : AlgebraicGeometry.Scheme} {e : V → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S)}
  {N : LineBundle S ι} {M : LineBundle S κ} [AddObj X] (u : Uniformisation (O := O) X V)

namespace HasThetaCoords

/-- Let `N` have theta coordinates `θ` along `e`, let `F` be a complex linear map that sends `L'`
into `L`, and let `f` send the point `e' z` to `e (F z)`. Then the pull-back of `N` along `f` has
theta coordinates `θ ∘ F` along `e'`, of the type pulled back along `F`. -/
lemma pull (h : HasThetaCoords L e N B χ θ) {S' : AlgebraicGeometry.Scheme} {L' : Submodule ℤ V'}
    {e' : V' → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S')} {f : S' ⟶ S} (F : V' →L[ℂ] V)
    (he : ∀ z : V', e (F z) = e' z ≫ f) (hF : ∀ l ∈ L', F l ∈ L) :
    HasThetaCoords L' e' (N.pull f) (B.pullForm F) (χ ∘ F) (θ ∘ F) where
  isLinearSystem := h.isLinearSystem.pull f
  isAppellHumbert :=
    { re_symm v w := by simpa using h.isAppellHumbert.re_symm (F v) (F w)
      norm_eq_one l hl := h.isAppellHumbert.norm_eq_one (F l) (hF l hl)
      semicharacter l hl m hm := by
        simpa [riemannForm_def] using h.isAppellHumbert.semicharacter _ (hF l hl) _ (hF m hm) }
  mem_thetaSpace i :=
    ⟨(h.mem_thetaSpace i).1.comp F.differentiable,
      fun l hl z ↦ by simpa using (h.mem_thetaSpace i).2 _ (hF l hl) (F z)⟩
  hasFieldCoords z := show N.IsHomogeneousCoords (e' z ≫ f) (θ (F z)) by
    simpa only [he z] using h.hasFieldCoords (F z)

/-- Let θ and θ' give theta coordinates of types (B, χ) for N and (B', χ') for M along e. Then the
products θ_i·θ'_a give theta coordinates for the tensor product N ⊗ M, of type (B + B', χχ'). -/
lemma mul (h : HasThetaCoords L e N B χ θ) (h' : HasThetaCoords L e M B' χ' θ') :
    HasThetaCoords L e (N.mul M) (B + B') (χ * χ') fun (z : V) (p : ι × κ) ↦ θ z p.1 * θ' z p.2
    where
  isLinearSystem := h.isLinearSystem.mul h'.isLinearSystem
  isAppellHumbert := h.isAppellHumbert.add h'.isAppellHumbert
  mem_thetaSpace p := thetaSpace.mul (h.mem_thetaSpace p.1) (h'.mem_thetaSpace p.2)
  hasFieldCoords z := (h.hasFieldCoords z).mul (h'.hasFieldCoords z)

end HasThetaCoords

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GaloisCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Complex points over countable rings, Zariski generic members and Galois coverings

This file collects tools for passing between points of schemes over a countable ring and complex
points, and for building Galois coverings from complex points: extensions of embeddings of countable
rings into ℂ, an injective character of the algebraic closure of a finite field, Zariski generic
members of holomorphic families, reduced closures of families of complex points, and criteria for
coverings to be étale or smooth.

## Main definitions and results

* `New.exists_ringEquiv_extend`: two embeddings of a countable ring, into `ℂ` and into an
  algebraically closed field of the same cardinality, are matched by an isomorphism of the fields
  (Steinitz's classification, relative to the ring).
* `New.exists_ringHom_complex_extend` lets one view a point over a field of cardinality at most that
  of ℂ as a complex point, compatibly with given embeddings of a countable base ring in the field
  and in ℂ.
* `New.Variety.exists_generic_member`: if `X` is locally of finite type over a countable ring and
  `φ` is a holomorphic family of complex points of `X` on a connected open set `U`, some `φ b`
  specialises, in the Zariski topology, to every `φ c`.
* `New.Variety.ReducedClosure`: the reduced closure in a finite product of schemes over `S` of a
  family of complex points; `New.Variety.ReducedClosure.exists_lift` constructs maps between two
  such closures.
* `New.Variety.isGaloisCovering_of_complex_points`: over a countable domain whose maps to fields of
  characteristic 0 are injective, a surjective map from a proper to a separated scheme, with a
  finite group acting simply transitively on its fibres of complex points, is a Galois covering.
* `New.Variety.IsGaloisCovering.smoothOfRelativeDimension_baseChange`: for a Galois covering
  `W → Z` over a domain `R`, with `W` proper and reduced and `Z` separated and smooth, the base
  change of `W` to a field of characteristic 0 containing `R` is smooth.

Notions from other files:
* `New.Variety.IsGaloisCovering`: Δ is a finite group of automorphisms of W over c : W → Z, c is
  surjective, and Δ acts simply transitively on the fibres of c on points with values in fields of
  characteristic 0.
* `New.LandsIn t U`: the morphism t lands in the open U, that is, the preimage of U is everything.
* `New.HolomorphicAt φ w`: for every function regular on an open set containing φ w, the nearby
  members of the family φ land in that open set and the function pulls back to one analytic at w.
  The parameter space is a finite-dimensional complex normed space (`FinComplexSpace`).
* `New.IsSeparatingFamily ξ`: the scheme is reduced and the complex points ξ z are dense in it.

## Relation to the literature

The isomorphisms of fields come from Steinitz's theorem, and the étaleness criterion is that of
Chase–Harrison–Rosenberg.
-/

noncomputable section

/-! ## Steinitz's theorem relative to a countable ring -/

/-! ## Extension of embeddings of a countable ring into ℂ -/

/-!
## A faithful character of the units of the algebraic closure of a finite field

`New.faithfulChar k` is chosen among the injective multiplicative characters from the algebraic
closure of the finite field `k` to `ℂ`. `New.exists_injective_mulChar` shows that such a character
exists, using Teichmüller lifts to Witt vectors, so the chosen character is injective
(`New.faithfulChar_injective`).
-/

namespace New.Variety

/-!
## Zariski generic members of holomorphic families of complex points

Idea: over a countable base, an affine open of finite type has countably many functions, so Baire's
theorem and the identity theorem give a `b` at which no function vanishes unless it vanishes along
all of `φ` nearby.
-/

/-! ## Reduced closures in products and Galois coverings -/

section GaloisCovers

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.RingHom _root_.CategoryTheory.Over _root_.GRHReadable.Set _root_.Set _root_.AlgebraicGeometry.Scheme _root_.IsArtinianRing _root_.Pi _root_.CategoryTheory.Pi _root_.CategoryTheory.Limits.Pi _root_.CategoryTheory.Limits.pullback _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Set.Quotient _root_.Ideal.Quotient _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Module _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.FormallyUnramified _root_.RingHom.FormallyUnramified _root_.Algebra.FormallyUnramified _root_.AlgebraicGeometry.LocallyQuasiFinite _root_.AlgebraicGeometry.IsOpenImmersion _root_.IsLocalization _root_.IsIntegralClosure _root_.Ideal.IsIntegralClosure

attribute [local instance low] Fintype.ofFinite

-- `S` is the base scheme, `b` a complex point of it, and `F j a` a complex point of the factor
-- `Z j` over `b`, for `j` in the finite set `J` and `a` in the index set `A`.
variable {S : Scheme} {b : Spec (of ℂ) ⟶ S} {J A : Type} [Finite J] {Z : J → Over S}
  {F : (j : J) → A → (Over.mk b ⟶ Z j)}

/-- Two morphisms over `S` to a reduced closure `C.scheme` agree as soon as their composites with
all projections `C.proj j` to the factors agree. -/
lemma ReducedClosure.hom_ext (C : ReducedClosure F) {T : Over S} {f g : T ⟶ C.scheme}
    (h : ∀ j : J, f ≫ C.proj j = g ≫ C.proj j) : f = g :=
  (mono_of_mono_left C.incl).right_cancellation f g (Pi.hom_ext _ _ h)

end GaloisCovers

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.TorsionSizes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.ThetaTori.LatticeForm end GRHReadable.New.ThetaTori.LatticeForm
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sizes of theta functions at torsion points: products, bounds and shift bounds

Theta functions (`New.RealComplexForm.thetaSpace`) on a complex torus `V / L`, measured at the
torsion points by a valuation `v` on `ℂ`. The degree is a form `B` (a `LatticeForm L`: it has
complex values B x y, and degrees are added and scaled by reals) with Appell–Humbert data
`New.IsAppellHumbert` and Riemann form `New.RealComplexForm.riemannForm`;
`New.RealComplexForm.thetaShift` is translation with the exponential factor that keeps the degree.
The size `New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is
`v (exp (-B x x / 2) * f x)`, and `New.ThetaTori.LatticeForm.sizes` is the set of all sizes of
degree `B`, over all multipliers χ of finite order with `New.ThetaTori.IsAmpleType`. Roots of unity
have valuation `1`, so sizes are periodic and do not see these multipliers.

* `New.ThetaTori.mul_shift_mem_sizes`: products of sizes with torsion translates of sizes are sizes.
* `New.ThetaTori.bddAbove_of_mem_sizes`, `New.ThetaTori.IsAmpleType.thetaNorm_pos`: sizes are
  bounded, and the sup norm of `f ≠ 0` is positive.
* `New.ThetaTori.eq_zero_of_torsionPoints`: a holomorphic function that vanishes at all torsion
  points is zero.
* `New.ThetaTori.LatticeForm.HasShiftBound`: the bound `φ ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)`. It passes
  from `B` to `B'` when the Riemann form of `B - B'` is positive
  (`New.ThetaTori.LatticeForm.HasShiftBound.of_isPosRiemann_sub`), and with `C = 1` it compares
  products of translates (`New.ThetaTori.mul_le_iSup_of_hasShiftBound`).

Notions from other files:
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.RealComplexForm.dualLattice`: The dual of L for the Riemann form E of B: the v in V with E(v,
  l) an integer for all l in L.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

noncomputable section

namespace New.ThetaTori

open _root_.GRHReadable.Function _root_.Function _root_.Complex _root_.Function.Complex _root_.GRHReadable.NNReal _root_.NNReal _root_.Module _root_.Filter _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.Quotient _root_.Module.Quotient _root_.Submodule.Quotient _root_.Set.Quotient _root_.ZSpan _root_.GRHReadable.New.thetaSpace

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}

/-! ### Definitions -/

variable (v : Valuation ℂ ℝ≥0) (B B' : LatticeForm L)

open _root_.GRHReadable.New.ThetaTori.LatticeForm

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ g : V → ℂ}
  {φ ψ : ↥(torsionPoints L) → ℝ≥0} {C : ℝ≥0} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

/-! ### Products, translates and periodicity of sizes -/

variable [IsFullRankLattice L]

/-! ### Finiteness and density of torsion points -/

/-- Let `L` be a full-rank lattice in `V`, `v` a valuation on ℂ, `x`, `y`, `w` torsion points, and
φ, ψ sizes of degrees `B`, `B'` (`sizes`: functions x ↦ v(exp(−B(x, x)/2)·f(x)) on the torsion
points, for f a twisted theta function of degree B). Suppose every size ρ of degree B + B' satisfies
(sup ρ)² ≤ sup_z ρ(z)·ρ(z + (y − x − w)), which is `HasShiftBound` for y − x − w with C = 1. Then
φ(x)ψ(y) ≤ sup_z φ(z)ψ(z + w). -/
lemma mul_le_iSup_of_hasShiftBound (hφ : φ ∈ B.sizes v) (hψ : ψ ∈ B'.sizes v)
    (h_shift : (B + B').HasShiftBound v (y - x - w) 1) :
    φ x * ψ y ≤ ⨆ z : ↥(torsionPoints L), φ z * ψ (z + w) := by
  -- With `d = y - x - w`, let `ρ k` be the sup of `φ · ψ (· + w + k d)`. Then `ρ n = ρ 0` for
  -- some `n ≠ 0`, and `ρ (k + 1) ^ 2 ≤ ρ k * ρ (k + 2)`. If the claim failed then `ρ 0 < ρ 1`, and
  -- by log-convexity `ρ` would be strictly increasing, against `ρ n = ρ 0`.
  set d : torsionPoints L := y - x - w with hd
  let ρ (k : ℕ) : ℝ≥0 := ⨆ z, φ z * ψ (z + (w + k • d))
  have h_le (k : ℕ) (z : torsionPoints L) : φ z * ψ (z + (w + k • d)) ≤ ρ k :=
    le_iSup_of_mem_sizes (mul_shift_mem_sizes hφ hψ _) z
  obtain ⟨n, hn, hnd⟩ := d.property
  -- `n • d` lies in the lattice, and sizes are periodic
  have h_per : ρ 0 = ρ n :=
    iSup_congr fun z ↦
      congrArg _ (factorsThrough_mkQ_of_mem_sizes hψ (by simpa [← mk_smul] using hnd))
  -- log-convexity: the hypothesis for the size `F = φ · ψ (· + w + (k + 1) d)`, with the four
  -- factors of `F z * F (z + d)` regrouped
  have h_convex (k : ℕ) : ρ (k + 1) * ρ (k + 1) ≤ ρ k * ρ (k + 1 + 1) := by
    let F (z : torsionPoints L) : ℝ≥0 := φ z * ψ (z + (w + (k + 1) • d))
    calc ρ (k + 1) * ρ (k + 1) = ⨆ z, F z ^ 2 := by rw [← sq, iSup_pow]
      _ ≤ 1 * ⨆ z, F z * F (z + d) := ciSup_le' (h_shift _ (mul_shift_mem_sizes hφ hψ _))
      _ = ⨆ z, φ (z + d) * ψ (z + d + (w + k • d)) * (φ z * ψ (z + (w + (k + 1 + 1) • d))) := by
        grind [succ_nsmul]
      _ ≤ ρ k * ρ (k + 1 + 1) := ciSup_le' fun z ↦ mul_le_mul' (h_le k (z + d)) (h_le _ z)
  by_contra! h_lt
  have h_step (k : ℕ) : ρ k < ρ (k + 1) := by
    induction k with
    | zero =>
      exact lt_of_lt_of_le (by simpa [ρ, hd] using h_lt) (h_le _ x)
    -- `ρ k * ρ (k + 1) < ρ (k + 1) ^ 2 ≤ ρ k * ρ (k + 2)`
    | succ k ih => nlinarith [h_convex k, (zero_le : 0 ≤ ρ k)]
  exact (strictMono_nat_of_lt_succ h_step hn.pos).ne h_per

end New.ThetaTori

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaNormality.NormalGeneration
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfWittCFlat _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orthogonality of theta translates and balls of integral theta functions

Theta functions for a full lattice `L` with Appell–Humbert data with positive Riemann form
(`New.IsPosRiemann`) are acted on by the translations `New.RealComplexForm.thetaShift B a` by the
dual lattice. The file proves an orthogonality relation for these translates. It then studies the
balls of a sup norm ‖f‖ on theta functions, built from the values at torsion points.

## Main definitions and results

* `New.IsAppellHumbert.sum_shift_mul_shift`: the orthogonality relation for the translates of two
  theta functions.
* `New.IsAppellHumbert.exists_proportional_orbit_lattice`: over a valuation ring of `ℂ`, the modules
  generated by the translates of two finite families are proportional. This needs that neither
  family is zero. It also needs a natural number that is a unit of the ring and kills the dual
  lattice modulo `L`.
* `New.ThetaTori.HasGoodReduction.normBall`: the theta functions of norm at most ‖f‖.
* `New.ThetaTori.HasGoodReduction.mem_of_mem_normBall` (from
  `New.ThetaTori.HasGoodReduction.exists_smul_thetaNorm_eq`): if f is also a theta function for an
  Appell–Humbert datum (L₀, B, ζ), L₀ ⊇ L, a module that contains the translates
  `New.RealComplexForm.thetaShift B u f` of f by the dual of L₀ contains the theta functions for
  (L₀, B, ζ) in the ball of f. The later results rest on this.
* `New.ThetaTori.HasGoodReduction.normBall_pow_pow`: if f is also a theta function for an
  Appell–Humbert datum (L₀, B, ζ) with L₀ ⊇ L/r, the r ^ j-th power of the ball of f is the ball of
  f ^ r ^ j.
* `New.ThetaTori.HasGoodReduction.finrank_reduction_eq`: the reduction of a finitely generated ball
  has dimension dim `New.RealComplexForm.thetaSpace`.

Notions from other files:
* `New.RealComplexForm.thetaShift`: The twisted translation by `a`, a complex-linear map on all
  functions `V → ℂ`: `thetaShift B a f z = exp (-(B a z + B a a / 2)) * f (z + a)`.
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.ThetaTori.IsAmpleType`: (L, B, χ) is an Appell–Humbert datum with positive Riemann form, and
  χ has finite order on L: χⁿ = 1 there for some n ≠ 0.

## Relation to the literature

Known result: Schur orthogonality for the theta group of a polarised complex torus. This is
`New.IsAppellHumbert.sum_shift_mul_shift`.

See also `Lib.Shimura.ThetaNormality.RiemannRelation` and
`Lib.Shimura.ComplexTheta.DimensionFormula`.
-/

/-!
## Orthogonality of theta translates and proportional orbit lattices

The translations `New.RealComplexForm.thetaShift B a` by the dual lattice
`New.RealComplexForm.dualLattice` act on the theta functions `New.RealComplexForm.thetaSpace`, a
space whose dimension is the square root of the index of `L` in the dual lattice. The results of
this section are for Appell–Humbert data (`New.IsAppellHumbert`) with positive Riemann form
(`New.IsPosRiemann`) on a full lattice `L`.
-/

namespace New

open _root_.Module _root_.LinearMap _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.QuotientAddGroup _root_.ValuationRing

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B]

/-- Let `O` be a valuation ring with fraction field `ℂ`, and `f`, `g` finite families of theta
functions. Suppose that (a) a natural number that is a unit of `O` kills the dual lattice modulo
`L`, (b) neither family is zero, and (c) the weights `c` are such that, for `a` in the dual lattice,
`c a * c (-a)` is the image of a unit of `O`. Then for some `γ ≠ 0`, an `O`-module stable under
the translations `c a • thetaShift B a` contains all `g k` iff it contains all `γ • f i`. -/
lemma IsAppellHumbert.exists_proportional_orbit_lattice {O : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Algebra O ℂ] [IsFractionRing O ℂ] {ι κ : Type} [Finite ι] [Finite κ]
    (f : ι → B.thetaSpace χ) (g : κ → B.thetaSpace χ) (i : ι) (k : κ) (c : V → ℂ) {N : ℕ}
    (hN : IsUnit (N : O)) (hN_kills : ∀ a ∈ B.dualLattice, N • a ∈ L) (hf : f i ≠ 0) (hg : g k ≠ 0)
    (hc : ∀ a ∈ B.dualLattice, ∃ e : Oˣ, algebraMap O ℂ e = c a * c (-a)) :
    ∃ γ ≠ (0 : ℂ), ∀ M : Submodule O (V → ℂ),
      (∀ a ∈ B.dualLattice, ∀ x ∈ M, c a • B.thetaShift a x ∈ M) →
      ((∀ k : κ, (g k).val ∈ M) ↔ ∀ i : ι, γ • (f i).val ∈ M) := by
  -- Fix `z` with `f i z ≠ 0`, and let `A s` be the weighted translation by `-s`. By orthogonality,
  -- a stable module containing `x` contains `(x z / q) • y` once all `A s y z / q` are integral.
  -- Take for `γ` the ratio `A t (g k₀) z / A s (f i₀) z`, each of largest valuation in its family.
  obtain ⟨z, hz⟩ : ∃ z : V, (f i).val z ≠ (0 : B.thetaSpace χ).val z :=
    ne_iff.mp fun h_eq ↦ hf (Subtype.ext h_eq)
  let H : AddSubgroup B.dualLattice := (L.submoduleOf B.dualLattice).toAddSubgroup
  -- `G`, the dual lattice modulo `L`, is finite, and its order divides a power of `N`.
  let G : Type := B.dualLattice ⧸ H
  have h_finite : Finite G := hB.finite_dualLattice_quotient
  have h_fintype : Fintype G := Fintype.ofFinite G
  have card_unit : IsUnit (Nat.card G : O) :=
    hB.isUnit_natCard_dualLattice_quotient_of_nsmul_mem hN hN_kills
  let A (s : G) : End ℂ (B.thetaSpace χ) := c (-s.out) • hB.thetaShiftEnd (-s.out)
  have inv_mem (s : G) : ∃ e : O, algebraMap O ℂ e * c s.out * c (-s.out) = 1 := by
    obtain ⟨e, he_eq⟩ := hc s.out s.out.property
    exact ⟨↑e⁻¹, by simp [mul_assoc, ← he_eq]⟩
  choose e he_mul using inv_mem
  -- `sum_shift_mul_shift`, divided by `q`, with the weights inserted by `e s * c s * c (-s) = 1`.
  have expand (x y : B.thetaSpace χ) (q : ℂ) :
      (Nat.card G : O) • (x.val z / q) • y.val =
        finrank ℂ (B.thetaSpace χ) •
          ∑ s, e s • ((A s y).val z / q) • c s.out • B.thetaShift s.out x := by
    funext w
    -- the family is a set of representatives `s.out`, which translation by `t` permutes modulo `L`
    have h_perm (t : B.dualLattice) : ∃ e : G ≃ G, ∀ s : G, (t + s.out - (e s).out).val ∈ L :=
      ⟨.addLeft ↑t, fun s ↦ (eq_iff_sub_mem (N := H)).mp (by simp)⟩
    have orthogonality := sum_shift_mul_shift G (fun s ↦ s.out) h_perm x y z w
    trans q⁻¹ * (card G * x.val z * y.val w)
    · simp [Algebra.smul_def, field]
    · -- termwise, the weights cancel by `e s * c s * c (-s) = 1`
      simp [← orthogonality, ← hB.finrank_thetaSpace_sq, Finset.mul_sum, A, Algebra.smul_def,
        mul_mul_div_mul_eq_inv_mul_of_mul_mul_eq_one, he_mul]
  -- Among the values `A s (u j) z` of a non-zero family, one of largest valuation divides all the
  -- others; it is not zero, or else all values vanish and `expand` gives `f i z • u k = 0`.
  have exists_max {ι : Type} [Finite ι] {u : ι → B.thetaSpace χ} {k : ι} (hu : u k ≠ 0) :
      ∃ (j : ι) (s : G), (A s (u j)).val z ≠ 0 ∧
        ∀ (j' : ι) (s' : G), ∃ b : O,
          algebraMap O ℂ b = (A s' (u j')).val z / (A s (u j)).val z := by
    have h_nonempty : Nonempty ι := ⟨k⟩
    obtain ⟨⟨j, s⟩, h_max⟩ :=
      Finite.exists_max fun p : ι × G ↦ valuation O ℂ ((A p.snd (u p.fst)).val z)
    refine ⟨j, s, fun h_zero ↦ ?_, fun j' s' ↦ ?_⟩
    · -- all values vanish by `h_max`, so the right side of `h_expand` is `0`; the left is not,
      -- as `f i z ≠ 0`, `u k ≠ 0` and the order of `G` is a unit
      have h_all_zero : ∀ (j' : ι) (s' : G), (A s' (u j')).val z = 0 := fun j' s' ↦ by
        simpa [h_zero] using h_max (j', s')
      have h_expand := expand (f i) (u k) 1
      simp_all
    · exact (mem_integer_iff O ℂ _).mp (div_le_one_of_le₀ (h_max (j', s')) zero_le)
  obtain ⟨i₀, s, f_ne, f_max⟩ := exists_max hf
  obtain ⟨k₀, t, g_ne, g_max⟩ := exists_max hg
  let γ : ℂ := (A t (g k₀)).val z / (A s (f i₀)).val z
  refine ⟨γ, div_ne_zero g_ne f_ne, fun M hM ↦ ?_⟩
  -- `(x z / q) • y ∈ M` follows from `expand`, since the order of `G` is a unit of `O`
  have smul_mem (x : B.thetaSpace χ) (hx : x.val ∈ M) (y : B.thetaSpace χ) {q : ℂ}
      (hq : ∀ r : G, ∃ b : O, algebraMap O ℂ b = (A r y).val z / q) :
      (x.val z / q) • y.val ∈ M := by
    choose b hb using hq
    rw [← M.smul_mem_iff_of_isUnit card_unit, expand]
    refine nsmul_mem (sum_mem fun r _ ↦ ?_) _
    simp [← hb, M.smul_mem, hM _ r.out.property _ hx]
  have A_mem (r : G) (x : B.thetaSpace χ) (hx : x.val ∈ M) : (A r x).val ∈ M :=
    hM _ (-r.out).property _ hx
  refine ⟨fun hg_mem j ↦ ?_, fun hf_mem j ↦ ?_⟩
  · -- take `x = A t (g k₀)`, `y = f j` and `q = A s (f i₀) z`, so that `x z / q = γ`
    exact smul_mem (A t (g k₀)) (A_mem t (g k₀) (hg_mem k₀)) (f j) (f_max j)
  · -- take `x = A s (γ • f i₀)`, `y = g j` and `q = A t (g k₀) z`, so that `x z / q = 1`
    have h_ratio : γ * (A s (f i₀)).val z / (A t (g k₀)).val z = 1 := by simp [γ, f_ne, g_ne]
    simpa [h_ratio] using
      smul_mem (A s (γ • f i₀)) (A_mem s (γ • f i₀) (hf_mem i₀)) (g j) (g_max j)

end New

/-!
## Balls of the theta norm under good reduction

Theta functions for (L, B, χ) on V carry a sup norm ‖f‖ = `New.ThetaTori.LatticeForm.thetaNorm`, the
supremum over the torsion points x of V/L of the valuation v of the value
`New.RealComplexForm.thetaShift B x f 0`. The standing hypothesis is
`New.ThetaTori.HasGoodReduction`: the datum is of ample type, the norm is multiplicative, a natural
number that is a v-unit maps the dual lattice `New.RealComplexForm.dualLattice` into L, and r > 1 is
a v-unit.
-/

namespace New.ThetaTori

open _root_.Module _root_.Submodule _root_.GRHReadable.NNReal _root_.NNReal _root_.GRHReadable.Valuation _root_.Valuation _root_.MvPolynomial _root_.GRHReadable.Set _root_.Set _root_.IsLocalRing _root_.Module.IsLocalRing

variable {ι V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} {B : LatticeForm L} {χ g : V → ℂ} {u : V} {f : V → ℂ}
  {v : Valuation ℂ ℝ≥0} {r a : ℕ} {M : Submodule v.valuationSubring (V → ℂ)} (R : Type*)
  {A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) (m : ℕ)

variable [IsFullRankLattice L]

namespace HasGoodReduction

variable (G : HasGoodReduction B χ v r)

include G

/-! ### Consequences of good reduction -/

variable (hf : f ∈ B.thetaSpace χ) (hf_ne : f ≠ 0) {L₀ : Submodule ℤ V} {ζ : V → ℂ}

/-! ### Modules containing the translates of f; normal generation -/

include G hf

attribute [local simp] _root_.GRHReadable.New.ThetaTori.HasGoodReduction.mem_normBall
include hf_ne in
/-- Assume good reduction (`G`), let f ≠ 0 be a theta function for (L, B, χ) (`hf`, `hf_ne`) and for
an Appell–Humbert datum (L₀, B, ζ) (`hAH`, `hf_L₀`) with L ≤ L₀ (`h_le`), let g be a theta function
for (L₀, B, ζ), and let the module M over the valuation ring of the valuation v on ℂ contain the
translates `New.RealComplexForm.thetaShift B u f` of f by the dual lattice of L₀. Then g = c • x
with x in M and ‖g‖ = v(c)‖f‖, where ‖·‖ is the sup norm `New.ThetaTori.LatticeForm.thetaNorm`. -/
lemma exists_smul_thetaNorm_eq (h_le : L ≤ L₀) [IsFullRankLattice L₀]
    (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ) (hg_L₀ : g ∈ B.thetaSpace (L := L₀) ζ)
    (h_shift : ∀ u ∈ B.dualLattice (L := L₀), B.thetaShift u f ∈ M) :
    ∃ c : ℂ, ∃ x ∈ M,
      g = c • x ∧
      B.thetaNorm v g = v c * B.thetaNorm v f := by
  -- By `IsAppellHumbert.exists_proportional_orbit_lattice` a nonzero multiple γ • g lies in the
  -- same shift-stable lattices as f. For balls this gives ‖γ • g‖ = ‖f‖; for the functions all of
  -- whose shifts lie in M, γ • g ∈ M.
  have h_posRiemann : IsPosRiemann B := G.isPosRiemann
  by_cases g0 : g = 0
  · exact ⟨0, 0, zero_mem M, by simp [g0], by simp [g0]⟩
  have h_dual : B.dualLattice (L := L₀) ≤ B.dualLattice := fun u hu l hl ↦ hu l (h_le hl)
  -- The number n that kills the dual of L modulo L is a unit of the valuation ring, and it also
  -- kills the dual of L₀ modulo L₀.
  obtain ⟨n, hn_val, hn_kills⟩ := G.dual_torsion
  have hn_unit : IsUnit (n : v.valuationSubring) :=
    (valuationSubring.integers v).isUnit_of_one' hn_val

  obtain ⟨γ, γ0, h_scale⟩ := hAH.exists_proportional_orbit_lattice ![⟨g, hg_L₀⟩] ![⟨f, hf_L₀⟩]
    0 0 1 hn_unit (fun u hu ↦ h_le (hn_kills u (h_dual hu))) (by simpa using g0)
    (by simpa using hf_ne) (by simp)
  replace h_scale (N : Submodule v.valuationSubring (V → ℂ))
      (hN : ∀ u ∈ B.dualLattice (L := L₀), ∀ x ∈ N, B.thetaShift u x ∈ N) : f ∈ N ↔ γ • g ∈ N := by
    simpa using h_scale N (by simpa using hN)
  -- Balls are stable under shifts, so f and γ • g lie in each other's ball.
  have h_ball (y : V → ℂ) : f ∈ G.normBall y ↔ γ • g ∈ G.normBall y :=
    h_scale (G.normBall y) fun u hu x ↦ G.thetaShift_mem_normBall (h_dual hu)
  have h_norm : B.thetaNorm v f = v γ * B.thetaNorm v g := by
    obtain ⟨hγg_theta, hγg_le⟩ :=
      G.mem_normBall.mp ((h_ball f).mp (G.mem_normBall.mpr ⟨hf, le_rfl⟩))
    rw [← thetaNorm_smul]
    exact le_antisymm
      (G.mem_normBall.mp ((h_ball _).mpr (G.mem_normBall.mpr ⟨hγg_theta, le_rfl⟩))).right hγg_le
  -- The functions all of whose shifts lie in M form a shift-stable lattice: two shifts compose
  -- to one shift up to a factor of valuation 1, as dual vectors are torsion.
  set N : Submodule v.valuationSubring (V → ℂ) :=
    ⨅ b ∈ B.dualLattice (L := L₀), M.comap ((B.thetaShift b).restrictScalars v.valuationSubring)
  have mem_N (x : V → ℂ) : x ∈ N ↔ ∀ b ∈ B.dualLattice (L := L₀), B.thetaShift b x ∈ M := by
    simp [N]
  have hN_stable : ∀ u ∈ B.dualLattice (L := L₀), ∀ x ∈ N, B.thetaShift u x ∈ N := by
    obtain ⟨m, m0, hm_kills⟩ := hAH.exists_nsmul_mem_of_mem_dualLattice
    intro u hu x hx
    refine (mem_N _).mpr fun b hb ↦ ?_
    have h_val : v (Complex.exp (Real.pi * Complex.I * B.riemannForm b u)) = 1 :=
      hAH.valuation_exp_riemannForm ⟨b, m, m0, hm_kills b hb⟩ ⟨u, m, m0, hm_kills u hu⟩
    rw [hAH.thetaShift_thetaShift]
    exact M.smul_mem ⟨_, h_val.le⟩ ((mem_N x).mp hx (b + u) (add_mem hb hu))
  have h_in_N : γ • g ∈ N := (h_scale N hN_stable).mp ((mem_N f).mpr h_shift)
  have h_in_M : γ • g ∈ M := by simpa using (mem_N (γ • g)).mp h_in_N 0 (zero_mem _)
  exact ⟨γ⁻¹, γ • g, h_in_M, by simp [γ0], by simp [h_norm, γ0]⟩

/-- Assume good reduction (`G`), and let f be a theta function for (L, B, χ) (`hf`) and for an
Appell–Humbert datum (L₀, B, ζ) (`hAH`, `hf_L₀`) with L ≤ L₀ (`h_le`). A module M over the valuation
ring of v that contains the translates of f by the dual lattice of L₀ contains every theta
function g for (L₀, B, ζ) that lies in the ball of f (`New.ThetaTori.HasGoodReduction.normBall`). -/
lemma mem_of_mem_normBall (h_le : L ≤ L₀) [IsFullRankLattice L₀]
    (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ) (hg_L₀ : g ∈ B.thetaSpace (L := L₀) ζ)
    (h_shift : ∀ u ∈ B.dualLattice (L := L₀), B.thetaShift u f ∈ M) (hg : g ∈ G.normBall f) :
    g ∈ M := by
  obtain ⟨hg_theta, hg_le⟩ := G.mem_normBall.mp hg
  rcases eq_or_ne f 0 with hf_zero | hf_ne
  · -- The ball of radius 0 contains only 0, since a nonzero theta function has positive norm.
    obtain rfl : g = 0 := by
      by_contra g0
      simp [hf_zero, (G.thetaNorm_pos hg_theta g0).ne'] at hg_le
    exact zero_mem M
  -- Otherwise g = c • x with x ∈ M and v c * ‖f‖ = ‖g‖ ≤ ‖f‖, so c is integral.
  obtain ⟨c, x, hx, rfl, h_norm⟩ := G.exists_smul_thetaNorm_eq hf hf_ne h_le hAH hf_L₀ hg_L₀ h_shift
  have hc : v c ≤ 1 := by simpa [h_norm, G.thetaNorm_pos hf hf_ne] using hg_le
  exact M.smul_mem ⟨c, hc⟩ hx

/-- Assume good reduction `G` for `(B, χ)` at `v` with level `r`: the ample-type conditions,
`v(N) = 1` for some `N` mapping the dual lattice of `L` into `L`, `r > 1` with `v(r) = 1`, and a
multiplicative sup norm. Let `f` be a theta function for `(L, B, χ)` (`hf`) and also for an
Appell–Humbert datum `(L₀, B, ζ)` (`hAH`, `hf_L₀`) with `L₀` containing `r⁻¹L` (`h_div`), and let
`G_nsmul` be good reduction for `(r • B, χ ^ r)`. Here `normBall f` is the module, over the
valuation ring of `v`, of theta functions `g` whose shifted values at every torsion point have
valuation at most `‖f‖`. Then the `r`-th power of this module for `f` equals the corresponding
module for `f ^ r` in degree `r • B`. -/
lemma normBall_pow [IsFullRankLattice L₀] (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ)
    (h_div : ∀ u : V, r • u ∈ L → u ∈ L₀) (G_nsmul : HasGoodReduction (r • B) (χ ^ r) v r) :
    G.normBall f ^ r = G_nsmul.normBall (f ^ r) := by
  -- ≤ is submultiplicativity of the norm. For ≥, by `mem_of_mem_normBall` it is enough to put each
  -- shift of f ^ r by a vector b of the dual of L for r • B into the r-th power of the ball;
  -- `mem_of_mem_normBall` again, now for L₀, reduces this to the shifts of t = f ^ (r - 1) * (shift
  -- of f by r • b).
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, r = a + 1 := le_iff_exists_add'.mp G.one_lt.le
  apply le_antisymm
  · -- Only the definition of the balls is used; the hypotheses that mention `a` go before the
    -- induction.
    simp only [normBall]
    clear G_nsmul h_div G
    induction a with
    | zero => simp
    | succ n ih =>
      refine (mul_le_mul_left ih _).trans ?_
      rw [Submodule.mul_le, thetaNorm_pow, thetaNorm_pow]
      -- A product of theta functions is one, and the sizes multiply point by point. The bounds
      -- range over the type `torsionPoints L`, on which `sizeAt_mul` is stated.
      intro x hx y hy
      simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_iInf] at hx hy ⊢
      rw [succ_nsmul B (n + 1), pow_succ χ (n + 1), pow_succ (B.thetaNorm v f) (n + 1)]
      refine ⟨thetaSpace.mul hx.1 hy.1, fun i ↦ ?_⟩
      have hx_le : v (((n + 1) • B).thetaShift i x 0) ≤ B.thetaNorm v f ^ (n + 1) := hx.2 i
      have hy_le : v (B.thetaShift i y 0) ≤ B.thetaNorm v f := hy.2 i
      show v ((((n + 1) • B + B).thetaShift i (x * y)) 0) ≤
        B.thetaNorm v f ^ (n + 1) * B.thetaNorm v f
      rw [thetaShift_mul, Pi.mul_apply, map_mul]
      exact mul_le_mul' hx_le hy_le
  intro x hx
  have hAH_pow : IsAppellHumbert (L := L₀) ((a + 1) • B) (ζ ^ (a + 1)) := hAH.nsmul (a + 1)
  have hf_mem : f ∈ G.normBall f := G.mem_normBall.mpr ⟨hf, le_rfl⟩
  have hf_pow : f ^ (a + 1) ∈ ((a + 1) • B).thetaSpace (χ ^ (a + 1)) := thetaSpace.pow hf _
  -- By `mem_of_mem_normBall` for L₀ = L it suffices to treat each shift of f ^ r.
  refine G_nsmul.mem_of_mem_normBall hf_pow le_rfl G_nsmul.isAppellHumbert hf_pow
    (G_nsmul.mem_normBall.mp hx).left (fun b hb ↦ ?_) hx
  have hb' : (a + 1) • b ∈ B.dualLattice := mem_dualLattice_nsmul.mp hb
  have h_shift_mem : B.thetaShift ((a + 1) • b) f ∈ G.normBall f :=
    G.thetaShift_mem_normBall hb' hf_mem
  set t : V → ℂ := f ^ a * B.thetaShift ((a + 1) • b) f with ht
  have ht_L : t ∈ ((a + 1) • B).thetaSpace (χ ^ (a + 1)) := by
    rw [succ_nsmul, pow_succ]
    exact thetaSpace.mul (thetaSpace.pow hf a) (G.mem_normBall.mp h_shift_mem).left
  -- For L₀ the product t has the multiplier of the shift of f ^ r by b.
  have ht_L₀ : t ∈ ((a + 1) • B).thetaSpace (L := L₀) fun l ↦
      (ζ ^ (a + 1)) l * ((a + 1) • B).riemannPhase l b := by
    rw [show (fun l ↦ (ζ ^ (a + 1)) l * ((a + 1) • B).riemannPhase l b) =
        ζ ^ a * fun l ↦ ζ l * B.riemannPhase l ((a + 1) • b) by ext l; simp [pow_succ, mul_assoc],
      succ_nsmul B a]
    exact thetaSpace.mul (thetaSpace.pow hf_L₀ a) (hAH.thetaShift_mem hf_L₀ ((a + 1) • b))
  have h_le : L ≤ L₀ := fun l hl ↦ h_div l (nsmul_mem hl (a + 1))
  -- The dual of L₀ for r • B lies in the dual of L for B (`dualLattice_nsmul_le`), and a shift of
  -- t is a product of r shifts of elements of the ball.
  have h_shift_t : ∀ u ∈ ((a + 1) • B).dualLattice (L := L₀),
      ((a + 1) • B).thetaShift u t ∈ G.normBall f ^ (a + 1) := by
    intro u hu
    have hu' : u ∈ B.dualLattice := dualLattice_nsmul_le a.succ_ne_zero h_div hu
    rw [show ((a + 1) • B).thetaShift u t =
        B.thetaShift u f ^ a * B.thetaShift u (B.thetaShift ((a + 1) • b) f) by simp [ht, add_smul]]
    exact mul_mem_mul (pow_mem_pow _ (G.thetaShift_mem_normBall hu' hf_mem) a)
      (G.thetaShift_mem_normBall hu' h_shift_mem)
  -- Good reduction: the norm is multiplicative, so both sides are ‖f‖ ^ r.
  have ha0 : a ≠ 0 := by simpa using G.one_lt.ne'
  have h_norm_t :
      ((a + 1) • B).thetaNorm v t =
        (a • B).thetaNorm v (f ^ a) * B.thetaNorm v (B.thetaShift ((a + 1) • b) f) := by
    rw [succ_nsmul, ht, LatticeForm.thetaNorm, sizeAt_mul]
    exact G.hasMultiplicativeNorm ⟨G.nsmul ha0, thetaSpace.pow hf a⟩
      ⟨G.toIsAmpleType, (G.mem_normBall.mp h_shift_mem).left⟩
  have h_norm_le :
      ((a + 1) • B).thetaNorm v (((a + 1) • B).thetaShift b (f ^ (a + 1))) ≤
        ((a + 1) • B).thetaNorm v t := by
    rw [G_nsmul.thetaNorm_thetaShift hb, h_norm_t, G.thetaNorm_thetaShift hb', thetaNorm_pow,
      thetaNorm_pow, pow_succ]
  -- t is a theta function for both lattices and the shift of f ^ r by b lies in its ball, so
  -- `mem_of_mem_normBall` for L₀ puts that shift into the power of the ball of f.
  exact G_nsmul.mem_of_mem_normBall ht_L h_le (hAH_pow.mul_riemannPhase b) ht_L₀
    (hAH_pow.thetaShift_mem (thetaSpace.pow hf_L₀ _) b) h_shift_t
    (G_nsmul.mem_normBall.mpr ⟨G_nsmul.thetaShift_mem_of_mem_dualLattice hb hf_pow, h_norm_le⟩)

/-- Integral normal generation: assume good reduction (`G`), and let f be a theta function for (L,
B, χ) (`hf`) and also for an Appell–Humbert datum (L₀, B, ζ) (`hAH`, `hf_L₀`) on a lattice L₀
containing r⁻¹L (`h_div`). Then the r^j-th power of the ball of radius ‖f‖ is the ball of radius
‖f^(r^j)‖ in degree r^j B, for the good reduction `New.ThetaTori.HasGoodReduction.pow` of (r ^ j •
B, χ ^ r ^ j); here r > 1, with v(r) = 1, is the level of `G`. -/
lemma normBall_pow_pow [IsFullRankLattice L₀] (hAH : IsAppellHumbert (L := L₀) B ζ)
    (hf_L₀ : f ∈ B.thetaSpace (L := L₀) ζ) (h_div : ∀ u : V, r • u ∈ L → u ∈ L₀) (j : ℕ) :
    G.normBall f ^ r ^ j = (G.pow j).normBall (f ^ r ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h_pow : G.normBall f ^ r ^ (j + 1) = (G.pow j).normBall (f ^ r ^ j) ^ r := by
      rw [pow_succ, pow_mul, ih]
    -- Apply `normBall_pow` to f ^ r ^ j in degree r ^ j • B. The forms r • r ^ j • B and r ^
    -- (j + 1) • B agree; simp rewrites the form under the good-reduction argument of `normBall`.
    rw [h_pow]
    simp_all [pow_add, pow_mul, mul_nsmul, thetaSpace.pow,
      ← (G.pow _).normBall_pow _ (hAH.nsmul _)]

/-! ### Reduction of a ball -/

variable {W : Type} [AddCommGroup W] [Module v.valuationSubring W]
  {ballMap : W →ₗ[v.valuationSubring] V → ℂ}

include hf_ne

/-- Assume good reduction (`G`) for the valuation v on ℂ, with ‖·‖ the theta norm
`New.ThetaTori.LatticeForm.thetaNorm`, and let f ≠ 0 be a theta function for (L, B, χ) (`hf`,
`hf_ne`). Every theta function g for (L, B, χ) is c • y for some c in ℂ and y in the ball of f, with
‖g‖ = v(c)‖f‖. -/
lemma exists_eq_smul_normBall (hg : g ∈ B.thetaSpace χ) :
    ∃ c : ℂ, ∃ y ∈ G.normBall f,
      g = c • y ∧
      B.thetaNorm v g = v c * B.thetaNorm v f := by
  -- `exists_smul_thetaNorm_eq` for L₀ = L and M the ball of f, which contains the shifts of f.
  exact G.exists_smul_thetaNorm_eq hf hf_ne le_rfl G.isAppellHumbert hf hg fun u hu ↦
    G.thetaShift_mem_normBall hu (G.mem_normBall.mpr ⟨hf, le_rfl⟩)

end HasGoodReduction

end New.ThetaTori
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ArcExtension
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Uniformisations over an arc: theta coordinates, Weil pairing and extension of maps

Let `A` be an abelian scheme over an arc `O` (`New.ValuativeArc`, a valuation ring with fraction
field `ℂ`). Let `u : V / Λ ≅ A(O)` be a uniformisation (`New.Uniformisation`) with `Λ = u.lattice`,
and let `L` be a linear system whose coordinates are theta functions (`New.HasThetaCoords`).
Sections of `L` are read as functions on `V`. Lifts of translations then act by twisted
translations, and their commutators are given by the Weil pairing. With these tools, an additive map
`s' : V → A'(O)` that kills `Λ` and has theta coordinates is shown to come from a morphism `A ⟶ A'`
over `O`, not only over `ℂ`.

## Main definitions and results

* `New.Variety.isSeparatingFamily_atGeneric_of_surjective`: the complex points `New.atGeneric` of
  the sections are dense in `A`.
* `New.Variety.thetaEval`, `New.Variety.exists_theta_evaluation`: `H⁰(L)` embeds in the
  functions on `V`, and lifts of translations (`New.Variety.IsTranslationLift`) act by multiples
  of the twisted translations `New.RealComplexForm.thetaShift`.
* `New.Variety.lift_commutator_iff_weil_pairing`: the commutator of two lifts is given by the
  Riemann phase `New.RealComplexForm.riemannPhase`.
* `New.Variety.exists_sections_of_translation_stable`: one scalar puts a finite family of theta
  functions in a stable `O`-module. No orbit of the dual lattice consists only of common zeros.
* `New.Variety.exists_section_of_hasThetaCoords`: a section of `π : A' ⟶ A` through the points
  `s' z`.
* `New.Variety.exists_hom_of_hasThetaCoords`: a homomorphism `A ⟶ A'`, obtained from its graph in
  `A × A'`.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.LineBundle.H0`: The R-module of global sections of L, for a scheme X over R; a section `r`
  has a component `r.val i` (a `New.PointFn`) in each chart `i`.
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.Variety.IsTranslationLift`: The R-linear endomorphism Φ of H⁰(L) is pull-back along the
  translation t_z by the section z followed by some isomorphism t_z^*L ≅ L.

## Relation to the literature

Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre. Here
only maps of complex tori that multiply a theta polarisation by an integer are treated, where the
kernel of the polarisation is killed by a unit of the ring, over any valuation ring of the complex
numbers (not noetherian, any rank). The map and the identity of line bundle classes extend together,
and points extend by properness. Source: S. Bosch, W. Lütkebohmert, M. Raynaud, Néron Models (1990),
1.2/8 and 4.4/1; G. Faltings, C.-L. Chai, Degeneration of Abelian Varieties (1990), I.2.7; L.
Moret-Bailly, Pinceaux de variétés abéliennes, Astérisque 129 (1985), II.3.5.

See also `Lib.Shimura.IntegralModel.UniversalFamily` and `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

namespace New.Variety

section SectionComponents

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} {L : LineBundle X ι} {R : Type} [CommRing R]
  [X.Over (Spec ⟨R⟩)]

lemma _root_.GRHReadable.New.LineBundle.H0.isRegularOn_val (r : L.H0 R) (i : ι) :
    (r.val i).IsRegularOn (L.opens i) :=
  (LineBundle.H0.isSection_val r).left i

end SectionComponents

/-! ## Sections along a uniformisation as theta functions -/

section ComplexComparison

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Over _root_.GRHReadable.New.ValuativeArc _root_.GRHReadable.Function _root_.Function _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant

variable {V ι κ : Type} [FinComplexSpace V]
  {O : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

/-- If the linear system `L` is an embedding and has theta functions as coordinates along `s`, the
family of complex points of `s` is holomorphic. -/
lemma _root_.GRHReadable.New.HasThetaCoords.holomorphicAt [Finite κ] {Λ : Submodule ℤ V}
    {s : V → (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A)}
    {L : LineBundle A.left κ} {B : ThetaTori.LatticeForm Λ} {χ : V → ℂ} {θ : V → κ → ℂ}
    (h : HasThetaCoords (ι := κ) (P := V) Λ (atGeneric s) L B χ θ) (hL : L.IsProjEmbedding A.hom)
    (z : V) :
    HolomorphicAt (atGeneric s) z := by
  -- the homogeneous coordinates `θ` of the points are entire functions
  refine .of_isHomogeneousCoords hL (fun i ↦ ?_) (.of_forall h.hasFieldCoords) fun _ ↦ Over.w _
  exact analyticAt_of_eventually_differentiableAt (.of_forall (h.mem_thetaSpace i).1)

variable [IsAbelianScheme A]
  {L : LineBundle A.left κ} (u : Uniformisation A V) {B : ThetaTori.LatticeForm u.lattice}
  {χ : V → ℂ} {θ : V → κ → ℂ} (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)

include h

/-- Let `L` have theta coordinates `θ` of type `(B, χ)` along `u`, `B` be positive, `n` a unit of
`O`, and `N` an `O`-module of sections of `L` containing the coordinate sections. Suppose that each
`a` in the dual lattice `B.dualLattice` has `n • a ∈ u.lattice` (`h_torsion`), and that the
translation by `a` has a lift that preserves `N` (`h_lift`). For finitely many theta functions `f_j`
(elements of `B.thetaSpace χ`, the space that also holds each coordinate `θ_k`) of type `(B, χ)`
with `f_i ≠ 0` there are `γ ≠ 0` and sections `r_j ∈ N` such that: (a) the `k`-th component of `r_j`
at the point `u.expMap z` is `γ f_j(z)/θ_k(z)` whenever `θ_k(z) ≠ 0`; (b) for every field-valued
point `t`, some component of some `r_j` is nonzero at some translate of `t` by `B.dualLattice`. -/
lemma exists_sections_of_translation_stable [Finite κ] [IsPosRiemann B] {n : ℕ}
    (hn : IsUnit (n : O)) {N : Submodule O (L.H0 O)}
    (h_torsion : ∀ a ∈ B.dualLattice, n • a ∈ u.lattice)
    (h_lift : ∀ a ∈ B.dualLattice,
      ∃ Φ : Module.End O ↥(L.H0 O), IsTranslationLift L (u.expMap a) Φ ∧ N ≤ N.comap Φ)
    (hN : ∀ k : κ, coordSection h.isLinearSystem k ∈ N) {f : ι → V → ℂ} [Finite ι]
    (hf : ∀ j : ι, f j ∈ B.thetaSpace χ) (i : ι) (hf_ne : f i ≠ 0) :
    ∃ γ ≠ (0 : CommRingCat.of ℂ), ∃ r : ι → N,
      -- (a)
      (∀ (j : ι) (k : κ) (z : V), θ z k ≠ 0 →
        (r j : L.H0 O).val k (CommRingCat.of ℂ) (atGeneric u.expMap z) = γ * f j z / θ z k) ∧
      -- (b)
      ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
        ∃ a ∈ B.dualLattice, ∃ (j : ι) (k : κ),
          (r j : L.H0 O).val k ⟨K⟩ (t ≫ (translation (u.expMap a)).left) ≠ 0 := by
  -- Read sections as theta functions through `T`. By
  -- `IsAppellHumbert.exists_proportional_orbit_lattice` there is `γ` such that a module of sections
  -- stable under the lifts `Φ a` holds the coordinates iff it holds all `γ • f j`.
  -- Apply this to `N`, and to the sections that vanish on an orbit.
  let T : L.H0 O →ₗ[O] V → ℂ := thetaEval h
  have hT_iff (r : L.H0 O) (g : V → ℂ) : T r = g ↔ ∀ (k : κ) (z : V), θ z k ≠ 0 →
      r.val k (CommRingCat.of ℂ) (atGeneric u.expMap z) = g z / θ z k := thetaEval_eq_iff h r g
  have hT_coord (k : κ) : T (coordSection h.isLinearSystem k) = fun z : V ↦ θ z k :=
    thetaEval_coordSection h k
  have hT_inj : Function.Injective T := thetaEval_injective u h
  choose! Φ hΦ hΦN using h_lift
  -- each lift `Φ a` acts through `T` as a multiple `c a` of the shift
  have h_shift (a : V) (ha : a ∈ B.dualLattice) :
      ∃ c : ℂ, ∀ r : L.H0 O, T (Φ a r) = c • B.thetaShift a (T r) :=
    exists_thetaEval_eq_smul_thetaShift u h a (Φ a) (hΦ a ha)
  choose! c hc using h_shift
  -- A chart `p` that contains the section `u.expMap 0`.
  obtain ⟨p, hp_in⟩ := L.exists_landsIn (u.expMap 0).left
  have hθ : θ 0 p ≠ 0 := ((h.hasFieldCoords ..).1.1 (hp_in.comp _)).ne_zero
  have hc_unit (a : V) (ha : a ∈ B.dualLattice) : ∃ d : Oˣ, algebraMap O ℂ d = c a * c (-a) := by
    -- `Φ a * Φ (-a)` lifts the identity, so it multiplies by a frame `w`, whose value at the
    -- section `u.expMap 0` is a unit of `O`.
    obtain ⟨w, hw, h_mul⟩ := (hΦ a ha).mul (hΦ _ (neg_mem ha))
    refine ⟨(hw.isUnit_apply (p, p) _ (u.expMap 0).left (by simpa using hp_in)).unit, ?_⟩
    -- evaluate `Φ a (Φ (-a) x)`, for the coordinate `x` of the chart `p`, by `h_mul` and by `hc`
    let x : L.H0 O := coordSection h.isLinearSystem p
    have h_read : (Φ a (Φ (-a) x)).val p (CommRingCat.of ℂ) (atGeneric u.expMap 0) =
        T (Φ a (Φ (-a) x)) 0 / θ 0 p := (hT_iff _ _).mp rfl p 0 hθ
    have h_in : LandsIn (atGeneric u.expMap 0) (L.opens p) := hp_in.comp _
    have h_frame := h_mul x p p (CommRingCat.of ℂ) (atGeneric u.expMap 0) h_in
      (by simpa [← map_add] using h_in)
    -- `↓` (use before the subterms are simplified): without it the goal does not close
    simpa [x, ↓hT_coord, ↓hc, *, h.isAppellHumbert.thetaShift_thetaShift, coordSection, field,
      hw.1.1 _ _, L.transition_self, hp_in.comp, ValuativeArc.genericPt_eq, atGeneric,
      -map_zero] using h_frame.symm.trans h_read
  have h_coord_theta (k : κ) : (fun z : V ↦ θ z k) ∈ B.thetaSpace χ := h.mem_thetaSpace k
  have hp_ne : (⟨_, h_coord_theta p⟩ : B.thetaSpace χ) ≠ 0 := fun h0 ↦
    hθ (congrFun (congrArg Subtype.val h0) 0)
  obtain ⟨γ, hγ, h_scale⟩ := h.isAppellHumbert.exists_proportional_orbit_lattice
    (fun j ↦ ⟨f j, hf j⟩) (fun k ↦ ⟨_, h_coord_theta k⟩) i p c hn h_torsion (by simpa) hp_ne hc_unit
  have h_iff (M : Submodule O (L.H0 O)) (hM : ∀ a ∈ B.dualLattice, ∀ r ∈ M, Φ a r ∈ M) :
      (∀ k : κ, coordSection h.isLinearSystem k ∈ M) ↔
        ∀ j : ι, ∃ r ∈ M, ∀ (i : κ) (z : V), θ z i ≠ 0 →
          r.val i (CommRingCat.of ℂ) (atGeneric u.expMap z) = γ * f j z / θ z i := by
    have h_stable (a : V) (ha : a ∈ B.dualLattice) :
        ∀ x ∈ M.map T, c a • B.thetaShift a x ∈ M.map T :=
      fun _ ⟨r, hr, hx⟩ ↦ ⟨_, hM a ha r hr, by rw [hc a ha, hx]⟩
    simpa [← hT_coord, hT_inj.eq_iff, hT_iff, -Subtype.exists] using h_scale _ h_stable
  choose r hrN hr using (h_iff N hΦN).mp hN
  refine ⟨γ, hγ, fun j ↦ ⟨r j, hrN j⟩, hr, fun K _ t ↦ ?_⟩
  by_contra! h_zero
  -- `Z`, the sections that vanish on the orbit of `t`, is stable under the `Φ a`.
  let Z : Submodule O (L.H0 O) :=
    { carrier := {s | ∀ a ∈ B.dualLattice, ∀ i : κ,
        s.val i (CommRingCat.of K) (t ≫ (translation (u.expMap a)).left) = 0}
      add_mem' := by simp +contextual
      zero_mem' := by simp
      smul_mem' := by simp +contextual [H0_smul] }
  have hZ (b : V) (hb : b ∈ B.dualLattice) (s : L.H0 O) (hs : s ∈ Z) : Φ b s ∈ Z := by
    intro a ha i
    by_cases h_in : LandsIn (t ≫ (translation (u.expMap a)).left) (L.opens i)
    · obtain ⟨w, -, h_mul⟩ := hΦ b hb
      rw [h_mul s i _ _ _ h_in (L.exists_landsIn _).choose_spec]
      refine mul_eq_zero_of_right _ ?_
      simpa [← comp_left, add_assoc, comp_add] using hs (a + b) (add_mem ha hb) _
    · exact LineBundle.H0.val_eq_zero_of_not_landsIn (Φ b s) i _ _ h_in
  -- If `Z` held all `r j`, it would hold the coordinates; but they do not all vanish at `t`.
  obtain ⟨k, hk⟩ := L.exists_landsIn t
  have h_coord : coordSection h.isLinearSystem k ∈ Z :=
    (h_iff Z hZ).mpr (fun j ↦ ⟨r j, fun a ha ↦ h_zero a ha j, hr j⟩) k
  simpa [coordSection, L.transition_self, hk] using h_coord 0 (by simp) k

end ComplexComparison

/-!
## Extension of linear maps to sections and homomorphisms over an arc

`New.HasThetaCoords` says that the coordinates of a linear system at the complex points
`New.atGeneric` are theta functions of type `(B, χ)`. Standing hypotheses: `N` has such coordinates
along `u.expMap`, and the Riemann form of `B` is positive (an instance `IsPosRiemann B`). Further,
`n` is a unit of `O`, and every `a` in the dual lattice of `B` has `n • a ∈ u.lattice`, and the
translation by `u.expMap a` lifts to `N`. Also `s'` kills `u.lattice`, `A'` is proper over `O`, and
`M` is a projective embedding of `A'`.
-/

section ArcExtension

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Over _root_.CategoryTheory.Category _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn

variable {V ι κ O : Type} [FinComplexSpace V] [CommRing O] [ValuativeArc O]
  {A A' : Over (Spec ⟨O⟩)} [AddObj A']
  {s' : V →+ (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A')} [Finite κ]
  [IsAbelianScheme A] [Finite ι]
  (u : Uniformisation A V) {N : LineBundle A.left ι} {B : ThetaTori.LatticeForm u.lattice}
  {χ : V → ℂ} {θ : V → ι → ℂ}
  (h : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ) [IsPosRiemann B]
  (hs' : ∀ l ∈ u.lattice, s' l = 0) {n : ℕ} (hn : IsUnit (n : O))
  (h_tors_lift : ∀ a ∈ B.dualLattice,
    n • a ∈ u.lattice ∧ ∃ Φ : Module.End O ↥(N.H0 O), IsTranslationLift N (u.expMap a) Φ)
  [IsProper A'.hom] {M : LineBundle A'.left κ} (hM : M.IsProjEmbedding A'.hom)

include h hs' hn h_tors_lift hM

/-- Assume the standing hypotheses from the section head (`h`, `IsPosRiemann B`, unit `n` with
`h_tors_lift`, `s'` killing `u.lattice`, `A'` proper, `hM`). Let `π : A' ⟶ A` be a homomorphism that
sends `s' z` to `u.expMap z`. Let the theta coordinates `f` of `M` along `s'` have the same type
`(B, χ)` as those of `N`. Let `ν^* π^* N ⊗ M ^ m` and `ν^* M ⊗ (π^* N) ^ m` have the same class,
where `ν` is multiplication by `n` on `A'` and `m = n ^ 2`. Then `π` has a section `e` that sends
`u.expMap z` to `s' z` and satisfies `[e^* M] = [N]`. -/
lemma exists_section_of_hasThetaCoords (π : A' ⟶ A) [IsAdditive π] {f : V → κ → ℂ}
    {ν : A'.left ⟶ A'.left} {m : ℕ} (hm : n ^ 2 = m) (h_lift : ∀ z : V, s' z ≫ π = u.expMap z)
    (hf : HasThetaCoords u.lattice (atGeneric s') M B χ f) (hν_def : (n • 𝟙 A').left = ν)
    (h_cls :
      (((N.pull π.left).pull ν).mul (M.pow m)).picClass =
        ((M.pull ν).mul ((N.pull π.left).pow m)).picClass) :
    ∃ e : A ⟶ A',
      -- (a) `e` extends the given points
      (∀ z : V, u.expMap z ≫ e = s' z) ∧
      -- (b) `e` pulls `M` back to `N`
      (M.pull e.left).picClass = N.picClass ∧
      -- (c) `e` is a section of `π`
      e ≫ π = 𝟙 A := by
  -- The coordinates `f` of `M`, scaled by `γ`, are sections `r j` of `N`. If they have no common
  -- zero, they define a linear system on `A` that agrees with `M` on the points of the
  -- uniformisation, hence a map `e`. Common zeros are excluded on the closure `Γ` of the `s' z`.
  have hν (z : V) : atGeneric s' ((n : V →L[ℂ] V) z) = atGeneric s' z ≫ ν := by
    simp [atGeneric, ← hν_def, comp_nsmul, ← comp_left]
  have hπ (z : V) : atGeneric u.expMap z = atGeneric s' z ≫ π.left := by simp [atGeneric, ← h_lift]
  -- `n` is a unit of the domain `O`, so `m = n ^ 2` is not `0`
  have hm0 : m ≠ 0 := hm.symm.trans_ne (pow_ne_zero 2 fun h0 ↦ by simp [h0] at hn)
  -- `w` is a frame of the quotient of the two bundles in `h_cls`: an isomorphism between them.
  obtain ⟨w, hw⟩ := picClass_eq_iff.mp h_cls
  obtain ⟨Γ, p, P, _, hP, hΓ⟩ : ∃ (Γ : Scheme) (p : Γ ⟶ A'.left) (P : V → (Spec (.of ℂ) ⟶ Γ)),
      IsClosedImmersion p ∧ (∀ z, P z ≫ p = atGeneric s' z) ∧ IsSeparatingFamily P :=
    exists_reduced_closure _
  have hA : IsSeparatingFamily (atGeneric u.expMap) :=
    isSeparatingFamily_atGeneric_of_surjective u.surjective
  -- `Γ → A` is proper and its image holds the dense points `atGeneric u.expMap z`
  have h_surj : AlgebraicGeometry.Surjective (p ≫ π.left) := hA.2.surjective _ P (by grind)
  -- a coordinate `i₀` of `M` whose theta function does not vanish at `0`
  obtain ⟨i₀, hi₀⟩ := (hf.hasFieldCoords 0).exists_ne_zero
  have hf_ne : (fun z : V ↦ f z i₀) ≠ 0 := ne_of_apply_ne (fun g ↦ g 0) hi₀
  -- Sections `r j` of `N` with value `γ * f z j / θ z i` at `u.expMap z` in chart `i` (`hr`), not
  -- all zero on the orbit of any field-valued point under the dual lattice (`h_orbit`).
  obtain ⟨γ, hγ, r, hr, h_orbit⟩ :=
    exists_sections_of_translation_stable (N := ⊤) u h hn (fun a ha ↦ (h_tors_lift a ha).left)
      (exists_isTranslationLift_top_of_dualLattice u h_tors_lift) (by simp) hf.mem_thetaSpace
      i₀ hf_ne
  -- Both sides of `h_cls` have theta coordinates along `s'`, so `w` at `s' z` is a constant `c`
  -- times their quotient `f (n • z) θ(z) ^ m / (θ (n • z) f(z) ^ m)` (`hw_val`).
  have hθ := h.pull 1 hπ fun _ ↦ id
  have hn_mem (l) (hl : l ∈ u.lattice) : (n : V →L[ℂ] V) l ∈ u.lattice := by
    simpa using nsmul_mem hl n
  obtain ⟨-, -, c, hw_val⟩ :=
    ((hθ.pull _ hν hn_mem).mul (hf.pow _)).riemannForm_eq_of_isFrame
      ((hf.pull _ hν hn_mem).mul (hθ.pow _)) hw (hf.holomorphicAt hM)
      fun l hl ↦ atGeneric_add_of_map_eq_zero s' (hs' l hl)
  have h_nonzero (i : ι) (K : Type) [Field K] (ζ : Spec (.of K) ⟶ Γ)
      (hi : LandsIn (ζ ≫ p ≫ π.left) (N.opens i)) :
      ∃ j : κ, (r j : N.H0 O).val i (.of K) (ζ ≫ p ≫ π.left) ≠ 0 := by
    -- If all `r j` vanish at `ζ`, they vanish on its orbit, which `h_orbit` forbids.
    by_contra h_zero
    obtain ⟨z₀, hz₀, j, a, h_ne⟩ := h_orbit K (ζ ≫ p ≫ π.left)
    refine h_ne ?_
    wlog ha : LandsIn ((ζ ≫ p ≫ π.left) ≫ (translation (u.expMap z₀)).left) (N.opens a)
    · exact LineBundle.H0.val_eq_zero_of_not_landsIn (r j : N.H0 O) a _ _ ha
    -- `T` is the translation by `s' z₀`; `T ≫ ν = ν` because `n • z₀` lies in the lattice.
    obtain ⟨h_tors, -⟩ := h_tors_lift z₀ hz₀
    let T : A'.left ⟶ A'.left := (translation (s' z₀)).left
    have hTν : T ≫ ν = ν := translation_comp_eq_of_nsmul_mem u hs' hν_def h_tors
    have hT (x : V) : atGeneric s' x ≫ T = atGeneric s' (x + z₀) := atGeneric_comp_translation x z₀
    have hTπ : π.left ≫ (translation (u.expMap z₀)).left = T ≫ π.left :=
      comp_translation_eq_translation_comp u π h_lift z₀
    let Q := M.mul (N.pull π.left)
    obtain ⟨⟨b, b₁, b', i'⟩, hb⟩ := (M.mul ((M.pull T).mul (Q.pull ν))).exists_landsIn (ζ ≫ p)
    have hr_reg (j : κ) := LineBundle.H0.isRegularOn_val (r j : N.H0 O)
    have hw_unit (x) := hw.isUnit_apply x (.of K)
    obtain ⟨h_lin, h_ah, h_mem, h_lifts⟩ := hf
    have hM_reg (i j : κ) : (M.transition i j).IsRegularOn (M.opens i) :=
      h_lin.isRegularOn_transition i j
    -- At `s' z` the function `φ b i j` is `(f j / f b) ^ m` times a factor that depends only on
    -- `n • z` modulo the lattice; this factor is invariant under `T`. This gives `key` at the
    -- points `P z`, hence on `Γ`.
    let φ (b : κ) (i : ι) (j : κ) : PointFn A'.left :=
      w ((i', fun _ ↦ b), b', fun _ ↦ i) * ((r j : N.H0 O).val i ^ m).pull π.left
    simp [IsHomogeneousCoords, hTπ, Q, IsFrame, IsSection, IsRegularOn, pow,
      landsIn_iInf] at hw hr_reg hM_reg hw_unit h_lifts h_zero ha hb
    have key : (φ b i b * (M.transition b₁ j ^ m).pull T).pull p _ ζ =
        (φ b₁ a j).pull (p ≫ T) _ ζ := by
      -- Both sides are regular on the open `U` of `Γ` and agree at the `P z` in it; `ζ` is in `U`.
      refine hΓ.pointFn_ext
        (U := p ⁻¹ᵁ (Q.opens (b, i) ⊓ T ⁻¹ᵁ Q.opens (b₁, a) ⊓ ν ⁻¹ᵁ Q.opens (b', i'))) ?_ ?_ ?_ _ ζ
        (by simp [Q, hi, ha, hb])
      · simp +contextual [Q, φ, hw, hr_reg, hM_reg, IsRegularOn]
      · simp +contextual [Q, φ, hw, hr_reg, hTν, reassoc_of% hTν, IsRegularOn]
      · simp +contextual [Q, φ, hw_val, hr, ← assoc, hP, hT, ← hν, h.hasFieldCoords .., h_lifts,
          ← hπ, (h.mem_thetaSpace _).2, (h_mem _).2, h_tors, h_ah.ne_zero,
          mul_pow, div_pow, field]
    -- At `ζ` the left side vanishes, and the right side is a unit times a power of `r j`.
    simpa [φ, hw_unit, h_zero, ha, hb, hi, hm0, hTπ, hTν, reassoc_of% hTν] using key
  -- The `r j` give a map `W` to projective space that pulls the hyperplane class back to `N`.
  obtain ⟨W, hW_cls, hW⟩ :=
    exists_picClass_eq_pull_hyperplane (p ≫ π.left)
      (fun j ↦ LineBundle.H0.isSection_val (r j : N.H0 O)) h_nonzero
  have h_lifts (z : V) :
      ((ProjSpace.hyperplaneBundle κ).pull W).IsHomogeneousCoords (atGeneric u.expMap z) (f z) := by
    obtain ⟨i, hi⟩ := (h.hasFieldCoords z).exists_ne_zero
    simpa [IsHomogeneousCoords, hr, hγ, hi, field] using hW i _ _
      ((h.hasFieldCoords ..).1.2 hi.isUnit)
  -- `u.expMap z` and `s' z` have the same coordinates `f z`, and `M` is an embedding.
  obtain ⟨e, he, heM⟩ :=
    hA.exists_map_of_coords (ProjSpace.isLinearSystem_hyperplaneBundle.pull W) hM h_lifts
      hf.hasFieldCoords
  exact ⟨e, fun z ↦ bijective_restrict_genericPt.injective (he z), by rw [heM, hW_cls],
    hA.hom_ext (by grind)⟩

end ArcExtension

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.GaussSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hermitian tori with multiplications, Gauss sums and unfolding of the Poincaré kernel

Let `V / L` be a complex torus with multiplications `F` by a ring `R` with involution and a
polarising hermitian form `B`. The hypothesis `New.ThetaTori.IsHermitianAction` gives the
compatibilities between these data.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction`: `B` is positive hermitian, its Riemann form is integral on `L`,
  `F (star a)` is adjoint to `F a`, and `star β = 1 - β`.
* `New.ThetaTori.IsHermitianAction.isAppellHumbert`: the canonical multiplier
  `New.ThetaTori.IsHermitianAction.multiplier` of `F β` gives Appell–Humbert data.
* `New.ThetaTori.IsHermitianAction.MulKernel`, `New.ThetaTori.IsHermitianAction.card_mulKernel`: the
  kernel `a⁻¹ L / L` of `a ≠ 0` on the torus has order `|det (F a)|²`.
* `New.ThetaTori.IsHermitianAction.normShift_sum_eq_char_smul`: averaging normalised translates over
  this kernel against a character gives an eigenvector.
* `New.ThetaTori.IsHermitianAction.sum_conj_pow_four_eq_sum_pow_four`: a quadratic Gauss sum over
  `κ⁻¹ L / L` has a real fourth power.
* `New.ThetaTori.IsHermitianAction.isSelfAdjoint_quotMean_pow`: the mean of `x ↦ K(c̄ x, c x)` times
  `conj (det c̄)` has a real fourth power; unfolding writes the mean as a Gauss sum times a Gaussian
  integral.

Notions from other files:
* `New.RealComplexForm.riemannForm`: The Riemann form of B: the alternating real form
  E(u, v) = Im(B(u,v) − B(v,u))/(2π).
* `New.ThetaTori.normalizedShift`: The twisted translation `New.RealComplexForm.thetaShift`,
  f ↦ (z ↦ exp(−B(x, z) − B(x, x)/2) f(z + x)), divided by the canonical multiplier at x.
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.IsAppellHumbert.poincareSeries`:
  K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l), the sum of the terms
  `New.IsAppellHumbert.poincareTerm`.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

noncomputable section

section HermitianAction

open _root_.Complex _root_.ComplexConjugate _root_.QuotientAddGroup _root_.LinearMap _root_.LinearEquiv _root_.NeZero _root_.Algebra.IsAlgebraic

namespace New.ThetaTori

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  (L : Submodule ℤ V) (B : LatticeForm L) (F : R →+* V →L[ℂ] V)
  (β : R) [IsDomain R] [Module.Finite ℤ R]

/-! ### Hermitian data and invertibility of multiplications -/

variable {L B F β} {x y : V} {f : V → ℂ} (h : IsHermitianAction L B F β) (a : R) [NeZero a]

namespace IsHermitianAction

/-! ### Multiplier, normalised translations and kernels -/

variable [IsFullRankLattice L]

include h

/-! ### Finite kernels and their eigenvectors -/

/-- For hermitian data `h` and a full-rank lattice `L`, the kernel `a⁻¹ L / L` of multiplication by
`a ≠ 0` has order `det (F a) * conj (det (F a))`. -/
lemma card_mulKernel : Nat.card (h.MulKernel a) = (F a).det * conj (F a).det :=
  relIndex_comap_eq_det_mul_conj_det (h.map_mem a) (action_injective a)

instance instFintypeMulKernel : Fintype (h.MulKernel a) :=
  -- The index is `|det (F a)|²`, which is not zero as `F a` is injective.
  AddSubgroup.fintypeOfIndexNeZero (ne_of_apply_ne _ ((h.card_mulKernel a).trans_ne
    (by simp [det_eq_zero_iff_ker_ne_bot, ker_eq_bot, action_injective])))

end IsHermitianAction

end New.ThetaTori

end HermitianAction

/-!
## Gauss sums and the mean of the Poincaré kernel

Here `K = h.isAppellHumbert.poincareSeries` is the Poincaré kernel for the multiplier
`h.multiplier`, and `New.quotMean` is the mean over `V / L` (total mass one).
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.PELThetaTori
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.New.PEL end GRHReadable.New.PEL
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# PEL data, the adelic Riemann form and theta coordinates of polarised period maps

Let `E` be a CM field with ring of integers `𝓞 E`. The file sets up the PEL data for the moduli
problem of abelian schemes with an action of `𝓞 E`. It studies polarised period maps
`x : New.ThetaTori.PeriodMap` for such data `D`. With `T = D.dualTorsion` the kernel of the
polarisation, of odd order, and `L = D.lagrangian ≤ T` Lagrangian, the file constructs lattices over
groups of torsion classes and canonical theta coordinates `θ_t` for `t ∈ T`.

## Main definitions and results

* `New.PEL`: the data (rank, polarization type, level, theta structure) and their numerical
  conditions. `New.PEL.levelTorsion` is the torsion of the level.
* `New.PEL.HasClassLaws`: the laws required of the class of the embedding line bundle.
* `New.ThetaTori.PeriodMap`: a period map onto a complex vector space, with a polarisation whose
  Riemann form pulls back to `New.Variety.polarisationForm`.
* `New.Variety.fourierChar_polarisationForm`: if `gᴴ β g = a · 1`, its exponential is a value of
  `New.ψf` in the coordinates of `g`.
* `New.ThetaTori.PeriodMap.latticeOver`: the lattice in `V` over a group `S` of torsion classes.
  `New.ThetaTori.PeriodMap.periodLattice` is the lattice for `S = 0`, and its dual for the Riemann
  form is the lattice over `T` (`New.ThetaTori.PeriodMap.dualLattice_periodLattice`).
* `New.ThetaTori.PeriodMap.thetaCoord`: for `t ∈ T`, the normalised translate `θ_t` by a lift of `t`
  of the theta function `New.ThetaTori.PeriodMap.lagrangianTheta` for the
  lattice over `L`. That theta function is unique up to a scalar.
* `New.ThetaTori.PeriodMap.formSpan_eq_normBall`,
  `New.ThetaTori.PeriodMap.thetaCoord_vector_ne_zero`: at a valuation of good reduction, the forms
  of degree `r^j` in the `θ_t` fill a ball of theta functions. The `θ_t` have no common zero.

Notions from other files:
* `New.ψf`: the standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for
  any a in E with x − a integral.
* `New.Variety.toRealVectors`: the additive map E^n → (∏_v C)^n applying the CM-type embedding
  x ↦ (Φ_v(x))_v to each coordinate.
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with
  f(z + l) = χ(l)·exp(B(l,z) + B(l,l)/2)·f(z) for l in L.
* `New.RealComplexForm.thetaShift`, `New.ThetaTori.normalizedShift`: the twisted translation
  f ↦ exp(−B(a,z) − B(a,a)/2)·f(z + a), and the same divided by the multiplier at a.
* `New.AdelicTorsion`, `New.Variety.frameTorsionClass`: the torsion O_E-module (𝔸_f / Ô)ⁿ of
  n-tuples of finite adeles of E modulo integral ones (an adelic model of (E / O_E)ⁿ), and the
  O_E-linear map sending y in Eⁿ to the class of the adelic vector g⁻¹y in it.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence`, `Lib.Shimura.Uniformisation.AppellHumbert`
and `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

noncomputable section

/-!
## PEL data, good primes and the class laws of a line bundle

* `New.PEL.IsGoodAt`: the ideals of `𝓞 E` at which the data are good.

`star` is complex conjugation, and `New.Pic` is written additively.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.New.Variety _root_.Submodule _root_.GRHReadable.New.Variety.ThetaNull

namespace PEL

end PEL

end New

/-!
## The Riemann form on rational vectors and its adelic character value

* `New.Variety.polarisationForm`: the form `(y, z) ↦ Σ_v 2 Re(Φ_v(ξ) z_vᴴ Φ_v(β) y_v)`.
-/

/-!
## Lattices of polarised period maps and the theta coordinates θ_t

* `New.ThetaTori.ThetaTorus`: period maps on which `𝓞 E` acts by the standard diagonal maps.

The multiplier `New.ThetaTori.PeriodMap.multiplier` is `χ(u) = exp (π i e(β₁ u, u))`, with `e` the
Riemann form of `x.automorphyForm` and `β₁ = D.rescaledBeta`, for which `β₁ + β̄₁ = 1`. The phase
`x.automorphyForm.riemannPhase u w` is exp(2πi·e(u, w)).
-/

namespace New

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule _root_.GRHReadable.New.Variety _root_.Complex _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.thetaSpace _root_.GRHReadable.New.IsAppellHumbert _root_.GRHReadable.New.PEL

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] (D : PEL E)

/-! ### Lifts of torsion classes, the action of `𝓞 E` and theta tori -/

namespace ThetaTori

variable {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E}
  {V : Type} [FinComplexSpace V] (x : PeriodMap D g ℓ V) (s t : D.dualTorsion) {u : V}
  {S S' : AddSubgroup (AdelicTorsion E D.Index)}

namespace PeriodMap

/-! ### Lattices over groups of torsion classes and their duals -/

/-! ### The bicharacter on `T` and the theta coordinates -/

attribute [local semireducible] _root_.GRHReadable.New.ThetaTori.PeriodMap.bicharacter in
/-- Let `c_s` be the character `x.bicharacter` of `T` attached to the chosen lift of `s`. Then
`c_s(-t) = c_t(s)`. -/
lemma bicharacter_neg_eq_swap :
    x.bicharacter (x.torsionLift_mem_latticeOver s) (-t) = x.bicharacter
      (x.torsionLift_mem_latticeOver t) s := by
  simp [bicharacter, x.riemannPhase_rescaledBeta_eq _ _ rfl,
    riemannForm_swap (x.periodPoint (ratLift g t)), RealComplexForm.riemannPhase, torsionLift,
    map_neg_eq_inv]

lemma lagrangianTheta_ne_zero : x.lagrangianTheta ≠ 0 := by
  obtain ⟨h_ne, -⟩ := x.exists_generator_thetaSpace.choose_spec
  exact fun h_zero ↦ h_ne (Subtype.ext h_zero)

/-- Every theta function for the lattice over the Lagrangian subgroup is a complex multiple of
`x.lagrangianTheta`. -/
lemma exists_smul_lagrangianTheta_eq {f : V → ℂ}
    (hf : f ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier) :
    ∃ c : ℂ, c • x.lagrangianTheta = f := by
  obtain ⟨-, h_span⟩ := x.exists_generator_thetaSpace.choose_spec
  obtain ⟨c, hc⟩ := h_span ⟨f, hf⟩
  exact ⟨c, congrArg Subtype.val hc⟩

attribute [local semireducible] _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord in
/-- `θ_t` is a theta function for the lattice over `L`, with the multiplier twisted by
l ↦ exp(2πi·e(l, a_t)), where e is the Riemann form of B and a_t = `x.torsionLift t` is the chosen
lift of t. -/
lemma thetaCoord_mem_thetaSpace_lagrangian :
    x.thetaCoord t ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian)
      fun l : V ↦ x.multiplier l * x.automorphyForm.riemannPhase l (x.torsionLift t) :=
  smul_mem _ _ (thetaShift_mem x.lagrangianTheta_mem_thetaSpace_lagrangian (x.torsionLift t))

attribute [local semireducible] _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord in
lemma thetaCoord_ne_zero : x.thetaCoord t ≠ 0 := by
  -- Translating back by `-x.torsionLift t` gives a nonzero multiple of `x.lagrangianTheta`.
  refine ne_of_apply_ne (x.automorphyForm.thetaShift (-x.torsionLift t)) ?_
  simp [thetaCoord, normalizedShift, x.isAppellHumbert_periodLattice.thetaShift_thetaShift,
    x.lagrangianTheta_ne_zero, canonicalMultiplier]

end PeriodMap

end ThetaTori

namespace ThetaTori

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {g : GL D.Index (𝔸f E)}
  {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E} {V : Type} [FinComplexSpace V]
  (x : PeriodMap D g ℓ V) {s t : D.dualTorsion} {u : V} {S : AddSubgroup (AdelicTorsion E D.Index)}
  {S' : AddSubgroup (AdelicTorsion E D.Index)}

namespace PeriodMap

attribute [local semireducible] _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord in
/-- The theta coordinate at `t` may be computed with any rational vector `y` that represents
`t`. -/
lemma thetaCoord_eq_normalizedShift (y : D.Index → E) (hy : frameTorsionClass g y = t) :
    x.thetaCoord t =
      normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
        x.lagrangianTheta := by
  -- `x.thetaCoord t` is invariant under the normalised translation by the lattice vector `l`. By
  -- the Heisenberg law `normalizedShift_normalizedShift`, whose cocycle is trivial here, composing
  -- it with the translation by `x.torsionLift t` gives the translation by `x.periodPoint y`.
  set l : V := x.periodPoint y - x.torsionLift t with hl_def
  have hl : l ∈ x.periodLattice := x.sub_mem_periodLattice_iff.mpr (by simp [hy])
  obtain ⟨m, hm⟩ :
      ∃ m : ℤ, x.automorphyForm.riemannForm (x.torsionLift t) (x.intAction D.rescaledBeta l) = m :=
    x.dualLattice_periodLattice.ge (x.torsionLift_mem_latticeOver t) _
      (x.intAction_rescaledBeta_mem_latticeOver bot_le hl)
  have h_cocycle : x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta l) (x.torsionLift t) =
    1 :=
    Circle.coe_eq_one.mpr (fourierChar_eq_one_iff.mpr
      ⟨-m, by rw [riemannForm_swap, hm, Int.cast_neg]⟩)
  calc x.thetaCoord t
      = normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) l (x.thetaCoord t) :=
      ((mem_thetaSpace_iff_normalizedShift.mp (x.thetaCoord_mem_thetaSpace t)).right l hl).symm
    _ = x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta l) (x.torsionLift t) •
          normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (l + x.torsionLift t)
            x.lagrangianTheta :=
      x.isAppellHumbert_periodLattice.normalizedShift_normalizedShift
        x.riemannForm_intAction_rescaledBeta
    _ = normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
      x.lagrangianTheta := by
      rw [h_cocycle, one_smul, hl_def, sub_add_cancel]

/-- If the rational vector `y` represents `s ∈ T`, its image in `V` lies in the lattice over `T`. -/
lemma periodPoint_mem_latticeOver_of_frameTorsionClass_eq (hy : frameTorsionClass g y = s) :
    x.periodPoint y ∈ x.latticeOver D.dualTorsion := by
  simp [hy]

attribute [local semireducible] _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord in
attribute [local semireducible] _root_.GRHReadable.New.ThetaTori.PeriodMap.bicharacter in
/-- The theta law. If the rational vector `y` represents `s ∈ T` and `u` is its image in `V`, the
twisted translation `New.RealComplexForm.thetaShift` by `u` sends `θ_t` to `χ(u) c_u(t) θ_{s+t}`,
where χ is `x.multiplier` and `c_u` is the character `New.ThetaTori.PeriodMap.bicharacter` attached
to `u`: c_u(t) = exp(2πi·e(β₁u, a_t)), with e the Riemann form of B and a_t the chosen lift of t. -/
lemma thetaShift_thetaCoord (hy : frameTorsionClass g y = s) (t : D.dualTorsion) :
    x.automorphyForm.thetaShift (x.periodPoint y) (x.thetaCoord t) =
      (x.multiplier (x.periodPoint y) *
          x.bicharacter (x.periodPoint_mem_latticeOver_of_frameTorsionClass_eq hy) t) •
        x.thetaCoord (s + t) := by
  -- The twisted translation `thetaShift` by `u = x.periodPoint y` is `χ(u)` times the normalised
  -- one. By the Heisenberg law, the normalised translation by `u` of `θ_t` is `c_u(t)` times the
  -- normalised translation of `x.lagrangianTheta` by `u + a_t`, the image of `y + ratLift g t`,
  -- which represents `s + t`.
  have h_shift_eq : x.automorphyForm.thetaShift (x.periodPoint y) (x.thetaCoord t) =
      x.multiplier (x.periodPoint y) •
        normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
          (x.thetaCoord t) := by
    simp [normalizedShift, canonicalMultiplier, smul_smul]
  have h_law :
      normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
        (x.thetaCoord t) =
        x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.periodPoint y))
          (x.torsionLift t) •
          normalizedShift x.automorphyForm (x.intAction D.rescaledBeta)
            (x.periodPoint y + x.torsionLift t)
            x.lagrangianTheta :=
    x.isAppellHumbert_periodLattice.normalizedShift_normalizedShift
      x.riemannForm_intAction_rescaledBeta
  have h_phase : x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.periodPoint y))
    (x.torsionLift t) =
      x.bicharacter (x.periodPoint_mem_latticeOver_of_frameTorsionClass_eq hy) t := rfl
  have h_sum : x.periodPoint y + x.torsionLift t = x.periodPoint (y + ratLift g t) := by
    simp [torsionLift, periodPoint]
  rw [h_shift_eq, h_law, h_phase, h_sum,
    ← x.thetaCoord_eq_normalizedShift (t := s + t) (y + ratLift g t) (by simp [hy]), mul_smul]

/-- Let `v` be a valuation on `ℂ`, let `u` lie in the lattice over `T` and let `t ∈ T`. The product
`χ(u) · c_u(t)` of the multiplier and of the character `x.bicharacter` attached to `u` has
valuation `1`: both factors are roots of unity. -/
lemma valuation_multiplier_mul_bicharacter_eq_one (v : Valuation ℂ NNReal)
    (hu : u ∈ x.latticeOver D.dualTorsion) :
    v (x.multiplier u * x.bicharacter hu t) = 1 := by
  -- Both factors are roots of unity by `exp_riemannForm_pow_eq_one`, as `#T` multiplies the lattice
  -- over `T` into `x.periodLattice`.
  have h_beta_card : Nat.card D.dualTorsion • x.intAction D.rescaledBeta u ∈ x.periodLattice :=
    x.card_nsmul_mem_periodLattice (x.intAction_rescaledBeta_mem_latticeOver le_rfl hu)
  -- `v (exp (π i e(β₁ u, w))) = 1` whenever `#T • w` lies in the period lattice.
  have h_val_exp : ∀ w : V, Nat.card D.dualTorsion • w ∈ x.periodLattice →
      v (cexp (Real.pi * I * x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) w)) = 1 :=
    fun w hw ↦ valuation_eq_one_of_pow_eq_one (by simp [Nat.card_pos.ne'])
      (x.isAppellHumbert_periodLattice.exp_riemannForm_pow_eq_one h_beta_card hw)
  have h_mult : v (x.multiplier u) = 1 := by
    simpa [canonicalMultiplier] using h_val_exp u (x.card_nsmul_mem_periodLattice hu)
  -- The character value is the square of `exp (π i e(β₁ u, a_t))`, `a_t` the lift of `t`.
  have h_char_eq : x.bicharacter hu t =
      cexp (Real.pi * I *
        x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) (x.torsionLift t)) ^ 2 := by
    simp [bicharacter, RealComplexForm.riemannPhase, two_mul, add_mul, exp_add, sq]
  rw [map_mul, h_mult, h_char_eq, map_pow,
    h_val_exp _ (x.card_nsmul_mem_periodLattice (x.torsionLift_mem_latticeOver t)), one_pow,
      mul_one]

/-- At the trivial valuation `1` on ℂ, the form `x.automorphyForm` of the polarised period map `x`
and its multiplier `x.multiplier` satisfy `HasGoodReduction` of level `D.paddedNorm`. This means the
conditions of `IsAmpleType` hold, some natural `N` with `v(N) = 1` maps the dual lattice into the
lattice, the level `D.paddedNorm > 1` has `v(D.paddedNorm) = 1`, and the sup norm is
multiplicative. -/
lemma hasGoodReduction_one :
    HasGoodReduction x.automorphyForm x.multiplier (1 : Valuation ℂ NNReal) D.paddedNorm := by
  -- The multiplier takes the values `±1` on `x.periodLattice`; the exponent is the `2 * n * m` of
  -- `exp_riemannForm_pow_eq_one` with `n = m = 1`.
  have h_sign : ∀ l ∈ x.periodLattice, x.multiplier l ^ (2 * 1 * 1) = 1 := by
    intro l hl
    exact x.isAppellHumbert_periodLattice.exp_riemannForm_pow_eq_one (n := 1) (m := 1)
      (by simp [intAction_mem_periodLattice, hl]) (by simpa using hl)
  have h_dual : ∃ N : ℕ, (1 : Valuation ℂ NNReal) (N : ℂ) = 1 ∧
      ∀ a ∈ x.automorphyForm.dualLattice, N • a ∈ x.periodLattice := by
    simp [x.isAppellHumbert_periodLattice.exists_nsmul_mem_of_mem_dualLattice]
  have h_ample : IsAmpleType x.automorphyForm x.multiplier :=
    { finite_order := ⟨2 * 1 * 1, by simp, h_sign⟩ }
  have h_val_r : (1 : Valuation ℂ NNReal) (D.paddedNorm : ℂ) = 1 := by
    simp [D.three_le_paddedNorm.trans_lt', ne_of_gt]
  have h_one_lt : 1 < D.paddedNorm := by linarith [D.three_le_paddedNorm]
  refine ⟨h_ample, h_dual, h_val_r, h_one_lt, ?_⟩
  -- For the trivial valuation a size takes the values 0 and 1, so the sup norm of a theta function
  -- is 1 unless the function is zero; a product of nonzero entire functions is nonzero.
  -- `@` names the theta functions, which are implicit arguments of `LatticeForm.sizes`.
  rintro B C _ _ @⟨_, f, -, hf, -⟩ @⟨_, f', -, hf', -⟩
  -- A nonzero entire function has theta norm `1`: a norm other than `1` means every size is `0`,
  -- so the function vanishes on the torsion points, hence everywhere.
  have h_norm_one : ∀ (B : LatticeForm x.periodLattice) (f : V → ℂ), Differentiable ℂ f →
      f ≠ 0 → B.thetaNorm 1 f = 1 := by
    intro B f hf hf_ne
    by_contra h_nm
    have h_not_greatest : ¬IsGreatest (range (B.sizeAt 1 f)) 1 := mt IsGreatest.csSup_eq h_nm
    have h_torsion_zero : ∀ y : torsionPoints x.periodLattice, f y = 0 := by
      -- `-map_mul` keeps the valuation of each product in one piece.
      simpa [IsGreatest, LatticeForm.sizeAt, upperBounds, -map_mul,
        Valuation.one_apply_le_one, thetaShift_apply] using h_not_greatest
    exact hf_ne (eq_zero_of_torsionPoints hf h_torsion_zero)
  -- The three sup norms are `0` or `1`.
  rw [← sizeAt_mul]
  show (B + C).thetaNorm 1 (f * f') = B.thetaNorm 1 f * C.thetaNorm 1 f'
  by_cases hf_zero : f = 0
  · simp [hf_zero, thetaNorm_zero]
  by_cases hf'_zero : f' = 0
  · simp [hf'_zero, thetaNorm_zero]
  have h_prod_ne : f * f' ≠ 0 := fun h_prod ↦
    hf'_zero (eq_zero_of_differentiable_of_mul_eq_zero hf hf' h_prod hf_zero)
  rw [h_norm_one (B + C) (f * f') (hf.mul hf') h_prod_ne, h_norm_one B f hf hf_zero,
    h_norm_one C f' hf' hf'_zero, mul_one]

/-- For a valuation `v` on `ℂ`, every theta coordinate `θ_i` has the theta norm of `θ_0`. The theta
norm of f is the supremum, over torsion points a, of the size v(exp(-B(a, a)/2)·f(a)). -/
lemma thetaNorm_thetaCoord (v : Valuation ℂ NNReal) (i : D.dualTorsion) :
    x.automorphyForm.thetaNorm v (x.thetaCoord i) = x.automorphyForm.thetaNorm v
      (x.thetaCoord 0) := by
  -- `x.thetaCoord i` is the translate of `x.thetaCoord 0` by `x.torsionLift i` up to a factor of
  -- valuation `1`.
  calc
    _ = x.automorphyForm.thetaNorm v (x.automorphyForm.thetaShift (x.torsionLift i)
      (x.thetaCoord 0)) := by
      rw [torsionLift, x.thetaShift_thetaCoord (frameTorsionClass_ratLift _) 0,
        thetaNorm_smul, x.valuation_multiplier_mul_bicharacter_eq_one, one_mul, add_zero]
    _ = _ := x.hasGoodReduction_one.thetaNorm_thetaShift
        (x.dualLattice_periodLattice.ge (x.torsionLift_mem_latticeOver i))

/-- Normal generation: let `v` be a valuation of good reduction for `x.automorphyForm`,
`x.multiplier` and the level `r = D.paddedNorm`, and let `θ_t = x.thetaCoord t` be the theta
coordinates. Then, for any `c ∈ T`, the forms of degree `r^j` in the `θ_t` with coefficients in the
valuation ring are exactly the theta functions of type `(r^j B, χ^(r^j))` in the ball of
`θ_c^(r^j)`. This ball consists of those theta functions `f` whose size
`v(exp(-r^j B(a, a) / 2) · f(a))` at every torsion point `a` (a vector of finite order modulo the
period lattice) is at most the supremum of the sizes of `θ_c^(r^j)`. -/
lemma formSpan_eq_normBall (v : Valuation ℂ NNReal)
    (hG : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ) :
    formSpan v.valuationSubring x.thetaCoord (D.paddedNorm ^ j) =
    (hG.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) := by
  -- The span of the `x.thetaCoord t` holds the translates of `x.thetaCoord c` by the dual lattice,
  -- by `thetaShift_thetaCoord`.
  have h_shift :
      ∀ u ∈ x.automorphyForm.dualLattice,
        x.automorphyForm.thetaShift u (x.thetaCoord c) ∈ span v.valuationSubring
          (range x.thetaCoord) := by
    rw [x.dualLattice_periodLattice]
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_classLattice.mp hu
    rw [x.thetaShift_thetaCoord (s := ⟨frameTorsionClass g y, hy⟩) rfl c]
    exact smul_mem _ (⟨_, (x.valuation_multiplier_mul_bicharacter_eq_one v _).le⟩ : v.integer)
      (subset_span ⟨_, rfl⟩)
  -- So it holds the ball of `x.thetaCoord c`; conversely all `x.thetaCoord t` have the same norm.
  have h_range : range x.thetaCoord ⊆ hG.normBall (x.thetaCoord c) := by
    simp [hG.mem_normBall, thetaNorm_thetaCoord, range_subset_iff]
  have h_lattice (u : V) (hu : D.paddedNorm • u ∈ x.periodLattice) :
    u ∈ x.latticeOver D.lagrangian :=
    x.latticeOver_mono D.torsion_mem_lagrangian ((x.nsmul_mem_latticeOver hG.one_lt.ne_bot).mp hu)
  have h_span : span v.valuationSubring (range x.thetaCoord) = hG.normBall (x.thetaCoord c) :=
    span_eq_of_le _ h_range fun f hf ↦
      hG.mem_of_mem_normBall (x.thetaCoord_mem_thetaSpace c) le_rfl hG.isAppellHumbert
        (x.thetaCoord_mem_thetaSpace c) hf.left h_shift hf
  -- Normal generation, since `x.thetaCoord c` is a theta function for
  -- `x.latticeOver D.lagrangian ⊇ r⁻¹ x.periodLattice`.
  rw [formSpan, h_span]
  exact hG.normBall_pow_pow (x.thetaCoord_mem_thetaSpace c)
    (x.isAppellHumbert_latticeOver_lagrangian.mul_riemannPhase _)
      (x.thetaCoord_mem_thetaSpace_lagrangian c)
    h_lattice j

/-- The theta functions θ_t, t in T, have no common zero: for every z in V the vector (θ_t(z))_t
is non-zero. -/
lemma thetaCoord_vector_ne_zero (z : V) : (x.thetaCoord · z) ≠ 0 := by
  -- Some theta function of degree `D.paddedNorm` does not vanish at `z`. By `formSpan_eq_normBall`
  -- for the trivial valuation it is a multiple of a form of degree `D.paddedNorm` in the
  -- `x.thetaCoord t`, so these cannot all vanish at `z`.
  intro h_zero
  obtain ⟨f, hf, hfz⟩ : ∃ f ∈ thetaSpace (x.multiplier ^ D.paddedNorm)
    (D.paddedNorm • x.automorphyForm), f z ≠ 0 :=
    x.isAppellHumbert_periodLattice.exists_mem_thetaSpace_nsmul_apply_ne_zero z D.paddedNorm
      x.hasGoodReduction_one.one_lt
  -- This is the case `j = 1` of `formSpan_eq_normBall`, whose powers are `D.paddedNorm ^ j`; so
  -- `hf` is restated with the exponent `D.paddedNorm ^ 1`.
  have h_pow_mem :
      x.thetaCoord 0 ^ D.paddedNorm ^ 1 ∈ thetaSpace (x.multiplier ^ D.paddedNorm ^ 1)
        (D.paddedNorm ^ 1 • x.automorphyForm) :=
    pow (x.thetaCoord_mem_thetaSpace 0) (D.paddedNorm ^ 1)
  have h_pow_ne : x.thetaCoord 0 ^ D.paddedNorm ^ 1 ≠ 0 := by simp [thetaCoord_ne_zero]
  obtain ⟨c, f₀, h_ball, rfl, -⟩ := (x.hasGoodReduction_one.pow 1).exists_eq_smul_normBall
    h_pow_mem h_pow_ne (g := f) (by simpa using hf)
  rw [← x.formSpan_eq_normBall 1 x.hasGoodReduction_one] at h_ball
  -- Evaluation at `z` sends `f₀` into a positive power of the zero module.
  set ev := mapHom (Pi.evalAlgHom (1 : Valuation ℂ NNReal).valuationSubring (fun _ : V ↦ ℂ) z)
  set M := span (1 : Valuation ℂ NNReal).valuationSubring (range x.thetaCoord)
  have h_eval : f₀ z ∈ ev M ^ D.paddedNorm ^ 1 := by
    rw [← map_pow]
    exact ⟨f₀, h_ball, rfl⟩
  have h_eval_zero : ev M = ⊥ := by simp [ev, M, map_span, ← range_comp', h_zero]
  rw [h_eval_zero, pow_one, bot_pow x.hasGoodReduction_one.one_lt.ne_bot, Submodule.mem_bot]
    at h_eval
  have h_smul_zero : (c • f₀) z = 0 := by simp [h_eval]
  exact hfz h_smul_zero

end PeriodMap

end ThetaTori

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.MultiplicativeNorm
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Good reduction of theta tori from shift bounds on kernels of multiplications

The file gives a criterion for the main condition of good reduction of a torus `V / L` with
multiplications `New.ThetaTori.IsHermitianAction`. The condition
(`New.ThetaTori.HasMultiplicativeNorm`) is that the sup norm of sizes of theta functions is
multiplicative at the valuation `v`. The tool is a shift bound: `A.HasShiftBound v w C` (`w` has
the constant `C` in degree `A`) says `φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for all sizes `φ` of theta
functions of degree `A` and all torsion points `y`. Constants are obtained on the kernels of
multiplications `c` and descend along `c`, which gives multiplicativity.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction.hasShiftBound_one_of_ker`: under arithmetic conditions on `c`,
  its kernel has the constant `1`.
* `New.ThetaTori.IsHermitianAction.hasShiftBound_of_torsionAction`,
  `New.ThetaTori.IsHermitianAction.eventually_hasShiftBound`: a constant descends along `c`; some
  constant exists.
* `New.ThetaTori.IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound`: if such `c`
  have arbitrarily small inverses, `New.ThetaTori.HasMultiplicativeNorm` holds.
* `New.ThetaTori.hasMultiplicativeNorm_of_expanding`: the multiplicative norm from arithmetic
  conditions on `R`, `B` and `p`.
* `New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one`: let `v` be a valuation on `ℂ`
  whose valuation ring receives `𝓞 E` compatibly with `Φ v₀`, over a prime that is good for `D`.
  Then a theta torus has good reduction for `v`, and the order of `D.dualTorsion` is a unit.

Notions from other files:
* `New.ThetaTori.IsHermitianAction.multiplier`: The canonical multiplier x ↦ exp(πi E(βx, x)) of the
  hermitian data, where E is the Riemann form of B.
* `New.ThetaTori.HasGoodReduction`: a polarisation whose dual lattice is mapped into the lattice by
  a `v`-unit, a level `r > 1` that is a `v`-unit, and a multiplicative sup norm of theta functions
  on the torsion points.

## Relation to the literature

Known result: Good reduction of unitary PEL abelian varieties, in analytic form without toric
degeneration. Suppose a torus with polarisation prime to p has non-unit multipliers that expand
arbitrarily, divide a power of p and are prime to their conjugates, and whose conjugates have unit
determinant on the Lie algebra. Then the supremum of a valuation of theta values at torsion points
is multiplicative. Source: K.-W. Lan, Elevators for degenerations of PEL structures, Math. Res.
Lett. 18 (2011); R. Kottwitz, Points on some Shimura varieties over finite fields, J. Amer. Math.
Soc. 5 (1992), §5 (division algebra case); for the CM case B. Conrad, Semistable reduction for
abelian varieties (notes), Prop. 6.3, after Serre and Tate, Ann. of Math. 88 (1968).
-/

/-!
## Shift bounds on kernels of multiplications and the multiplicative norm

Conventions: `h.normShift x` is translation of functions by `x` with the factor of automorphy of
`B`, divided by the multiplier `h.multiplier x`; `h.MulKernel c` is `c⁻¹ L / L`. The size
`New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is `v (exp (-B x x / 2) * f x)`.
`New.ThetaTori.LatticeForm.sizes` is the set of sizes of theta functions of a given degree `B`, for
every multiplier `χ` such that `(B, χ)` is of ample type (`New.ThetaTori.IsAmpleType`:
Appell–Humbert data with positive Riemann form, `χ` of finite order on `L`).
-/

namespace New.ThetaTori.IsHermitianAction

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.NNReal _root_.NNReal _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.GRHReadable.Ideal _root_.Ideal _root_.Filter _root_.FiniteDimensional

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {f : V → ℂ}
  {β c d : R} [IsFullRankLattice L]
  (h : IsHermitianAction L B F β) {v : Valuation ℂ ℝ≥0} [NeZero c] [NeZero d] {A : LatticeForm L}

/-- The action of `a` on the points of `V` of finite order modulo `L`: `x ↦ F a x`, again of finite
order because `F a` preserves `L`. -/
abbrev torsionAction (a : R) (x : torsionPoints L) : torsionPoints L :=
  ⟨F a x, x.2.imp (by grind [IsHermitianAction])⟩

include h

/-! ### Normalised translations, sizes and torsion points -/

section

omit [IsDomain R] [IsFullRankLattice L]

lemma multiplier_sq (l : V) (hl : l ∈ L) : h.multiplier l ^ 2 = 1 :=
  h.isAppellHumbert.exp_riemannForm_pow_eq_one (nsmul_mem (h.map_mem β l hl) 1) (nsmul_mem hl 1)

lemma isAmpleType : IsAmpleType B h.multiplier where
  isAppellHumbert := h.isAppellHumbert
  isPosRiemann := isPosRiemann_of_re_pos h.pos
  finite_order := ⟨2, two_ne_zero, h.multiplier_sq⟩

end

variable [Module.Finite ℤ R]

/-- A point `a` of `c⁻¹ L` (the vectors that `F c` maps into `L`) has finite order modulo `L`. -/
lemma mem_torsionPoints (a : h.divLattice c) : (a : V) ∈ torsionPoints L := by
  -- the index of `L` in `c⁻¹ L` is the order of the finite group `c⁻¹ L / L`
  exact ⟨L.toAddSubgroup.relIndex (h.divLattice c), (Nat.card_pos (α := h.MulKernel c)).ne',
    L.toAddSubgroup.nsmul_relIndex_mem a.prop⟩

/-! ### The theta identity and the kernel of a multiplication -/

/-! ### The contraction argument -/

end New.ThetaTori.IsHermitianAction

/-! ## Good reduction of a theta torus over a good prime -/
end GRHReadable
end


