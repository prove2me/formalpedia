-- Prove2me | Definitions.hex_a0.hex_10.Def_GRHReadableT039
-- name    : GRHReadableT039
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:16:51.318614+00:00
-- url     : https://prove2.me/theorems/a01007a4-80c3-59dd-b396-ba86961d3edb
-- title:
--   Definitions bundle GRHReadableT039 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 57 declarations of that development: 14 definitions, 1 inductive type or structure and 42 theorems. The definitions and types are `GRHReadable.New.Variety.IdealFamily.atSection`, `GRHReadable.New.Variety.IdealFamily.atSectionMod`, `GRHReadable.New.Variety.IdealFamily.topPoints`, `GRHReadable.New.Variety.LineStage.consTautologicalPoint`, `GRHReadable.New.Variety.MaxIdealFlat`, `GRHReadable.New.Variety.NaturalOp`, `GRHReadable.New.Variety.NaturalOp.integrate`, `GRHReadable.New.Variety.Theory.onElements`, `GRHReadable.New.Variety.TorsionCoeff.HasLineFormula.integrate`, `GRHReadable.New.Variety.TorsionCoeff.mulClass`, `GRHReadable.New.Variety.ellAdicCohom.galoisAction`, `GRHReadable.New.Variety.freeAbSectionMap`, `GRHReadable.New.Variety.projLine.affineChart`, `GRHReadable.New.Variety.projLinePow.component`, `GRHReadable.New.Variety.sliceEquiv`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Etale.EllAdicCohomology`, `Lib.Cohomology.Etale.RelativeChains`, `Lib.Cohomology.LerayHirsch`, `Lib.Cohomology.ProjectiveLine.ChernClass`, `Lib.Cohomology.ProperBaseChange.SubringSplitting`, `Lib.Cohomology.ProperBaseChange.Theorem`, `Lib.Cohomology.TorsionTheories`, `Lib.General.Algebra.PerfectAlgebras`, `Lib.General.Geometry.PointsOfProperSchemes`, `Lib.PadicComparison.Duality.LineIntegration`.
--
--   **Imports.** It imports the bundles `GRHReadableT023`, `GRHReadableT026`, `GRHReadableT028` and `GRHReadableT029` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT053`, `GRHReadableT054`, `GRHReadableT055`, `GRHReadableT057` and `GRHReadableT058`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_64.hex_0e.Def_GRHReadableT026
import Definitions.hex_fb.hex_02.Def_GRHReadableT028
import Definitions.hex_a1.hex_58.Def_GRHReadableT029

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.EllAdicCohomology
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.map_map_structureMap _root_.GRHReadable.New.Variety.structureMap _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.LocallyConstant _root_.WittVector _root_.Function _root_.AddCommGrpCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Pi _root_.CategoryTheory.Pi

variable {ℓ : ℕ} [ThePrime ℓ] {n : ℕ} (R : CommRingCat)
  (Ω : Type) [CommRing Ω] [Algebra R Ω]
  (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

/-! ### Definitions -/

/-- The action on `H^n(X ×_R Ω)` of a group `Γ` acting on `Ω` by `R`-algebra automorphisms. -/
def ellAdicCohom.galoisAction (X : Over (Spec R)) (n : ℕ) :
    Representation ℚ_[ℓ] Γ (ellAdicCohom R Ω n ⟨X⟩) :=
  -- an `R`-automorphism `g` of `Ω` acts on the points over `Ω`, hence on their cohomology
  MonoidHom.comp
    { toFun (g : Ω ≃ₐ[R] Ω) :=
        ellAdicPull n
          (freeAb.map (mapOnTests (baseChangeTransition _ (CommRingCat.ofHom g) (by aesop))))
      map_one' := congr($((ellAdicCohom R Ω n).map_id (Opposite.op X)).hom)
      map_mul' g g' := by
        ext
        erw [ellAdicPull.comp, ← freeAb.map_comp]
        rfl }
    (MulSemiringAction.toAlgAut Γ R Ω)

/-! ### Comparison with finite coefficients -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.RelativeChains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relative chains ℤ[V]/ℤ[U]: local isomorphisms, transfer, excision and gluing

This file provides tools for computing the groups Ext^n(N, F) (`New.Variety.H`) of functors from a
category C to abelian groups. For a subfunctor U of a set-valued functor V,
`New.Variety.relFreeAb U` is the quotient ℤ[V]/ℤ[U] of free abelian groups (`New.Variety.freeAb`).
Its Ext^n into F is the relative cohomology H^n(V, U). A map is an equivalence for F
(`New.Variety.IsCohomEquiv`) if it is bijective on all Ext^n(·, F). A subfunctor U of Y is dense
(`New.Variety.IsCohomDense`) if over every point h_A → Y its preimage gives an equivalence; with
these notions the file proves vanishing for locally zero functors, transfer, excision and gluing of
relative classes over finite covers.

## Main definitions and results

* `New.Variety.cohomology_eq_zero_of_locallyZero`, `New.Variety.isCohomEquiv_of_locallyZero`: a
  functor whose sections all die on dense sieves has no cohomology, so a map with such a kernel and
  cokernel is an equivalence.
* `New.Variety.exists_transfer_map`: the transfer attached to finitely many locally permuted maps
  (`New.Variety.permutedPairs`: the pairs on which they are permuted).
* `New.Variety.relFreeAb.shortExact_triple`, `New.Variety.relFreeAb.isCohomEquiv_of_le`,
  `New.Variety.relFreeAb.excision`: the exact sequence of a monomorphism, invariance under enlarging
  U′ to U when U′ is dense in U, and excision.
* `New.Variety.relFreeAb.exists_glued_class`: in the lowest degree where it may be nonzero, relative
  cohomology glues over a finite cover (a Mayer–Vietoris induction).
* `New.Variety.relFreeAb.prod`: the map of pairs that gives exterior products of relative classes.

Notions from other files:
* `New.Variety.isCohomEquiv_iff_subsingleton`, `New.Variety.isCohomEquiv_quotient_of_acyclic`: for
  0 → X₁ → X₂ → X₃ → 0 short exact, X₁ → X₂ is an equivalence for F exactly when all Ext^n(X₃, F)
  vanish, and X₂ → X₃ is one when all Ext^n(X₁, F) vanish.
* `New.Variety.pointMap`: The map h_A → Y from h_A = Hom(A,−) corresponding to a point y of Y(A) by
  the Yoneda lemma.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` for sources.
-/

section RelativeChains

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ShortComplex _root_.Function _root_.CategoryTheory.MonoidalCategory _root_.AddCommGrpCat _root_.QuotientAddGroup _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.FreeAbelianGroup _root_.Fintype

namespace New.Variety

variable {C : Type 1} [Category C]
  {V V' V'' : C ⥤ Type 1} {F M N : AbFunctor C} {U : Subfunctor V} {U' : Subfunctor V'}
  {U'' : Subfunctor V''} {α : M ⟶ N}

variable (v : V'' ⟶ V') (u : V' ⟶ V) (h : U'' ≤ U'.preimage v) (h' : U' ≤ U.preimage u)

/-! ### Locally zero functors, locally bijective maps and the transfer -/

namespace relFreeAb

/-- If U′ ≤ U are subfunctors of V and U′ is dense in U for F, then ℤ[V]/ℤ[U′] → ℤ[V]/ℤ[U] induces
bijections on Ext^n(·, F) for all n. -/
lemma isCohomEquiv_of_le {U' U : Subfunctor V} (h_le : U' ≤ U)
    (h_dense : IsCohomDense F (U'.preimage U.ι)) :
    IsCohomEquiv F (map (𝟙 V) h_le) := by
  -- By `shortExact_triple` for the inclusion of `U`, the kernel of the map is `ℤ[U] / ℤ[U']`, which
  -- is acyclic because `U'` is dense in `U`.
  have h_acyclic : ∀ n, Subsingleton (H (relFreeAb (U'.preimage U.ι)) F n) :=
    (isCohomEquiv_iff_subsingleton_rel _).1 h_dense.isCohomEquiv
  -- The third term of that sequence is `relFreeAb U`, since `U = range U.ι ⊔ U'` as `U' ≤ U`; every
  -- goal that `convert` and `congr` leave comes down to this identity and is closed by `simp_all`.
  convert isCohomEquiv_quotient_of_acyclic (shortExact_triple U.ι U').2
      fun n x ↦ (h_acyclic n).1 x 0 <;> congr <;> simp_all

end relFreeAb

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.LerayHirsch
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Leray–Hirsch map as a map of δ-functors, and dévissage from representable functors

A family θ of classes θ_i in Ext^{d_i}(Φ G, F), for an exact functor Φ, defines the Leray–Hirsch map
w ↦ Σ Φ(w_i) · θ_i. The file shows that its bijectivity at S can be proved by dévissage in S.

* `New.Variety.lerayHirsch`, `New.Variety.IsLerayHirschBasis`: the map, from finitely supported
  families in Ext(S, G) to Ext(Φ S, F), and its bijectivity.
* `New.Variety.isLerayHirschBasis_iff_allBijective_truncMap`: it is bijective iff its truncations to
  total degree below n all are.
* `New.Variety.Devissage.allBijective_of_allBijective_sigma_reprBy`: from disjoint unions of
  representable functors to all functors.
* `New.Variety.isLerayHirschBasis_of_reprBy`: from representable functors to all functors, for
  finitely many classes and Φ the restriction along a functor.

Notions from other files:
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups;
  `TotalH N F` is their direct sum over n, `x.toTotalH` is x placed in its degree, and
  `mapThenComp Φ t x` is the Yoneda product t ∘ Φ(x).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.Devissage`: The five and four lemmas for a family of maps f_{N,n} : A N n → B N n,
  indexed by functors N : D → Ab and degrees n, as for a map of contravariant δ-functors.

## Relation to the literature

Known result: Leray–Hirsch theorem that a local basis of cohomology classes is a global basis. The
theorem is stated abstractly for Ext groups of functors and finitely many classes. It says that if
the Leray–Hirsch map is bijective on ℤ[h_c] for every representable functor h_c, then it is
bijective on every functor. Source: Leray, Hirsch; Hatcher, Algebraic Topology, Thm 4D.1; SGA 5 VII
(projective bundle formula).
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.DirectSum _root_.GRHReadable.New.Variety.TotalH _root_.Finsupp _root_.GRHReadable.New.Variety.H

variable {A C : Type 1} [Category A] [Category C]
  {Φ : (A ⥤ Ab) ⥤ AbFunctor C} [@IsExactFunctor A C _ _ Φ] {G : A ⥤ Ab} {S S' : AbFunctor A}
  {n e : ℕ} {F N M : AbFunctor C} {I : Type _} [DecidableEq I] {d : I → ℕ}
  (θ : ∀ i : I, H (Φ G) F (d i)) {X : ShortComplex (AbFunctor A)} (h : X.ShortExact)

/-! ### The map and its naturality -/

/-! ### Truncation by total degree -/

variable {θ}

/-! ### Long exact sequences of truncated families -/

/-! ### Dévissage from representable functors -/

/-- Dévissage. Let f(S, n) be maps with the five- and four-lemma properties `New.Variety.Devissage`.
If f(S, n) is bijective for all n whenever S = ℤ[Y] with Y a disjoint union of representable
functors, then f(S, n) is bijective for every S and n. -/
lemma Devissage.allBijective_of_allBijective_sigma_reprBy {A B : C ⥤ Ab → ℕ → Type _}
    {f : (N : C ⥤ Ab) → (n : ℕ) → A N n → B N n} (hf : Devissage (D := C) (A := A) (B := B) f)
    (h_sum : ∀ (ι : Type 1) (c : ι → C),
      AllBijective (f (freeAb.obj (sigma fun i : ι ↦ reprBy (c i))))) (S : C ⥤ Ab) :
    AllBijective (f S) := by
  -- Induction on the number `r` of conditions in `BijectiveUpTo`, for all functors at once.
  refine allBijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_
  induction r generalizing S with
  | zero => tauto
  | succ r ih =>
    -- cover `S` by a sum of representables: the cover satisfies every condition, the kernel
    -- the first `r`, so `S` satisfies the first `r + 1`
    obtain ⟨ι, c, g, h_exact, -⟩ := exists_acyclic_cover S
    exact hf.bijectiveUpTo_quotient h_exact
      (allBijective_iff_forall_bijectiveUpTo.mp (h_sum ι c) (r + 1)) (ih _)

/-- Let θ be a finite family of classes in Ext(G∘φ, F), for a functor φ. If the Leray–Hirsch map
`New.Variety.lerayHirsch` is bijective at ℤ[h_c], the free abelian functor on h_c = Hom(c, −), for
every object c of the target of φ, it is bijective at every S. Here `S`, `G` are functors `A ⥤ Ab`,
`F` is a functor `C ⥤ Ab`, and `I` is the finite index type of the classes. -/
lemma isLerayHirschBasis_of_reprBy [Finite I] {φ : C ⥤ A}
    {θ : ∀ i : I, H (restrictAlong φ G) F (d i)}
    (h_repr : ∀ c : A, IsLerayHirschBasis θ (freeAb (reprBy c))) (S : AbFunctor A) :
    IsLerayHirschBasis θ S := by
  -- By dévissage it suffices to treat a disjoint union of representable functors `reprBy (X c)`.
  -- Restriction to the summands turns both sides into products, where `h_repr` applies factorwise.
  refine isLerayHirschBasis_iff_allBijective_truncMap.mpr
    (lerayHirsch.devissage.allBijective_of_allBijective_sigma_reprBy
      (fun ι X ↦ isLerayHirschBasis_iff_allBijective_truncMap.mp ?_) S)
  -- by `H.sigma_bijective` (cohomology turns disjoint unions into products), a total class on a
  -- disjoint union is determined by its restrictions to the summands
  have h_inj {D : Type 1} [Category D] (Y : ι → D ⥤ Type 1) (K : AbFunctor D) :
      Injective fun (x : TotalH (freeAb (sigma Y)) K) c ↦
        pullbackAlong (freeAb.map (sigma.ι Y c)) x := by
    intro x x' h_eq
    ext m
    refine (sigma_bijective Y K m).injective (funext fun c ↦ ?_)
    -- in degree `m`, the restrictions of `x` and `x'` to the summand `c` agree
    have h_eq_m : pullbackAlong (freeAb.map (sigma.ι Y c)) x m =
        pullbackAlong (freeAb.map (sigma.ι Y c)) x' m := DFunLike.congr_fun (congrFun h_eq c) m
    simpa [pullbackAlong_eq_map] using h_eq_m
  -- restriction of families of classes to the summands
  let Y (c : ι) : A ⥤ Type 1 := reprBy (X c)
  let restr (x : I →₀ TotalH (freeAb (sigma Y)) G) (c : ι) : I →₀ TotalH (freeAb (Y c)) G :=
    x.mapRange _ (pullbackAlong (freeAb.map (sigma.ι Y c))).map_zero
  have h_restr : Bijective restr := by
    refine ⟨fun x x' h_eq ↦ Finsupp.ext fun i ↦ ?_, fun w ↦ ?_⟩
    · exact h_inj _ _ (funext fun c ↦ DFunLike.congr_fun (congrFun h_eq c) i)
    -- representable functors have cohomology in degree 0 only, so glue the degree 0 parts;
    -- `I` is finite, so the glued family has finite support
    have h_glue (i : I) : ∃ y : H (freeAb (sigma Y)) G 0,
        (fun c ↦ H.map G (freeAb.map (sigma.ι Y c)) 0 y) = fun c ↦ w c i 0 :=
      (sigma_bijective Y G 0).surjective fun c ↦ w c i 0
    choose y hy using h_glue
    refine ⟨equivFunOnFinite.symm fun i ↦ of _ 0 (y i), ?_⟩
    ext c i (_ | m)
    · simpa [restr, pullbackAlong_eq_map] using congrFun (hy i) c
    · subsingleton
  -- `lerayHirsch θ` commutes with restriction
  have h_comm (x : I →₀ TotalH (freeAb (sigma Y)) G) (c : ι) : lerayHirsch θ _ (restr x c) =
      pullbackAlong (freeAb.map (sigma.ι (fun c ↦ φ ⋙ Y c) c)) (lerayHirsch θ _ x) :=
    lerayHirsch_mapRange_comp θ map_homClass x
  have h_prod : Bijective fun x c ↦ lerayHirsch θ _ (restr x c) :=
    (Bijective.piMap fun c ↦ h_repr (X c)).comp h_restr
  -- so `lerayHirsch θ` followed by the injective restriction map is bijective, hence so is
  -- `lerayHirsch θ`
  refine .of_comp_left ?_ (h_inj (fun c ↦ φ ⋙ Y c) F)
  rwa [funext₂ h_comm] at h_prod

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.QuotientAddGroup _root_.AddCommGrpCat _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.CategoryOfElements _root_.GRHReadable.Ideal _root_.Ideal _root_.CommAlgCat _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.Subtype

export CartesianMonoidalCategory (toUnit)

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type 1} [Category C] [Category C']
  {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1} (φ : C' ⥤ C) {F' N' : AbFunctor C'}
  {c : Comparison F F'}

/-! ### A sieve cut out by a map to an acyclic object -/

/-! ### Slices: the category of elements of a set-valued functor -/

/-- The relative cohomology of a pair `U ⊆ X` is computed on the category of elements of `X`, as
that of the point relative to the preimage of `U`: restricting to the elements of `X` and pulling
back along the tautological section (`New.Variety.tautologicalSection`) gives bijections
`Ext^n (ℤ[X]/ℤ[U], G) → Ext^n (ℤ[pt]/ℤ[U'], G')` for all `n`, where `U'` is the preimage of `U`
and `G'` is `G` restricted to the elements of `X`. -/
lemma isBijective_relFreeAb_tautologicalSection (U : Subfunctor X) :
    IsBijective (Comparison.restrict (elementsProj X) G) (N := relFreeAb U)
      (relFreeAb.map (U := U.whisker (Comparison.restrict (elementsProj X) G).functor)
        tautologicalSection
        le_rfl) := by
  -- the tautological section maps the sequence `ℤ[U'] → ℤ[pt] → ℤ[pt]/ℤ[U']` of the preimage
  -- `U'` of `U` to the restriction of `ℤ[U] → ℤ[X] → ℤ[X]/ℤ[U]`. Five lemma for the long exact
  -- sequences: the comparison is bijective on `U` and on `X` (`hasUniversalPoints_elements`), hence
  -- on the quotient.
  let c₀ := Comparison.restrict (elementsProj X) G
  exact ((pull_hom_contravariant (relFreeAb.shortExact U).2 (relFreeAb.shortExact _).2 c₀
        { τ₁ := freeAbMap ((U.whisker c₀.functor).fromPreimage tautologicalSection)
          τ₂ := freeAbMap tautologicalSection
          τ₃ := relFreeAb.map (U := U.whisker c₀.functor) tautologicalSection le_rfl
          comm₁₂ := freeAb.hom_ext
          comm₂₃ := rfl }).five_lemma
      (hasUniversalPoints_elements.isBijective_subfunctor U)).mp
        hasUniversalPoints_elements.isBijective

/-! ### Total cohomology over a slice -/

/-- The additive isomorphism from total Ext(N ⊗ ℤ[X], F) to total Ext between the pull-backs of N
and F to the category of elements of X: restrict there, then precompose with
n ↦ n ⊗ [tautological point]. -/
def sliceEquiv :
    TotalH (abTensor N (freeAb X)) F ≃+ TotalH (elementsProj X ⋙ N) (elementsProj X ⋙ F) :=
  -- restrict to the points of `X`, then pull back along
  -- `tensorPoint (freeAbMap tautologicalSection)`, the map `n ↦ n ⊗ [tautological point]`
  AddEquiv.ofBijective ((TotalH.comp _).comp (TotalH.map (restrictAlong (elementsProj X)))) <| by
    -- by dévissage it suffices to treat `N = ℤ[Y]`, `Y` a sum of representable functors
    -- `h_bij`: the comparison is bijective in every degree at `N`
    have h_bij :=
      (devissage (.restrict _ F) (abTensor.flip (freeAb X))
          ((restrictAlong _).whiskerLeft
            (tensorPoint (freeAbMap
              tautologicalSection)))).allBijective_of_allBijective_sigma_reprBy (fun ι c ↦ ?_) N
    · -- bijective in each degree, so bijective on total cohomology
      -- (`using!`: after `simp` the two sides differ only by unfolding `elementsProj`)
      simpa [mapThenComp] using! IsBijective.bijective_totalH h_bij
    · -- the case `N = ℤ[Y]`: `ℤ[Y] ⊗ ℤ[X] = ℤ[Y × X]`, and over the points of `X` the functor `Y`
      -- is the pull-back of the tautological point along the projection `Y × X → X`
      refine (IsCohomEquiv.of_isIso (freeAb.prod (sigma fun i ↦ reprBy (c i)) X)).bij.trans
        (hasUniversalPoints_elements.isBijective_of_isPullback
          (v := lift (𝟙 (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)))
            (toUnit (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)) ≫ tautologicalSection))
          (toUnit (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)))
          (snd (sigma fun i ↦ reprBy (c i)) X) ?_)
        (freeAb.hom_ext fun _ _ ↦ rfl)
      refine isPullback_iff.mpr ⟨fun B z ↦ rfl, fun B w x h_snd ↦ ?_⟩
      -- the unique point over `x` is its first coordinate
      refine ⟨x.fst, ⟨rfl, Prod.ext rfl h_snd.symm⟩, ?_⟩
      rintro z' ⟨_, h_lift⟩
      exact congrArg Prod.fst h_lift

/-! ### Tests over a ring, coefficients, families of ideals, theories -/

variable {A : Type} [CommRing A] {ℓ : ℕ} [InvertsPrime A ℓ] (g : C ⥤ TestOver A)
  (ι : C ⥤ CommRingCat.{0})

variable {g : C ⥤ TestOver A} {ι : C ⥤ CommRingCat.{0}} (I : IdealFamily ι)

/-! ### The theory of locally constant functions -/

variable (Θ : Theory g) (I : IdealFamily (ringOf g)) (M : TorsionCoeff g)

/-- The restriction of a theory Θ on C to the category of elements of a set-valued functor X on
C, along the projection to C. -/
def Theory.onElements : Theory (elementsProj X ⋙ g) :=
  ⟨TorsionCoeff.onElements Θ.toTorsionCoeff,
    fun a I n ↦
      (((hasUniversalPoints_reprBy_elements a).isBijective_subfunctor
          (killingMaps (ringOf g) I) n).2.comp
        (Θ.restrict_surjective ((Variety.elementsProj X).obj a) I n)).forall.mpr
          (⟨Equiv.ofBijective _ ((hasUniversalPoints_reprBy_elements a).isBijective n) ·,
            map_pull_eq_pull_map (by exact freeAb.hom_ext fun _ _ ↦ rfl) ..⟩),
    fun a I x h m hm hI ↦ by
      obtain ⟨b, hb, h_dies⟩ := Θ.dies_near _ I x
        (fun d f ↦ h (X.elementsMk d (X.map f a.2)) ⟨f, rfl⟩) m hm hI
      exact ⟨b, hb, fun d f ↦ h_dies d.1 f.1⟩⟩

end Theories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ChernClass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tate module, Kummer sequence and the first Chern class of O(1) on the projective line

Let `g` be a functor from `C` to tests over a ring `A`, and let `ℓ` be a prime. The Tate module `𝕋`
of `G_m` along `g` sits in the Kummer sequence. When `A` is local and absolutely integrally closed
and `ℓ` is invertible in `A`, a section `ε` of `𝕋` makes `𝕋` act on every coefficient `M`
(`New.Variety.TorsionCoeff`: killed by `ℓ`, with Zariski descent). On the projective line `ℙ¹`, the
cocycle of `O(1)` and the Kummer class give the first Chern class `η ∈ H²(ℙ¹, 𝕋)`, and the
projective line formula `H(ℙ¹ × S) = H(S) ⊕ η H(S)` is stated as a property of a coefficient.

## Main definitions and results

* `New.Variety.shortExact_kummerSeq`: the Kummer sequence 0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0 is exact.
* `New.Variety.tateGen`, `New.Variety.isCohomEquiv_tensorPoint_tateGen`: a section ε of 𝕋 such that
  S → S ⊗ 𝕋, x ↦ x ⊗ ε, is bijective on Ext(−, F) for S killed by ℓ and F with Zariski descent. Here
  A is local and absolutely integrally closed, and the prime ℓ is invertible in A
  (`New.Variety.InvertsPrime`).
* `New.Variety.TorsionCoeff.tateAction`: the class in Ext⁰(M ⊗ 𝕋, M) inverse to x ↦ x ⊗ ε; it
  commutes with all classes between coefficients (`New.Variety.TorsionCoeff.tateAction_comm`).
* `New.Variety.TorsionCoeff.mulClass`: the product y · ξ of a class y in M with a class ξ in 𝕋,
  natural in M.
* `New.Variety.etaClass`: the class `η ∈ H²(ℙ¹, 𝕋)`, the cocycle class times the Kummer class.
* `New.Variety.TorsionCoeff.etaAt`, `New.Variety.TorsionCoeff.HasLineFormula`: product with `η`;
  `H(ℙ¹ × S) = H(S) ⊕ η H(S)`.

Notions from other files:
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups.
* `New.Variety.Cocycle`: A 1-cocycle from F to G: homomorphisms D(f): F(c) → G(d) for f: c → d with
  D(gf) = G(g)D(f) + D(g)F(f). It defines an extension of F by G.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and
`Lib.PadicComparison.Duality.GoodPairs` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Kummer sequence, Tate module and its action on torsion coefficients

`New.Variety.TotalH N F` is total Ext(N, F), `New.Variety.TotalH.comp` the Yoneda product in diagram
order, and `New.Variety.abTensor` the pointwise tensor product over ℤ.
-/

section TateAction

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.Polynomial _root_.Module _root_.GRHReadable.New.Variety.TotalH _root_.Function _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.NeZero _root_.AddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} [u : InvertsPrime A ℓ] {S S' P F : AbFunctor C}

/-! ### The action on coefficients and the product with a class -/

variable (M K : TorsionCoeff g) (φ : C' ⥤ C) (M' : TorsionCoeff (φ ⋙ g))
  (T : TotalH (φ ⋙ K.functor) M'.functor)

/-- The class `New.Variety.TorsionCoeff.tateAction` of M pulls back along x ↦ x ⊗ ε to the identity
class of M (ε = `New.Variety.tateGen`). -/
lemma TorsionCoeff.pullbackAlong_tensorPoint_tateAction :
    pullbackAlong (tensorPoint (tateGen g) M.functor) M.tateAction.toTotalH = homClass
      (𝟙 M.functor) := by
  -- `M.tateAction` is defined as a preimage of the identity class under this pull-back
  rw [pullbackAlong_of, show H.map M.functor (tensorPoint (tateGen g) M.functor) 0 M.tateAction =
    Abelian.Ext.mk₀ (𝟙 M.functor) from
      surjInv_eq (isCohomEquiv_tensorPoint_tateGen M.prime_smul_eq_zero M.zariski_descent 0).2 _]
  rfl

/-- The generator ε acts as the identity: for a class y in total Ext(S, M), the Yoneda composite of
x ↦ x ⊗ ε, y ⊗ 𝕋 and `New.Variety.TorsionCoeff.tateAction` of M is y (𝕋 the Tate module,
ε = `New.Variety.tateGen`). -/
lemma TorsionCoeff.pullbackAlong_tensorPoint_comp_tateAction (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint (tateGen g) S)
      (TotalH.comp (TotalH.map (abTensor.flip.obj (tateModule g)) y)
        M.tateAction.toTotalH) = y := by
  -- By naturality x ↦ x ⊗ ε moves past `y`; and `M.tateAction` pulls back along this map to the
  -- identity class.
  calc _ = TotalH.comp (TotalH.map (𝟭 (AbFunctor C)) y)
          (pullbackAlong (tensorPoint (tateGen g) M.functor) M.tateAction.toTotalH) :=
        TotalH.comp_assoc_of_sq (y.naturality (tensorPoint (tateGen g))).symm _
    _ = TotalH.comp y (homClass (𝟙 M.functor)) := by
        rw [M.pullbackAlong_tensorPoint_tateAction, TotalH.map_id]
        rfl
    _ = y := TotalH.comp_id

/-- For coefficients K along g and M' along g∘φ, every class T in total Ext(K∘φ, M') commutes
with the actions μ = `New.Variety.TorsionCoeff.tateAction` of the Tate module 𝕋: in diagram
order, μ_K restricted along φ and then T equals T ⊗ 𝕋 and then μ_{M'}. -/
lemma TorsionCoeff.tateAction_comm :
    mapThenComp (restrictAlong φ) T K.tateAction.toTotalH =
      TotalH.comp (TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) T)
        M'.tateAction.toTotalH := by
  -- Pull-back along x ↦ x ⊗ ε is injective on classes with values in `M'.functor`, and it sends
  -- both sides to `T`, because ε acts as the identity on both coefficients.
  apply (isCohomEquiv_tensorPoint_tateGen (S := φ ⋙ K.functor)
    (fun (c : C') ↦ K.prime_smul_eq_zero (φ.obj c))
    M'.zariski_descent).bijective_pullbackAlong.injective
  rw [M'.pullbackAlong_tensorPoint_comp_tateAction T]
  -- On the left, the action on K restricted along φ pulls back to the identity class as well.
  have h_restricted :
      pullbackAlong (tensorPoint (tateGen (φ ⋙ g)) (φ ⋙ K.functor))
        (TotalH.map (restrictAlong φ) K.tateAction.toTotalH) = homClass (𝟙 (φ ⋙ K.functor)) := by
    have h_mapped :
        TotalH.map (restrictAlong φ)
            (pullbackAlong (tensorPoint (tateGen g) K.functor) K.tateAction.toTotalH) =
          TotalH.map (restrictAlong φ) (homClass (𝟙 K.functor)) :=
      congrArg _ K.pullbackAlong_tensorPoint_tateAction
    rw [map_pullbackAlong, map_homClass, CategoryTheory.Functor.map_id] at h_mapped
    exact h_mapped
  calc _ = TotalH.comp (pullbackAlong (tensorPoint (tateGen (φ ⋙ g)) (φ ⋙ K.functor))
          (TotalH.map (restrictAlong φ) K.tateAction.toTotalH)) T :=
        (TotalH.comp_assoc _ _).symm
    _ = T := by
        rw [h_restricted]
        exact TotalH.pullbackAlong_id

/-- The product with a class ξ in total Ext(P, 𝕋), 𝕋 the Tate module `New.Variety.tateModule`. For
S with flat values it is the additive map y ↦ y · ξ from total Ext(S, M) to total Ext(S ⊗ P, M),
where y · ξ is the Yoneda composite S ⊗ P → S ⊗ 𝕋 → M ⊗ 𝕋 → M of S ⊗ ξ, y ⊗ 𝕋 and
`New.Variety.TorsionCoeff.tateAction`. -/
def TorsionCoeff.mulClass [HasFlatValues S] (ξ : TotalH P (tateModule g)) :
    TotalH S M.functor →+ TotalH ((abTensor.obj S).obj P) M.functor :=
  (ξ.map (abTensor S)).comp.comp (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH)

lemma TorsionCoeff.mulClass_apply [HasFlatValues S] (ξ : TotalH P (tateModule g))
    (y : TotalH S M.functor) :
    M.mulClass ξ y = TotalH.comp (TotalH.map (abTensor S) ξ)
      (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH y) :=
  rfl

/-- The product is natural in the coefficient. Let φ : C' ⥤ C, K a coefficient along g (an ℓ-torsion
functor with Zariski descent, `TorsionCoeff`) and M' one along φ ⋙ g, and let S have flat values.
Let y be a class in total Ext(S, K), ξ one in total Ext(P, 𝕋) (𝕋 the Tate module) and T one in total
Ext(K∘φ, M'). Restricting the product y · ξ ∈ total Ext(S ⊗ P, K) along φ and composing with T gives
the product of (y restricted, then T) with ξ restricted. -/
lemma TorsionCoeff.mulClass_naturality [HasFlatValues S] (ξ : TotalH P (tateModule g))
    (y : TotalH S K.functor) :
    mapThenComp (restrictAlong φ) T (K.mulClass ξ y) =
      M'.mulClass (S := φ ⋙ S) (P := φ ⋙ P) (TotalH.map (restrictAlong φ) ξ)
        (mapThenComp (restrictAlong φ) T y) := by
  -- Both sides expand to the product of S ⊗ ξ, y ⊗ 𝕋, `T` ⊗ 𝕋 and the action μ (𝕋 the Tate
  -- module): restriction along φ and tensoring with 𝕋 are multiplicative, and `T` commutes with μ.
  -- Restricting along φ and tensoring commute, as the two composite functors agree by definition.
  have h_ξ : TotalH.map (restrictAlong φ) (TotalH.map (abTensor.obj S) ξ) =
      TotalH.map (abTensor.obj (φ ⋙ S)) (TotalH.map (restrictAlong φ) ξ) := by
    rw [TotalH.map_map, TotalH.map_map]
    rfl
  have h_y : TotalH.map (restrictAlong φ) (TotalH.map (abTensor.flip.obj (tateModule g)) y) =
      TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) (TotalH.map (restrictAlong φ) y) := by
    rw [TotalH.map_map, TotalH.map_map]
    rfl
  calc mapThenComp (restrictAlong φ) T (K.mulClass ξ y)
      = TotalH.comp (TotalH.map (restrictAlong φ) (TotalH.map (abTensor.obj S) ξ))
          (TotalH.comp
            (TotalH.map (restrictAlong φ) (TotalH.map (abTensor.flip.obj (tateModule g)) y))
            (TotalH.comp (TotalH.map (restrictAlong φ) K.tateAction.toTotalH) T)) :=
        (map_comp_assoc (restrictAlong φ) T).trans
          (congrArg _ (map_comp_assoc (restrictAlong φ) T))
    _ = TotalH.comp (TotalH.map (abTensor.obj (φ ⋙ S)) (TotalH.map (restrictAlong φ) ξ))
          (TotalH.comp
            (TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) (TotalH.map (restrictAlong φ) y))
            (TotalH.comp (TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) T)
              M'.tateAction.toTotalH)) :=
        -- (a term: `rw` cannot match these sides, whose implicit objects differ by unfolding)
        congrArg₂ (fun a b ↦ TotalH.comp a b) h_ξ
          (congrArg₂ (fun a b ↦ TotalH.comp a b) h_y (K.tateAction_comm φ M' T))
    _ = M'.mulClass (S := φ ⋙ S) (P := φ ⋙ P) (TotalH.map (restrictAlong φ) ξ)
          (mapThenComp (restrictAlong φ) T y) :=
        congrArg _ (map_comp_assoc (abTensor.flip.obj (tateModule (φ ⋙ g))) _).symm

end TateAction

/-!
## The projective line, the class η and the line formula

The projective line `New.Variety.projLine` sends a ring `B` to the points `(1 + u v : v)`. Along a
ring map the chosen rows change by units, and these units form a cocycle from `ℤ[ℙ¹]` to `𝔾_m`
(`New.Variety.projLine.cocycle`), the cocycle of `O(1)`. For a coefficient `M`, the product with `η`
at a point is `New.Variety.TorsionCoeff.etaAt`; the projective line formula
(`New.Variety.TorsionCoeff.HasLineFormula`) says that `1` and `η` are a basis over the cohomology of
every `S`.

Here `g : C ⥤ TestOver A` is a functor to tests over `A`, `New.Variety.ringOf g` gives the ring of
`g c`, `New.Variety.freeAb` is `Y ↦ ℤ[Y]`, and `New.Variety.H N F n` is `Extⁿ(N, F)` of functors
`C ⥤ Ab`.
-/

section LineChernClass

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.FreeAbelianGroup _root_.GRHReadable.Ideal _root_.Ideal

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  (g : C ⥤ TestOver A)

/-! ### The projective line and the cocycle of `O(1)` -/

namespace projLine

variable {B B' : CommRingCat} (f : B ⟶ B') (q : projLine B)

/-- If `f` sends the first coordinate of the row of `q` to a unit, then the row of the image point
also has a unit as first coordinate. -/
lemma isUnit_fst_unimodularRow_map (h_unit : IsUnit (f (unimodularRow q).fst)) :
    IsUnit (unimodularRow (projLine.map f q)).fst := by
  rw [show f (unimodularRow q).fst = (rowUnit f (FreeAbelianGroup.of q)).down.toMul.val *
      (unimodularRow (projLine.map f q)).fst from congrArg Prod.fst (unimodularRow_map f q)]
    at h_unit
  exact (IsUnit.mul_iff.mp h_unit).right

/-- The complement of `(0 : 1)`: the points whose row has a unit as first coordinate. -/
def affineChart : Subfunctor projLine where
  obj _ := {q | IsUnit (unimodularRow q).1}
  map f q h_unit := isUnit_fst_unimodularRow_map f q (IsUnit.map f.hom h_unit)

end projLine

open _root_.GRHReadable.New.Variety.projLine

/-! ### The class `η` -/

/-! ### The product with `η` on a coefficient, and the line formula -/

/-- The family `etaTensor` tensors the class `η` on the category of all tests over `A` with every
coefficient. -/
lemma TorsionCoeff.isTensorClass_etaTensor :
    IsTensorClass (etaClass (𝟭 (TestOver A))) TorsionCoeff.etaTensor :=
  (exists_isTensorClass (etaClass (𝟭 (TestOver A)))).choose_spec

end LineChernClass

section EtaProduct

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.FreeAbelianGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.projLine

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} {S : AbFunctor C} {Y : C ⥤ Type 1} (φ : C' ⥤ C)

/-- The class `etaTensorClass g S` is natural in the coefficient `S`, for classes of every
degree. -/
lemma etaTensorClass_naturality {S' : AbFunctor C} (y : TotalH S S') :
    comp (map (abTensor.flip (freeAb (projLineAlong g))) y) (etaTensorClass g S').toTotalH =
      comp (etaTensorClass g S).toTotalH (map (abTensor.flip (tateModule g)) y) :=
  TorsionCoeff.isTensorClass_etaTensor.comm C g S S' y

/-- The class `etaTensorClass g S` is compatible with restriction along a functor `φ`. -/
lemma map_restrictAlong_etaTensorClass :
    map (restrictAlong φ) (etaTensorClass g S).toTotalH =
      (etaTensorClass (φ ⋙ g) (φ ⋙ S)).toTotalH :=
  TorsionCoeff.isTensorClass_etaTensor.restrict C g S C' φ

/-- A section `q` of `Y` as a map `ℤ[pt] ⟶ ℤ[Y]`. -/
abbrev freeAbSectionMap (q : Y.sections) : freeAb (onePointFunctor C) ⟶ freeAb Y :=
  freeAb.map (sectionMap q)

/-- The class `η` is compatible with restriction along a functor `φ`. -/
lemma map_restrictAlong_etaClass :
    map (restrictAlong φ) (etaClass g).toTotalH = (etaClass (φ ⋙ g)).toTotalH := by
  -- Restriction along `φ` is exact, so it maps the product of the extension classes of the cocycle
  -- and of the Kummer sequence to the product of the extension classes of the restricted sequences,
  -- which are the sequences along `φ ⋙ g`.
  rw [etaClass, etaClass, TotalH.map_of, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.mapExactFunctor_extClass]
  rfl

/-- If `S` has flat values, then `etaTensorClass g S` is the image of `η` under the exact functor
`S ⊗ -`. -/
lemma etaTensorClass_of_hasFlatValues [HasFlatValues S] :
    (etaTensorClass g S).toTotalH = map (abTensor S) (etaClass g).toTotalH := by
  have h_restrict : (etaTensorClass g S).toTotalH =
      map (abTensor S) (map (restrictAlong g) (etaClass (𝟭 (TestOver A))).toTotalH) :=
    TorsionCoeff.isTensorClass_etaTensor.eq_of_flat C g S
  rw [h_restrict, map_restrictAlong_etaClass]
  -- `g ⋙ 𝟭 _` is `g` by definition
  rfl

/-- If the cocycle of `O(1)`, pulled back along `b`, is the coboundary of a family of units `u`,
then `η` pulls back to zero along `b`. -/
lemma map_etaClass_eq_zero_of_coboundary (b : freeAb Y ⟶ freeAb (projLineAlong g))
    (u : ∀ c : C, Y c → (ringOf g ⋙ Gm) c)
    (h_coboundary : ∀ (c d : C) (f : c ⟶ d) (x : Y c), (ringOf g ⋙ Gm).map f (u c x) =
      (cocycle g).component f (b c (FreeAbelianGroup.of x)) + u d (Y.map f x)) :
    H.map (tateModule g) b 2 (etaClass g) = 0 := by
  -- The units `u` trivialize the cocycle along `b`, so `b` lifts to the middle term of the
  -- extension `(cocycle g).extension`, and the extension class dies on the middle term.
  let s (c : C) (x : Y c) : (cocycle g).extension.X₂ c := (-u c x, b c (.of x))
  have h_nat (c d : C) (f : c ⟶ d) (x : Y c) :
      s d (Y.map f x) = (cocycle g).extension.X₂.map f (s c x) := by
    refine Prod.ext ?_ (b.naturality_apply f (.of x))
    simpa [s, Cocycle.extension, eq_neg_add_iff_add_eq, add_neg_eq_iff_eq_add] using
      h_coboundary c d f x
  let b' : freeAb Y ⟶ (cocycle g).extension.X₂ := freeAb.desc s h_nat
  -- the second coordinate of `b'` is `b`
  have h_lift : b = b' ≫ (cocycle g).extension.g := freeAb.hom_ext fun c x ↦ by aesop
  -- `etaClass` starts with the extension class of the cocycle, which dies on the middle term.
  have h_middle : H.map (tateModule g) (cocycle g).extension.g 2 (etaClass g) = 0 := by
    simp [etaClass, H.map, ShortComplex.ShortExact.comp_extClass_assoc]
  rw [h_lift, H.map_comp]
  exact (congrArg (H.map (tateModule g) b' 2) h_middle).trans (map_zero _)

/-- The class `η` pulls back to zero along a map `b` into the affine chart, where the first
coordinate of the row is a unit. -/
lemma pullbackAlong_etaClass_eq_zero_of_isUnit (b : Y ⟶ projLineAlong g)
    (h_unit : ∀ (c : C) (x : Y c), IsUnit (unimodularRow (b c x)).fst) :
    pullbackAlong (freeAb.map b) (etaClass g).toTotalH = 0 := by
  -- The first coordinate of the row trivializes the cocycle.
  have h_zero : H.map (tateModule g) (freeAb.map b) 2 (etaClass g) = 0 := by
    refine map_etaClass_eq_zero_of_coboundary _ (fun c x ↦ ⟨(h_unit c x).unit⟩)
      fun c d f x ↦ Gm.ext.mpr ?_
    show (ringOf g).map f (unimodularRow (b c x)).fst =
      (rowUnit ((ringOf g).map f) (.of (b c x))).down.toMul.val *
        (unimodularRow (b d (Y.map f x))).fst
    rw [b.naturality_apply f x]
    exact congrArg Prod.fst (unimodularRow_map ((ringOf g).map f) (b c x))
  rw [pullbackAlong_of, h_zero, map_zero]

/-- `mapThenComp Φ u x` is `Φ x` followed by `u`. -/
lemma mapThenComp_eq_comp_map {E E' : Type 1} [Category E] [Category E']
    (Φ : AbFunctor E ⥤ AbFunctor E') [IsExactFunctor Φ] {N F : AbFunctor E} {K : AbFunctor E'}
    (u : TotalH (Φ.obj F) K) (x : TotalH N F) :
    mapThenComp Φ u x = comp (map Φ x) u :=
  rfl

namespace TorsionCoeff

variable [InvertsPrime A ℓ]
  (M K : TorsionCoeff g) (M' : TorsionCoeff (φ ⋙ g)) (T : TotalH (φ ⋙ K.functor) M'.functor)

/-- As a total class, `M.etaAt b` is the pullback along `x ↦ x ⊗ b` of the product of `M ⊗ η` and
`M.tateAction`. -/
lemma toTotalH_etaAt (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    (M.etaAt b).toTotalH = pullbackAlong (tensorPoint b M.functor)
      (comp (etaTensorClass g M.functor).toTotalH M.tateAction.toTotalH) := by
  rw [comp_of (h := rfl), pullbackAlong_of, etaAt, AddMonoidHom.mk'_apply]
  -- the degrees `2` and `2 + 0` agree by definition
  rfl

/-- The product of a class `y` from `S` to `M` with `M.etaAt b` is the composite of `x ↦ x ⊗ b`,
`S ⊗ η`, `y ⊗ T` and the action `M.tateAction`. -/
lemma comp_etaAt (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g))
    (y : TotalH S M.functor) :
    comp y (M.etaAt b).toTotalH = pullbackAlong (tensorPoint b S)
      (comp (etaTensorClass g S).toTotalH
        (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH y)) := by
  -- Both `tensorPoint b` and `etaTensorClass g` are natural in the coefficient: move `y` past them.
  have h_point : comp y (homClass (tensorPoint b M.functor)) =
      pullbackAlong (tensorPoint b S) (map (abTensor.flip (freeAb (projLineAlong g))) y) := by
    nth_rw 1 [← TotalH.map_id (x := y)]
    exact y.naturality (tensorPoint b)
  calc comp y (M.etaAt b).toTotalH
      = comp y (comp (homClass (tensorPoint b M.functor))
          (comp (etaTensorClass g M.functor).toTotalH M.tateAction.toTotalH)) :=
        congrArg (comp y) (toTotalH_etaAt M b)
    _ = comp (homClass (tensorPoint b S)) (comp (map (abTensor.flip (freeAb (projLineAlong g))) y)
          (comp (etaTensorClass g M.functor).toTotalH M.tateAction.toTotalH)) :=
        TotalH.comp_assoc_of_sq h_point _
    _ = comp (homClass (tensorPoint b S)) (comp (etaTensorClass g S).toTotalH
          (comp (map (abTensor.flip (tateModule g)) y) M.tateAction.toTotalH)) :=
        congrArg (comp (homClass (tensorPoint b S)))
          (TotalH.comp_assoc_of_sq (etaTensorClass_naturality y) _)

/-- Let `K` be a coefficient along `g`, `M'` one along `φ ⋙ g`, and `T` (not the Tate module) a
class of any degree in total Ext from `K` restricted along `φ` to `M'`. Then `T` commutes with the
product with `η` at `b`: restricting `K.etaAt b` along `φ` and composing with `T` is `T` followed by
`M'.etaAt` at `b` restricted. -/
lemma etaAt_naturality (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    mapThenComp (restrictAlong φ) T (K.etaAt b).toTotalH =
      comp T (M'.etaAt (φ.whiskerLeft b)).toTotalH := by
  -- `T` commutes with `tateAction`, and `etaTensorClass` is compatible with restriction along `φ`.
  calc mapThenComp (restrictAlong φ) T (K.etaAt b).toTotalH
      = comp (map (restrictAlong φ) (comp (homClass (tensorPoint b K.functor))
          (comp (etaTensorClass g K.functor).toTotalH K.tateAction.toTotalH))) T :=
        congrArg (fun x ↦ comp (map (restrictAlong φ) x) T) (toTotalH_etaAt K b)
    _ = comp (homClass (tensorPoint (φ.whiskerLeft b) (φ ⋙ K.functor)))
          (comp (etaTensorClass (φ ⋙ g) (φ ⋙ K.functor)).toTotalH
            (mapThenComp (restrictAlong φ) T K.tateAction.toTotalH)) := by
        rw [map_comp_assoc, map_comp_assoc, mapThenComp_eq_comp_map, map_homClass,
          map_restrictAlong_etaTensorClass]
        -- the sides differ only in implicit objects, `(restrictAlong φ).obj F` against `φ ⋙ F`
        rfl
    _ = comp (homClass (tensorPoint (φ.whiskerLeft b) (φ ⋙ K.functor)))
          (comp (etaTensorClass (φ ⋙ g) (φ ⋙ K.functor)).toTotalH
            (comp (map (abTensor.flip (tateModule (φ ⋙ g))) T) M'.tateAction.toTotalH)) := by
        rw [K.tateAction_comm φ M' T]
    _ = comp T (M'.etaAt (φ.whiskerLeft b)).toTotalH := (comp_etaAt M' (φ.whiskerLeft b) T).symm

/-- Pulling `M.mulClass ζ y` back along `x ↦ x ⊗ σ` equals pulling `M.mulClass (σ^* ζ) y` back along
`x ↦ x ⊗ 1`, where `σ^* ζ` is `ζ` pulled back along `σ`. -/
lemma pullbackAlong_tensorPoint_mulClass {S : AbFunctor C} [HasFlatValues S]
    {Q : AbFunctor C} (σ : freeAb (onePointFunctor C) ⟶ Q) (ζ : TotalH Q (tateModule g))
    (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint σ S) (M.mulClass ζ y) =
      pullbackAlong (tensorPoint (𝟙 (freeAb (onePointFunctor C))) S)
        (M.mulClass (pullbackAlong σ ζ) y) := by
  -- `x ↦ x ⊗ σ` is `x ↦ x ⊗ 1` followed by `S ⊗ σ`, by definition
  have h_tp : tensorPoint σ S =
      tensorPoint (𝟙 (freeAb (onePointFunctor C))) S ≫ (abTensor S).map σ := rfl
  have h_map : map (abTensor S) (pullbackAlong σ ζ) =
      pullbackAlong ((abTensor S).map σ) (map (abTensor S) ζ) :=
    map_pullbackAlong
  rw [h_tp, ← pullbackAlong_pullbackAlong, mulClass_apply, mulClass_apply, h_map, comp_assoc]
  rfl -- `pullbackAlong` is composition with `homClass`

/-- Let `S` have flat values. If `ξ` pulled back along `ρ` is `η` pulled back along `b`, then the
product `M.mulClass ξ y` of `y` with `ξ`, pulled back along `x ↦ x ⊗ ρ`, is the product of `y`
with `M.etaAt b`. -/
lemma mulClass_eq_comp_etaAt [HasFlatValues S] {P : AbFunctor C} (ξ : TotalH P (tateModule g))
    (ρ : freeAb (onePointFunctor C) ⟶ P) {b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)}
    (hξ : pullbackAlong ρ ξ = pullbackAlong b (etaClass g).toTotalH) (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint ρ S) (M.mulClass ξ y) = comp y (M.etaAt b).toTotalH := by
  -- For flat `S` the class `etaTensorClass g S` is `S ⊗ η`, so the right side is the product of `y`
  -- with `η` pulled back along `x ↦ x ⊗ b`. Move both pullbacks to `x ↦ x ⊗ 1` and use `hξ`.
  have h_right : comp y (M.etaAt b).toTotalH =
      pullbackAlong (tensorPoint b S) (M.mulClass (etaClass g).toTotalH y) := by
    rw [comp_etaAt, etaTensorClass_of_hasFlatValues, mulClass_apply]
    rfl -- the sides differ only in implicit objects
  rw [h_right, pullbackAlong_tensorPoint_mulClass M ρ ξ y,
    pullbackAlong_tensorPoint_mulClass M b (etaClass g).toTotalH y, hξ]

lemma lineBasis_false : M.lineBasis false = M.cupClass := rfl

/-- Restricting `M.etaAt b` to the category of points of `X` gives `etaAt` of the restrictions. -/
lemma map_etaAt_onElements (X : C ⥤ Type 1)
    (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    map (restrictAlong (elementsProj X)) (M.etaAt b).toTotalH =
      (M.onElements.etaAt ((elementsProj X).whiskerLeft b)).toTotalH := by
  -- `etaAt_naturality` for the identity class of `M` restricted to the points of `X`
  exact comp_id.symm.trans ((etaAt_naturality (elementsProj X) M M.onElements
    (homClass (𝟙 (elementsProj X ⋙ M.functor))) b).trans pullbackAlong_id)

end TorsionCoeff

end EtaProduct

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.SubringSplitting
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Subring end GRHReadable.Subring
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting absolutely integrally closed subrings with a Mayer–Vietoris sequence

This file gives a splitting step in an induction over the absolutely integrally closed subrings of
an algebraically closed field `K` that contain the image of `γ : D →+* K`. A subring `B` of this
kind that is not a valuation ring is replaced by the integral closures of `B[t]` and `B[1 / t]`,
as in the cover of a projective line by two charts. These two larger rings fit into a short exact
Mayer–Vietoris sequence of locally constant `ZMod ℓ`-valued functions on the spectra modulo `J`.

## Main definitions and results

* `New.Variety.absIntegrallyClosedSubrings`: the absolutely integrally closed subrings of `K`
  containing the image of `γ`.
* `New.Variety.absIntegrallyClosedSubrings.quotientFunctor`: the functor `B ↦ B / J B` on these
  subrings.
* `New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`: the two larger
  rings and a short exact Mayer–Vietoris sequence of locally constant `ZMod ℓ`-valued functions on
  the spectra modulo `J`.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosed`: A is absolutely integrally closed: every monic polynomial
  over A of positive degree has a root in A.
* `New.ThePrime`: `ThePrime ℓ` fixes the prime `ℓ` (it extends `Fact ℓ.Prime`).
* `New.Variety.locConstSpec`: For an abelian group Λ, the functor on commutative rings sending A to
  the group of locally constant functions Spec A → Λ; it sends a ring map to pull-back along the map
  of spectra.
* `New.Variety.IsLineChartCase` (in `Lib.Cohomology.ProperBaseChange.LineCharts`): the condition on
  the chart `R[1 / a]` of a line modulo an ideal `I` of `R`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

section SubringSplitting

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHReadable.Subring _root_.Subring _root_.Ideal.Quotient _root_.IsLocalization _root_.IsLocalization.Away _root_.PrimeSpectrum _root_.Fact _root_.LocallyConstant _root_.IsLocalRing _root_.GRHReadable.Ideal _root_.Ideal _root_.LocalSubring

variable {ℓ : ℕ} {K : Type} [ThePrime ℓ] [Field K] {S T U : Subring K}
  [h : Fact (S ≤ T)] {D : CommRingCat} (J : Ideal D) (γ : D →+* K)

attribute [local instance] GRHReadable.New.Variety.instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed
/-- The integral closure of `S[s]` in `K` contains `S`. -/
lemma le_integralClosureAdjoin [IsAlgClosed K]
    (S : Subring K) (s : K) : S ≤ integralClosureAdjoin S s := by
  -- gives the instance `IsIntegrallyClosedIn` that `integralClosureAdjoin_le_iff` needs
  have := isAbsIntegrallyClosed_integralClosureAdjoin S s
  exact (integralClosureAdjoin_le_iff.mp le_rfl).left

section Splitting

attribute [local instance] GRHReadable.New.Variety.instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed
variable {γ} {B B₁ B₂ B₃ : absIntegrallyClosedSubrings γ}

/-- If `B` splits into `B₁` and `B₂` (`IsSplitting`), then `B₁ ⊓ B₂ = B`. -/
lemma absIntegrallyClosedSubrings.IsSplitting.inf_eq [IsAlgClosed K]
    (h_split : IsSplitting B B₁ B₂ B₃) :
    B₁.val ⊓ B₂.val = B.val := by
  -- `B` is integrally closed, so it is the intersection of the valuation rings that contain it.
  have hB_aic : IsAbsIntegrallyClosed B.val := absIntegrallyClosedSubrings.isAbsIntegrallyClosed B
  refine le_antisymm ?_ (le_inf h_split.lt_left.le h_split.lt_right.le)
  refine (le_iInf fun ⟨V, hBV⟩ ↦ ?_).trans eq_iInf_of_isIntegrallyClosedIn.ge
  exact (h_split.le_or_le V hBV).elim inf_le_of_left_le inf_le_of_right_le

end Splitting

end New.Variety

end SubringSplitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.PointsOfProperSchemes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Functors of points of proper schemes: closed loci, atlases and descent of relations

Schemes over `Spec R` are studied through their functors of points. The functor of points of a
proper scheme is proper and separated. On comparable rings (`New.Variety.IsComparableRing`), its
points all come from one affine scheme. If the scheme is smooth of relative dimension `d` after base
change to `k`, it also has an étale atlas.

## Main definitions and results

* `New.Variety.exists_ideal_le_ker_iff_factors`: for a closed immersion `i : Z ⟶ X` and a point `a`
  of `X` with values in `S`, one ideal `I` of `S` describes the ring maps `γ : S →+* B` along which
  `a` lands in `Z`, namely those that kill `I`. It is finitely generated if `i` is of finite
  presentation.
* `New.Variety.exists_locallyOfFiniteType_forall_factors`: a proper scheme `X` over `Spec R`
  receives a morphism `Spec T ⟶ X` from one affine scheme, locally of finite type, through which
  every point with values in a comparable ring (`New.Variety.IsComparableRing`) factors.
* `New.Variety.isProperOver_pointsToBase`: the functor of points of `X` over `R` satisfies
  `New.Variety.IsProperOver`.
* `New.Variety.isSeparatedFunctor_algPointsOf`: for an `R`-algebra `k` and a proper scheme `W` over
  `Spec R`, the points of `W` with values in `k`-algebras form a separated functor
  (`New.Variety.IsSeparatedFunctor`).
* `New.Variety.hasAtlas_algPointsOf`: if moreover `W` is smooth of relative dimension `d` after base
  change to `k`, the functor has an atlas of dimension `d`.
* `New.Variety.isAffinelyCovered_algPointsOf`: on rings satisfying `New.Variety.IsComparableRing`,
  one affine scheme surjects onto the points of a proper `W`.
* `New.Variety.exists_hom_of_rel` builds a homomorphism A → B of commutative group objects over S
  from a homomorphism f : W → B and a relation between T-points of W and of A. The relation is
  stable under pull-back and subtraction, compatible with f, and defined on an fpqc cover of A.

Notions from other files:
* `New.Variety.IsComparableRing`, applied to the identity map of a ring: for any a, b in the ring
  there is an idempotent e with a ∣ e * b and b ∣ (1 - e) * a.
* `New.Variety.pointsToBase`: For a morphism s: X → Spec R, the map from the functor of points of X
  to the functor A ↦ Hom(R, A) that sends x ∈ X(A) to the ring map R → A of s∘x.
* `New.Variety.HasAtlas`: X is separated and has finitely many charts, each with exactly d étale
  coordinates, that contain every field-valued point.
* `New.Variety.IsOpenSubfunctor`: V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A
  such that, for φ: A → B, φ(x) ∈ V(B) iff φ(I)B = B.
* `New.IsAdditive`: The morphism f : A → B of commutative group objects is a homomorphism: composing
  with f is additive on U-points for every U.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.HodgeTate.PeriodMap` for
sources.
-/

/-! ## Morphisms of spectra over a base and algebra maps -/

/-! ## The ideal cutting out the locus of a closed subscheme -/

/-! ## Properness of the functor of points of a proper scheme -/

section ProperSchemes

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.CommRingCat _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Limits.terminal _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.TopologicalSpace _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.GRHReadable.Set _root_.Set _root_.CategoryTheory.Limits.Cofan.IsColimit _root_.AlgebraicGeometry.IsOpenImmersion _root_.Fintype _root_.CategoryTheory.prod _root_.CategoryTheory.Limits.prod

variable {X : Scheme} {R : CommRingCat} (s : X ⟶ Spec R)

/-- If `s : X ⟶ Spec R` is a proper morphism of schemes, then the functor of points `A ↦ X(A)` with
its structure map `pointsToBase s` is proper over `R` (`New.Variety.IsProperOver`). The locus where
two points agree is cut out by an ideal. There are a ring `T` and a point `a ∈ X(T)` such that each
point of `X` in an algebraically closed field `K` that maps `R` into a valuation ring `O` of `K` is
the image of `a` under some `T → O ⊆ K`. -/
lemma New.Variety.isProperOver_pointsToBase [IsProper s] : IsProperOver (pointsToBase s) := by
  have : X.IsSeparated := by
    rw [X.isSeparated_iff, ← comp_from s]
    infer_instance
  refine ⟨fun C ⟨x⟩ ⟨y⟩ ↦ ?_, ?_⟩
  · -- Two points agree exactly where the pair factors through the closed diagonal, and
    -- `exists_ideal_le_ker_iff_factors` cuts that locus out by an ideal `I`.
    obtain ⟨I, -, hI⟩ := exists_ideal_le_ker_iff_factors (diag X) (lift x y)
    refine ⟨I, fun B f ↦ ULift.up_inj.trans ?_⟩
    simp only [hI, prod.hom_ext_iff]
    simp
    constructor
    · intro h
      refine ⟨Spec.map f ≫ x, ?_, ?_⟩
      · erw [Limits.prod.lift_fst, Limits.prod.lift_fst]
      · erw [Limits.prod.lift_snd, Limits.prod.lift_snd]
        exact h
    · rintro ⟨l, h1, h2⟩
      erw [Limits.prod.lift_fst, Limits.prod.lift_fst] at h1
      erw [Limits.prod.lift_snd, Limits.prod.lift_snd] at h2
      rw [← h1, ← h2]
  · -- A geometric point `z` whose ring map on `R` lands in the valuation ring `O` extends to
    -- an `O`-point by the valuative criterion, and `O`-points factor through the atlas `a`,
    -- as a valuation ring is a comparable ring.
    obtain ⟨T, a, -, ha⟩ := exists_locallyOfFiniteType_forall_factors s
    refine ⟨T, ⟨a⟩, fun {K} _ _ O z hz ↦ ?_⟩
    -- A proper morphism is universally closed, so valuative squares have liftings.
    have h_val : ValuativeCriterion.Existence s :=
      (UniversallyClosed.eq_valuativeCriterion.le X (Spec R) s inferInstance).left
    -- The ring map `ρ : R ⟶ K` under `z` factors through `ρ₀ : R → O`, which gives a square.
    let ρ₀ : R →+* O := (baseRingMap (pointsToBase s) z).hom.codRestrict O hz
    have hρ : Spec.map (baseRingMap (pointsToBase s) z) = z.down ≫ s := map_preimage _
    have h_comm : z.down ≫ s = Spec.map (ofHom (algebraMap O K)) ≫ Spec.map (ofHom ρ₀) := by
      rw [← hρ, ← Spec.map_comp]
      rfl
    let sq : ValuativeCommSq s :=
      { R := O, K := K, i₁ := z.down, i₂ := Spec.map (ofHom ρ₀), commSq := ⟨h_comm⟩ }
    obtain ⟨l, hl⟩ : ∃ l : Spec (of O) ⟶ X, Spec.map (ofHom O.subtype) ≫ l = z.down := by
      obtain ⟨⟨lifting⟩⟩ := h_val sq
      exact ⟨lifting.l, lifting.fac_left⟩
    obtain ⟨u, hu⟩ := ha (of O) isTest_of_preValuationRing.isComparableRing l
    refine ⟨u, congrArg ULift.up ?_⟩
    change Spec.map (u ≫ ofHom O.subtype) ≫ a = z.down
    rw [Spec.map_comp, Category.assoc, hu, hl]

end ProperSchemes

/-!
## Separatedness, affine covers and étale atlases for points

The passage from schemes to functors of points: for a scheme `W` over `Spec R` and an `R`-algebra
`k`, `New.Variety.algPointsOf k R W` sends a `k`-algebra `A` to `W(A)`.

* `New.Variety.isOpenSubfunctor_of_landsIn`: the points that land in an open subset form an open
  subfunctor.
-/

/-!
## Homomorphisms from relations total on an fpqc cover

`New.Variety.exists_hom_of_rel` uses that representable functors are sheaves for the fpqc topology.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.Theorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.ResiduePlace end GRHReadable.New.Variety.ResiduePlace
namespace GRHReadable.New.Variety.absIntegrallyClosedSubrings end GRHReadable.New.Variety.absIntegrallyClosedSubrings
namespace GRHReadable.Subring end GRHReadable.Subring
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Proper base change over AIC valuation rings and its consequences for ℤ/ℓ-cohomology

Spaces are functors on rings. A space is proper over `A` (`New.Variety.IsProperOver`) if its
diagonal is cut out by ideals and a valuative criterion holds with one universal point.
`New.Variety.TestOver` A is the category of A-algebras that are test rings (absolutely integrally
closed reduced rings where any two elements are comparable for divisibility after splitting by an
idempotent; `testIncl` includes them in rings), `New.Variety.H` N F n is Extⁿ(N, F) among functors
to abelian groups, and the coefficients are ℤ/ℓ for a prime ℓ invertible in the base. The file
proves proper base change over an absolutely integrally closed local domain that is a valuation ring
and derives three consequences: injectivity of restriction to the residue fibre, invariance of
cohomology under extension of algebraically closed fields, and openness of zero sets of classes.
These results then give detection at points for coefficients that are ℤ/ℓ on the zero locus of a
family of ideals, in the form used to prove that Leray–Hirsch maps are bijective.

## Main definitions and results

* `New.Variety.IsProperOver.proper_base_change`: for `Y` proper over an absolutely integrally closed
  valuation ring `A` in which `ℓ` is invertible, the closed fibre of `Y` has the cohomology of `Y`.
* `New.Variety.IsProperOver.injective_map_residue`: over an absolutely integrally closed local
  domain that is a valuation ring, a class is determined by its restriction to the fibre over the
  residue field.
* `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`: cohomology does not change under an
  extension `S → T` of algebraically closed fields over `R`.
* `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero`: over a test ring, the primes at which a
  class vanishes form an open set, and a class that vanishes at every prime is zero.
* `New.Variety.IsDetectedAtPoints`: the property of a coefficient F that classes over a test are
  detected at the residue fields of its primes (zero sets are open, and a class that vanishes at
  every prime is zero), and that extending a field test changes nothing; a structure with one field
  for each of these two properties.
* `New.Variety.IdealFamily.isDetectedAtPoints_of_proper`: for X proper over ℤ and I a family of
  ideals on X × Spec A, a coefficient that is ℤ/ℓ on the locus I = 0, this locus being dense, has
  that property. Idea: the locus W = {I = 0} is proper over A, and over a test c the cohomology with
  coefficients F is that of W_c with coefficients ℤ/ℓ.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosedLocal`: A is an absolutely integrally closed local domain: a
  local domain in which every monic polynomial of positive degree has a root.
* `New.Variety.IsCohomEquiv`: α : N' → N induces bijections Extⁿ(N, F) → Extⁿ(N', F) for all n.
* `New.Variety.locConstCoeff` Λ: the coefficient on test rings given by the locally constant
  functions Spec B → Λ.
* `New.Variety.IsTestCohomEquiv` Λ u: the map u of functors on rings, restricted to test rings,
  induces such bijections for the coefficient `locConstCoeff Λ`.
* `New.Variety.reprBy`: the functor h_A = Hom(A, −) represented by A.
* `New.Variety.IsCohomDense`: U ⊆ Y is dense for F if for every point h_A → Y the inclusion of the
  preimage of U in h_A is such an equivalence.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.zeroPoints`: For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B)
  whose structure map R → B sends I to 0; `New.Variety.unitPoints`: those whose structure map sends
  every element of I to a unit.

## Relation to the literature

Known result: Proper base change and invariance under extension of algebraically closed fields. Here
the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring, and
properness of a functor (`New.Variety.IsProperOver`) means a closed diagonal and a valuative
criterion. The proof reduces to spaces of places of a field and then uses Zorn's lemma on subrings
with a Mayer–Vietoris splitting, together with Kummer theory. Source: Artin, SGA 4 Exp. XII 5.1,
5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of places as in Scholze, Étale
cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber, Math. Ann. 295 (1993).
-/

noncomputable section

/-!
## Proper base change over absolutely integrally closed valuation rings

Proper base change for ℤ/ℓ-cohomology on test rings. The proof works on spaces of places:
* `ResiduePlace.ValuativeLift s ξ`: for a point `ξ ∈ Y(P)`, with `P` absolutely flat with
  algebraically closed residue fields, a lift of `ξ` to the product of the valuation rings of all
  places of `P`.
* `ResiduePlace.placeSpace z`, `ResiduePlace.placeSpaceMap z`: its space of places, mapping to `Y`;
  `placeGraph x` is the ring of pairs `(t, c)` such that the place `x` gives `t ∈ P` the value `c`.
* `ResiduePlace.killingPlaces z q`: the places that give every element of the ideal `q` the value
  `0`; for `q` maximal, `ResiduePlace.placesFiniteOn z J B` are those among them that are finite
  on the subring `B` of the residue field at `q` and whose structure map kills the ideal `J`.
* `IsAcyclicOver σ Λ`: for `σ : T → h_B` on test rings, the locally constant functions on the
  spectrum of `B` give `H⁰(T, Λ)`, and `Hⁿ(T, Λ) = 0` for `n > 0`.
-/

section ProperBaseChange2

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.IsLocalRing _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.ResiduePlace _root_.GRHReadable.New.Variety.absIntegrallyClosedSubrings _root_.Filter _root_.GRHReadable.New.Variety.Comparison _root_.ULift _root_.CategoryTheory.ULift _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.Subring _root_.Subring _root_.RingHom

/-- Let `γ : D → F` be a ring map to a field, where of any two elements of `D` one divides the
other, and let `c` be a nonempty directed family in `absIntegrallyClosedSubrings γ` (the absolutely
integrally closed subrings of `F` that contain the image of `γ`). Then the union `S` of the family
is again in `absIntegrallyClosedSubrings γ`: there is a cocone `m` over the family with vertex `S`.
Moreover, for an ideal `J` of `D` and an abelian group `Λ`, the locally constant `Λ`-valued
functions on the spectrum of `S / J S` are the colimit of those on the spectra of `B / J B` for the
members `B` of the family. -/
lemma New.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup {Λ : Ab} {F : Type} [Field F]
    {D : CommRingCat} [PreValuationRing D] (J : Ideal D) {γ : D →+* F}
    (c : Set (absIntegrallyClosedSubrings γ)) [hc : IsDirectedOrder c] [hne : Nonempty c] :
    ∃ m : Limits.Cocone (Subtype.mono_coe fun B : absIntegrallyClosedSubrings γ ↦ B ∈ c).functor,
      -- (a) the vertex is the union of the family
      m.pt.val = ⨆ B : c, B.val.val ∧
      -- (b) locally constant functions on the spectrum modulo `J` turn it into a colimit
      IsFilteredColimit ((quotientFunctor J γ ⋙ locConstSpec Λ).mapCocone m) := by
  let φ (B : c) : Subring F := B.val.val
  have h_mem (B : c) : γ.range ≤ φ B ∧ IsAbsIntegrallyClosed (φ B) := B.val.prop
  -- An element of the union lies in all large members, hence so do finitely many elements.
  have h_ev (x : ↥(iSup φ)) : ∀ᶠ B : c in atTop, x.val ∈ φ B := by
    obtain ⟨B, hB⟩ := (mem_iSup_of_directed hc.directed).mp x.prop
    exact eventually_atTop.mpr ⟨B, fun B' hBB' ↦ hBB' hB⟩
  have h_aic : IsAbsIntegrallyClosed ↥(iSup φ) := by
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨B, hB⟩ : ∃ B : c, ∀ y ∈ p.coeffs, (y : F) ∈ φ B :=
      (p.coeffs.eventually_all.mpr fun y _ ↦ h_ev y).exists
    exact (h_mem B).2.exists_root_of_coeffs_subset_range (f := inclusion (le_iSup φ B))
      fun y hy ↦ ⟨⟨y, hB y hy⟩, rfl⟩
  let S : absIntegrallyClosedSubrings γ :=
    ⟨iSup φ, le_iSup_of_le hne.some (h_mem hne.some).1, h_aic⟩
  -- It is enough that `S / J S` is the colimit of the rings `B / J B`; check this on elements.
  refine ⟨⟨S, .mk fun B ↦ ⟨⟨le_iSup φ B⟩⟩⟩, rfl,
    isFilteredColimit_locConstSpec (c := (quotientFunctor J γ).mapCocone _) ?_ ?_⟩
  · rintro ⟨x⟩
    exact (h_ev x).exists.imp fun B hB ↦ ⟨⟦⟨x, hB⟩⟧, rfl⟩
  · -- An element `x` of `B` that lies in `J S` is `γ a * f` with `a ∈ J` and `f ∈ S`, so it lies in
    -- `J B'` for any member `B'` above `B` that contains `f`.
    rintro B ⟨x⟩ hx
    obtain ⟨a, ha, f, hf⟩ := exists_map_dvd_of_mem_map (eq_zero_iff_mem.mp hx)
    have hf_val : (x : F) = γ a * f := congrArg Subtype.val hf
    obtain ⟨B', hfB', hBB'⟩ : ∃ B' : c, f.val ∈ φ B' ∧ B ≤ B' :=
      ((h_ev f).and (eventually_ge_atTop B)).exists
    let f' : φ B' := ⟨f.val, hfB'⟩
    refine ⟨B', hBB'.hom, eq_zero_iff_mem.mpr (mem_of_dvd _ ⟨f', ?_⟩ (mem_map_of_mem _ ha))⟩
    exact Subtype.ext hf_val

section ValueMaps

variable {Λ : Ab} {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P}
  {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal] {J : Ideal D}

/-- Let `v B`, for every `B` in `absIntegrallyClosedSubrings`, be a map from the places that are
finite on `B` and kill `J` to `h_{B / J B}` that sends the class of the residue of `t` to the value
of the place at `t` (as `ResiduePlace.valueMap` does). Then the comparison maps `locConstClass`
(from the locally constant functions on the spectrum of `B / J B` to the cohomology of the places;
zero in positive degree) of the maps `v B` commute with enlarging `B`. Here
`TestCohomology.antitoneFamily h_anti Λ n` sends `B` to the cohomology in degree `n` of the places
for `B`, and `quotientFunctor J _ ⋙ locConstSpec Λ` sends `B` to the locally constant functions on
the spectrum of `B / J B`. -/
lemma New.Variety.ResiduePlace.antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq
    {v : ∀ B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom),
      (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B)}
    (hv : ∀ (B : absIntegrallyClosedSubrings
      ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom))
      {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
      (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
        baseRingMap (B := C) (v B) x
          (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c)
    (h_anti : Antitone fun B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom) ↦ placesFiniteOn z J B.val)
    (n : ℕ) {B B' : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (l : B ⟶ B') (f : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B) :
    (TestCohomology.antitoneFamily h_anti Λ n).map l (locConstClass (mapOnTests (v B)) n f) =
      locConstClass (mapOnTests (v B')) n ((quotientFunctor J _ ⋙ locConstSpec Λ).map l f) := by
  -- It remains that `v B` and `v B'` agree, at a place `x` for `B'`, on the class of each `y ∈ B`.
  -- Write `y` as the residue of `t` for a pair `w = (t, c)` of the graph of `x`; both value
  -- maps send it to `c`.
  refine map_locConstClass (fun C x ↦ ?_) n
  rw [Functor.comp_map, ← Functor.map_comp_apply]
  congr 3 with ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := x.prop.2 (l.le hy)
  exact (hv B hy w.prop).trans (hv B' _ w.prop).symm

/-- If `B₃` is the ring generated by `B₁` and `B₂`, the places that are finite on `B₃` are those
that are finite on both `B₁` and `B₂`. -/
lemma New.Variety.ResiduePlace.placesFiniteOn_eq_inf_of_isSplitting
    [IsAlgClosed q.ResidueField]
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃) :
    placesFiniteOn z J B₃.val = placesFiniteOn z J B₁.val ⊓ placesFiniteOn z J B₂.val := by
  -- After unfolding, both sides say that the place kills `J` and is finite on `B₁` and on `B₂`.
  ext
  simp [placesFiniteOn, h_split.eq_sup, and_assoc, and_left_comm]

end ValueMaps

/-- The places that give the value `0` to all elements of an ideal behave like its zero locus. -/
lemma New.Variety.ResiduePlace.isZeroLocusFamily_killingPlaces {Y : PointFunctor}
    {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P} (z : ValuativeLift s ξ) :
    IsZeroLocusFamily (killingPlaces z) where
  isRelAffine := isRelAffine_killingPlaces
  mem_sSup_iff {A x c} := by
    -- the elements with the value `0` form an additive submonoid `N`
    let N : AddSubmonoid P := (placeGraph x).toAddSubmonoid.comap (AddMonoidHom.inl P A)
    change (sSup c).toAddSubmonoid ≤ N ↔ ∀ a ∈ c, a.toAddSubmonoid ≤ N
    simp [sSup_eq_iSup, Submodule.iSup_toAddSubmonoid]
  subsingleton_of_mem_top {A x} hx :=
    subsingleton_of_zero_eq_one (placeGraph_unique (hx 1 Submodule.mem_top) (one_mem _))

end ProperBaseChange2

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.PerfectClosure _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.AlgHom _root_.Polynomial _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Period _root_.Function _root_.NeZero _root_.Algebra.TensorProduct _root_.CategoryTheory.ObjectProperty _root_.CharP

/-! ### Perfect algebras and Frobenius -/

variable {S : Type} [CommRing S] [ThePrime p]

/-- The maximal ideal 𝔪 of the local ring O^♭. -/
abbrev MaxIdealFlat : Type := ↥(IsLocalRing.maximalIdeal OFlat)

lemma coe_frobPow_one (hp : (p : S) = 0) : ⇑(frobPow hp 1) = fun x : S ↦ x ^ p := by ext; simp

open _root_.LaurentPolynomial hiding C

/-! ### Algebras over a ring with p = 0: colimits and perfection -/

/-! ### Tensor products and blow-up charts -/

end PerfectAlgebras

/-! ## Étale algebras over quotients and over perfect rings -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.LineIntegration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integration over ℙ¹, compared cohomology theories, and moving kernel classes in (ℙ¹)^d

The file gives the geometric step of the duality for a zero locus in (ℙ¹)^d: a kernel class is moved
between points one coordinate at a time. In the first section, g is a functor from C to tests over
A, ℓ is invertible in A, and I is a family of ideals on the points of a functor X on tests. η
denotes the class `New.Variety.etaClass`; `M.HasLineFormula` (the projective line formula) says
that, for every S, each class from S over the points of ℙ¹ is a·1 + b·η for unique a, b restricted
from the base. The file then sets up the formal comparison of two cohomology theories on tests over
`A`, using integration over `ℙ¹`.

## Main definitions and results

* `New.Variety.IdealFamily.exists_move_kernel`: a class at the point t(q) is moved to t(q') by
  multiplying with the classes η(q_j) + η(q'_j).
* `New.Variety.TorsionCoeff.HasLineFormula.integrate`: integration `a + η b ↦ b` over `ℙ¹`, given
  `New.Variety.TorsionCoeff.HasLineFormula`.
* `New.Variety.ComparedTheory`, `New.Variety.ComparedTheory.IsFiniteLerayHirsch`: a theory with maps
  from the locally constant `ZMod ℓ` coefficients, and the property that these maps compute its
  cohomology from finite groups.
* `New.Variety.NaturalOp`: operations on cohomology, natural in the theory, with parameters in `ℙ¹`.
* `New.Variety.ComparedTheory.isClosedClass_isFiniteLerayHirsch`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_shortExact`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_isCohomEquiv`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_retract`: the property passes along short exact
  sequences, equivalences and retracts by operations.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_integrate_params`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_topPoints_of_surjective`: it passes to pairs in
  `(ℙ¹)^m`, by self-duality.

Notions from other files:
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.TorsionCoeff`: a functor F on C to abelian groups, killed by ℓ, with Zariski descent
  for the rings g(c). A `New.Variety.Theory` is one that also behaves well on closed loci.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.IdealFamily.topLocus`: the subfunctor of the one-point functor that is non-empty
  exactly where I_c is the unit ideal.

## Relation to the literature

Known; see `Lib.PadicComparison.Duality.GoodPairs` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Moving a kernel class between points of (ℙ¹)^d

`New.Variety.TotalH` N F is the total Ext group and `New.Variety.TotalH.comp` the Yoneda product.
`New.Variety.relFreeAb` U is ℤ[V]/ℤ[U] for U ⊆ V. `New.Variety.TorsionCoeff.etaAt` b is the product
with the class η = `New.Variety.etaClass` pulled back along b, as a class in Ext²(F, F).
-/

section MovingKernel

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH

variable {C : Type 1} [Category C] {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} {d : ℕ}

/-- For a section q of (P¹)^ι along g and i in ι, its i-th component, a section of P¹ along g. -/
def projLinePow.component {ι : Type} (q : (ringOf g ⋙ projLinePow ι).sections) (i : ι) :
    (projLineAlong g).sections :=
  ⟨fun c ↦ q.val c i, fun f ↦ congrFun (q.property f) i⟩

section AtSection

variable (Θ : Theory g)

namespace IdealFamily

variable {X : TestOver A ⥤ Type 1} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 (TestOver A))))
  (q : (g ⋙ X).sections)

/-- For a compatible family I of ideals on the elements of X, the subfunctor of X of points x in
X(c) at which I is the unit ideal. -/
def topPoints : Subfunctor X where
  obj c := {x : X.obj c | I.ideal (X.elementsMk c x) = ⊤}
  map f _ := I.topLocus.map ⟨f, rfl⟩ (a := ⟨⟩)

/-- The morphism ℤ[pt]/ℤ[O] → (ℤ[X]/ℤ[U])∘g induced by the section q, where U ⊆ X and O ⊆ pt
are the loci where I and its pull-back along q are the unit ideal. -/
def atSection : relFreeAb (I.whisker (sectionLift g q)).topLocus ⟶ g ⋙ relFreeAb I.topPoints :=
  relFreeAb.map (U := I.topPoints.whisker g) (sectionMap q) le_rfl

/-- The reduction modulo ℓ of `New.Variety.IdealFamily.atSection`: the morphism
(ℤ[pt]/ℤ[O])/ℓ → ((ℤ[X]/ℤ[U])∘g)/ℓ induced by the section q, where U ⊆ X and O ⊆ pt are the loci
where I and its pull-back along q are the unit ideal. -/
def atSectionMod :
    abCoker (ℓ • 𝟙 (relFreeAb (I.whisker (sectionLift g q)).topLocus)) ⟶
      abCoker (ℓ • 𝟙 (g ⋙ relFreeAb I.topPoints)) :=
  abCoker.desc (I.atSection q ≫ abCoker.π (ℓ • 𝟙 (g ⋙ relFreeAb I.topPoints)))
    (by simpa using I.atSection q ≫= shortExact_nsmul_abCoker.1)

end IdealFamily

end AtSection

namespace IdealFamily

variable {X : TestOver A ⥤ Type 1} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 (TestOver A))))

/-- Let every maximal ideal `m` of a ring `g(c)` be the kernel of `g(f)` for some `f : c ⟶ c'`
(`h_max`), and let the families `L` and `L'` of ideals agree at every object where the family `J` is
zero. Then, inside the locus where `L'` is the unit ideal, the locus where `L` or `J` is the unit
ideal is locally everything. -/
lemma isZariskiLocallyTop_preimage_topLocus_inf_sup
    (h_max : ∀ (c : C) (m : Ideal ((ringOf g).obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker ((ringOf g).map f).hom = m)
    {L L' J : IdealFamily (ringOf g)} (h_eq : ∀ c : C, J.ideal c = ⊥ → L.ideal c = L'.ideal c) :
    IsZariskiLocallyTop (ringOf g)
      ((L'.topLocus ⊓ (L.topLocus ⊔ J.topLocus)).preimage L'.topLocus.ι) := by
  intro c y m hm
  obtain ⟨c', f, hf⟩ : ∃ (c' : C) (f : c ⟶ c'), RingHom.ker ((ringOf g).map f).hom = m :=
    h_max c m hm
  -- a family is zero at `c'` exactly when its ideal at `c` lies in `m`
  have bot_iff (T : IdealFamily (ringOf g)) : T.ideal c' = ⊥ ↔ T.ideal c ≤ m := by
    rw [← T.map_eq f, ← hf, Ideal.map_eq_bot_iff_le_ker]
  have hL'_top : L'.ideal c = ⊤ := y.property
  -- if `L` and `J` both lay in `m`, then at `c'` the family `L'` would agree with `L` and be zero
  have h_not : ¬L.ideal c ≤ m ∨ ¬J.ideal c ≤ m := by
    refine not_and_or.1 fun ⟨hL_le, hJ_le⟩ ↦ hm.ne_top ?_
    have hL_eq : L.ideal c' = L'.ideal c' := h_eq c' ((bot_iff J).2 hJ_le)
    have hL'_bot : L'.ideal c' = ⊥ := by
      rw [← hL_eq]
      exact (bot_iff L).2 hL_le
    exact eq_top_mono ((bot_iff L').1 hL'_bot) hL'_top
  rcases h_not with hL | hJ
  · obtain ⟨a, ha, h_top⟩ := L.exists_notMem_eq_top hL
    exact ⟨a, ha, fun B f hf ↦ ⟨Subtype.prop _, .inl (h_top B f hf)⟩⟩
  · obtain ⟨a, ha, h_top⟩ := J.exists_notMem_eq_top hJ
    exact ⟨a, ha, fun B f hf ↦ ⟨Subtype.prop _, .inr (h_top B f hf)⟩⟩

end IdealFamily

end MovingKernel

/-!
## Integration over the line and compared cohomology theories

`New.Variety.lerayHirsch θ` is the map `w ↦ ∑ Φ (w i) · θ i` for an exact functor `Φ`, here a
restriction, where x · y = `New.Variety.TotalH.comp x y` is the Yoneda product (x followed by y).
-/

section IntegrationOverLine

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.Functor.Elements _root_.Finsupp
open _root_.Function hiding comp comp_id id_comp

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1}
  {C' D : Type _} [Category C] [Category C'] [Category D] {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {M : TorsionCoeff g} {S F : AbFunctor C} (φ : C' ⥤ C) (ψ : D ⥤ C')
  (x : TotalH S F)

/-! ### Integration over the projective line -/

lemma map_restrictAlong_restrictAlong :
    TotalH.map (restrictAlong ψ) (TotalH.map (restrictAlong φ) x) =
      TotalH.map (restrictAlong (ψ ⋙ φ)) x :=
  TotalH.map_map (restrictAlong φ) (restrictAlong ψ) x

/-- Restriction to the points of `X` passes through a product of classes `M.etaAt (b j)` factor by
factor. -/
lemma map_foldr_etaAt {X : C ⥤ Type 1} {J : Type*}
    (b : J → (freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g))) (l : List J)
      (y : TotalH S M.functor) :
    TotalH.map (restrictAlong (elementsProj X))
        (l.foldr (fun j : J ↦ comp.flip (M.etaAt (b j)).toTotalH) y) =
      l.foldr
        (fun j : J ↦ comp.flip (M.onElements.etaAt ((elementsProj X).whiskerLeft (b j))).toTotalH)
        (TotalH.map (restrictAlong (elementsProj X)) y) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (map_comp _).trans congr(comp $ih $(M.map_etaAt_onElements X (b j)))

variable (h : M.HasLineFormula) {φ} {M' : TorsionCoeff (φ ⋙ g)} (β : φ ⋙ M.functor ⟶ M'.functor)

-- Keeps definitional checks from unfolding the Ext groups.
seal CategoryTheory.Abelian.Ext in
/-- Restriction along `φ` followed by the product with a class `T` from `M.functor` restricted along
`φ` to `M'.functor` commutes with the two maps `x ↦ x · 1` and `x ↦ x · η` to the cohomology over
the points of the line. -/
lemma lineBasis_naturality (T : TotalH ((restrictAlong φ).obj M.functor) M'.functor) (i : Bool)
    (x : TotalH S M.functor) :
    mapThenComp (restrictAlong (elementsProj (projLineAlong (φ ⋙ g)))) (M'.lineBasis i).toTotalH
        (mapThenComp (restrictAlong φ) T x) =
      mapThenComp (F := elementsProj (projLineAlong g) ⋙ M.functor)
        (restrictAlong (precomp φ (projLineAlong g)))
        (TotalH.map (restrictAlong (elementsProj (φ ⋙ projLineAlong g))) T)
        (mapThenComp (restrictAlong (elementsProj (projLineAlong g))) (M.lineBasis i).toTotalH
          x) := by
  -- Both sides are products of three factors, and the two restrictions of `x` agree; it remains
  -- to commute the restriction of `T` with the member of the family.
  -- (erw: `mapThenComp` unfolds to these products only up to definitional equality)
  erw [map_comp_assoc, map_comp_assoc, map_restrictAlong_restrictAlong,
    map_restrictAlong_restrictAlong]
  cases i
  · -- `T` commutes with the class η by naturality of `TorsionCoeff.etaAt`.
    erw [M.onElements.etaAt_naturality (precomp φ _) M'.onElements, TorsionCoeff.lineBasis_false]
    rfl
  · -- the class `1` is the identity, so the products with it drop out
    erw [map_homClass, comp_id, pullbackAlong_id]
    rfl

namespace TorsionCoeff.HasLineFormula

/-- If the comparison `(φ, β)` has universal points along `u : Y' ⟶ φ ⋙ Y`, the projective line
formula holds for `M` at `ℤ[Y]` (each class from ℤ[Y] over the points of ℙ¹ is a·1 + b·η for unique
a, b from the base) if and only if it holds for `M'` at `ℤ[Y']`. -/
lemma bijective_iff_of_hasUniversalPoints {Y : C ⥤ Type 1} {Y' : C' ⥤ Type 1} {u : Y' ⟶ φ ⋙ Y}
    (hu : (Comparison.of φ β).HasUniversalPoints u) :
    IsLerayHirschBasis M.lineBasis (freeAb Y) ↔ IsLerayHirschBasis M'.lineBasis (freeAb Y') := by
  -- The two maps `lerayHirsch` form a commutative square with the comparison maps from `C` to `C'`,
  -- on the base (one for each member of the family) and on the points of the line; these are
  -- bijective by `hu`.
  refine Comparison.bijective_iff_of_comm_sq
    (lerayHirsch_naturality _ (.comp ..) (r' := .comp ..) fun i x ↦ ?_)
    (mapRange_bijective _ _ hu.isBijective.bijective_totalH)
    hu.on_elements.isBijective.bijective_totalH
  -- The square commutes on each member of the family by `lineBasis_naturality`.
  refine (mapThenComp_comp map_homClass).trans
    (congrArg _ ((lineBasis_naturality (homClass β) i x).trans ?_))
  rw [map_homClass]
  rfl

/-- The projective line formula passes to categories of elements: if it holds for `M`, it holds
for the restriction of `M` to the category of elements of any set-valued functor `X` on `C`. -/
protected lemma onElements (h : M.HasLineFormula) {X : C ⥤ Type 1} :
    (M.onElements (X := X)).HasLineFormula := by
  -- It suffices to treat the functors represented by points `c` of `X`; maps out of `c` are maps
  -- out of the object under it, so this case is an instance of `h`.
  exact isLerayHirschBasis_of_reprBy fun c ↦
    (bijective_iff_of_hasUniversalPoints _ (hasUniversalPoints_reprBy_elements c)).mp (h _)

/-- Integration over the projective line: given the projective line formula for M, the map
sending a class a + ηb over the points of P¹ to b. -/
def integrate :
    TotalH (elementsProj (projLineAlong g) ⋙ S) (elementsProj (projLineAlong g) ⋙ M.functor) →+
      TotalH S M.functor :=
  (applyAddHom false).comp
    (LinearEquiv.ofBijective (lerayHirsch M.lineBasis S) (h S)).symm.toAddMonoidHom

/-- If additive maps `f` on the base and `f'` over the points of the line are compatible with the
products with `1` and with `η`, they are compatible with integration over the line. -/
lemma integrate_naturality (hM' : M'.HasLineFormula) {T : AbFunctor C'}
    {f : TotalH S M.functor →+ TotalH T M'.functor}
    {f' : TotalH ((restrictAlong (elementsProj (projLineAlong g))).obj S)
        (elementsProj (projLineAlong g) ⋙ M.functor) →+
      TotalH ((restrictAlong (elementsProj (projLineAlong (φ ⋙ g)))).obj T)
        (elementsProj (projLineAlong (φ ⋙ g)) ⋙ M'.functor)}
    (h_fam : ∀ w : Bool →₀ TotalH S M.functor,
      lerayHirsch M'.lineBasis T (w.mapRange f f.map_zero) = f' (lerayHirsch M.lineBasis S w)) :
    ∀ x : TotalH (elementsProj (projLineAlong g) ⋙ S) (elementsProj (projLineAlong g) ⋙ M.functor),
      f (h.integrate x) = hM'.integrate (f' x) := by
  -- Every class is `lerayHirsch M.lineBasis S w` for a pair `w`, since `h S` is onto.
  have h_surj : Surjective (lerayHirsch M.lineBasis S) := Bijective.surjective (h S)
  refine h_surj.forall.mpr fun w ↦ ?_
  -- `f'` acts on such a class by applying `f` to both entries of `w`, and on either side
  -- `integrate` reads off the coefficient of η.
  rw [← h_fam w]
  simp [integrate]

/-- The integral over the line of `y · (η + ξ)`, with η here the class `M.cupClass` placed in degree
2 (η in `M.lineBasis`), is `y`, for `y` and `ξ` pulled back from the base. -/
lemma integrate_mul_cupClass (y : TotalH S M.functor) (ξ : TotalH M.functor M.functor) :
    h.integrate (S := S)
      (comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) y)
        (.of _ 2 M.cupClass +
          TotalH.map (restrictAlong (elementsProj (projLineAlong g))) ξ) :) = y := by
  -- Expand the product: `y · cupClass` is `lerayHirsch` of `y` placed at the index of `cupClass`,
  -- and the second term is restricted from the base, so it is `lerayHirsch` of a class placed at
  -- the index of `1`. (erw: `lineBasis` unfolds to `cupClass` and `1` only definitionally)
  erw [map_add, ← map_comp, ← lerayHirsch_single M.lineBasis false,
    ← (lerayHirsch_single M.lineBasis true _).trans comp_id]
  -- `integrate` reads off the coefficient of η: `y` for the first term, zero for the second.
  simp [integrate]

end TorsionCoeff.HasLineFormula

end IntegrationOverLine

section ComparedTheories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.Functor.Elements _root_.Finsupp
open _root_.Function hiding comp comp_id id_comp

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category C] {ℓ : ℕ} {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {N N' : AbFunctor (TestOver A)} {d : ℕ} {ι : Type*} [Fintype ι]

/-! ### Compared theories and natural operations -/

/-- Operations with d parameters: additive maps from total Ext(N∘g, Θ) to total Ext(N'∘g, Θ),
for every g, theory Θ with the projective line formula and section of (P¹)^d, commuting with
comparisons along functors. -/
structure NaturalOp (d : ℕ) (N N' : AbFunctor (TestOver A)) where
  /-- For a stage `t`, with theory `Θ = t.theory` along `g = t.toTestOver`, the projective line
  formula and the section `t.points` of `(ℙ¹)^d`, an additive map from the total cohomology of
  `g ⋙ N` to that of `g ⋙ N'`, coefficients in `Θ.functor`. -/
  app (t : LineStage A d) : TotalH (t.toTestOver ⋙ N) t.theory.functor →+ TotalH (t.toTestOver ⋙ N')
    t.theory.functor
  /-- The maps `app` commute with restriction along a functor `φ`, followed by the product with a
  class `b` from `φ ⋙ t.theory.functor` to `Θ.functor`. -/
  naturality :
      ∀ {C : Type 1} [Category C] (t : LineStage A d) (φ : C ⥤ t.Base)
        (Θ : Theory (φ ⋙ t.toTestOver))
          (l : Θ.HasLineFormula) (b : TotalH (φ ⋙ t.theory.functor) Θ.functor)
            (x : TotalH (t.toTestOver ⋙ N) t.theory.functor),
        mapThenComp (restrictAlong φ) b (app t x) =
          app ⟨Θ, l, φ.sectionsPrecomp t.points⟩ (mapThenComp (restrictAlong φ) b x)

/-- The restriction of t to the category of pairs (c, x) with x ∈ P¹(t.toTestOver(c)), with the
tautological point x placed before the d points of t. -/
def LineStage.consTautologicalPoint (t : LineStage A d) : LineStage A (d + 1) where
  theory := t.theory.onElements (X := projLineAlong t.toTestOver)
  line_formula := t.line_formula.onElements
  points :=
    ⟨fun x ↦ Fin.cons x.2 (t.points.1 ((elementsProj (projLineAlong t.toTestOver)).obj x)), fun f ↦
      funext (cases f.2 (congrFun (t.points.2
        ((elementsProj (projLineAlong t.toTestOver)).map f))))⟩

/-- Integrating out the first parameter of r: pull back to the points of P¹, apply r with the
tautological point as first parameter, and integrate over the line. -/
def NaturalOp.integrate (r : NaturalOp (d + 1) N N') : NaturalOp d N N' where
  app t :=
    t.line_formula.integrate.comp
      ((r.app t.consTautologicalPoint).comp
        (TotalH.map (restrictAlong (elementsProj (projLineAlong t.toTestOver)))))
  naturality t φ K l b x := by
    -- Integration, `r` and restriction to the line each commute with maps of theories.
    refine (t.line_formula.integrate_naturality _
        (lerayHirsch_naturality _ _ (lineBasis_naturality b)) _).trans (congrArg _ ?_)
    refine (r.naturality t.consTautologicalPoint (precomp ..) K.onElements ..).trans (congrArg _ ?_)
    -- This is `lineBasis_naturality` for the class `1`, which is the identity.
    exact (congrArg _ comp_id).symm.trans ((lineBasis_naturality b true x).symm.trans comp_id)

/-- If `K → I → P` is exact at `I`, with `f` any map and `g` additive, and `K` and `P` are finite,
then `I` is finite. -/
lemma finite_of_exact {K I P : Type*} [AddGroup I] [AddGroup P] {f : K → I} {g : I →+ P}
    (h : Exact f g) [Finite K] [Finite P] :
    Finite I := by
  -- The kernel of `g` lies in the finite image of `f`, and its range lies in `P`.
  refine g.finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
  exact (Set.finite_range f).subset fun x hx ↦ (h x).mp hx

end ComparedTheories

end New.Variety

end
end GRHReadable
end


