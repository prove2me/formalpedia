-- Prove2me | Definitions.hex_8f.hex_99.Def_GRHReadableT056
-- name    : GRHReadableT056
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:18:50.994234+00:00
-- url     : https://prove2.me/theorems/8f993dcb-a0a3-5695-a260-2af5a678696c
-- title:
--   Definitions bundle GRHReadableT056 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 62 declarations of that development: 22 definitions, 1 inductive type or structure, 7 instances and 32 theorems. The definitions and types are `GRHReadable.New.Variety.ConstIfCoincident`, `GRHReadable.New.Variety.Envelope`, `GRHReadable.New.Variety.HodgeTatePair`, `GRHReadable.New.Variety.HodgeTatePair.GenericRing`, `GRHReadable.New.Variety.HodgeTatePair.PairRing`, `GRHReadable.New.Variety.HodgeTatePair.PairRing.base`, `GRHReadable.New.Variety.HodgeTatePair.PairRing.sqZero`, `GRHReadable.New.Variety.HodgeTatePair.moduleMap`, `GRHReadable.New.Variety.HodgeTatePair.scalarCoeff`, `GRHReadable.New.Variety.HodgeTatePair.testMap`, `GRHReadable.New.Variety.HodgeTatePair.toTest`, `GRHReadable.New.Variety.PadicTest.Thickening`, `GRHReadable.New.Variety.PadicTest.mapThickening`, `GRHReadable.New.Variety.PadicTest.thetaGeneric`, `GRHReadable.New.Variety.PadicTest.thickeningProj`, `GRHReadable.New.Variety.PadicTest.uniqueLift`, `GRHReadable.New.Variety.crysPeriodCoeff`, `GRHReadable.New.Variety.genericCoeff`, `GRHReadable.New.Variety.instAlgebraPadicInt_solutions`, `GRHReadable.New.Variety.jetTangent`, `GRHReadable.New.Variety.preEnvelope`, `GRHReadable.New.Variety.thickeningOver`, `GRHReadable.New.Variety.thickeningOver.proj`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Etale.EllAdicCohomology`, `Lib.Cohomology.Hodge.FixedPointFormula`, `Lib.General.Algebra.PerfectAlgebras`, `Lib.PadicComparison.Completion`, `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.Crystalline.DividedPowerEnvelope`, `Lib.PadicComparison.HodgeTate.GenericFibre`, `Lib.PadicComparison.HodgeTate.Map`, `Lib.PadicComparison.Primitive.Periods`, `Lib.PadicComparison.ToricTower`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT035`, `GRHReadableT038` and `GRHReadableT040` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT070`, `GRHReadableT071`, `GRHReadableT072` and `GRHReadableT073`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_3a.hex_a5.Def_GRHReadableT038
import Definitions.hex_10.hex_d5.Def_GRHReadableT040

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Completion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.map_map_structureMap _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.structureMap _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Variety.CoeffAction end GRHReadable.New.Variety.CoeffAction
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Derived completeness, adic approximation of comparisons and completed base change

This file shows that comparison maps of cohomology are bijective, by reduction modulo a scalar and
successive approximation. `New.Variety.H N F n` is `Extⁿ(N, F)` in the category `AbFunctor C` of
functors `C ⥤ Ab`. `New.Variety.moduleCoeff Φ` is a module-valued functor `Φ` (`act a` is
multiplication by `a` on it, `push N q n` is the map on `Hⁿ` induced by `q`, and `a • x` on `Hⁿ` is
`push N (act a) n x`), read as such a functor of coefficients.

## Main definitions and results

* `New.Variety.IsDerivedComplete`: derived π-completeness, the bijectivity of `New.shiftDiff π` on
  sequences. It passes to powers `ι → X`, to retracts up to a power of π, to cohomology
  (`New.Variety.IsDerivedComplete.cohomology`) and, in finite rank, to base change
  (`New.Variety.IsDerivedComplete.baseChange`).
* `New.Variety.Comparison.IsBijective.of_mod`: a comparison of complete cohomology groups that is
  bijective modulo `a` is bijective.
* `New.Variety.IsCompletionBijective`, `New.Variety.moduleCompletionIso`: linear maps that are
  bijective on p-adic completions, and the p-adic completion of an algebra, as a module.
* `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`: `Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is
  bijective if `S ⊗ Θ → X` is so modulo p. The cohomology of `N` must commute with flat base change.
  `W` must be a discrete valuation ring with uniformiser p, and `S` must be flat over `W`. The lemma
  also needs completeness and no p-torsion of `W`, `S` and every value of `Θ` and `X`, and finite
  rank of `Hⁿ(N, Θ)` for each n where the kernel of the map on `Hⁿ` is p-divisible.

Notions from other files:
* `New.shiftDiff`: The operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in a module.
* `New.Variety.Comparison.IsBijective`: For a functor φ: C' → C, a map β: F∘φ → F' and α: N' → N∘φ,
  the map Ext^n(N, F) → Ext^n(N', F') is bijective for every n.
* `New.Variety.IsReductionMod`: The map f is surjective, and f(x) = 0 exactly when x is a multiple
  m·y of m.
* `New.Variety.HasFlatBaseChange`: a functor N to abelian groups has it if M ⊗_S Hⁿ(N, Φ) → Hⁿ(N, M
  ⊗_S Φ) is bijective for all n, all functors Φ to S-modules and all S-flat M.
* `New.Variety.Comparison.restrict`: The cohomological comparison datum along a functor φ: C' → C
  from an abelian-group-valued functor N to N∘φ, with identity coefficient map.

## Relation to the literature

Known result: Derived completeness for a principal ideal, covering Nakayama, finiteness and
completed base change. Only modules and Ext groups are treated, and completeness is defined as
bijectivity of x_n - a x_(n+1) on sequences. Base change is proved for modules of finite rank over a
discrete valuation ring, with bounded torsion shown by hand. Source: Stacks Project 091N, 091P,
0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L. Positselski,
Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.
-/

noncomputable section

section Completion

namespace New.Variety

open _root_.GRHReadable.New.Variety.CoeffAction _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ModuleCat _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.New.Variety.H _root_.GRHReadable.Finset _root_.Finset _root_.Fact

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S]
  {N G : AbFunctor C} {N' G' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S}
  {Φ' : C' ⥤ ModuleCat S} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶ G} {p : ℕ}
  {B : Type _} [CommRing B] [Algebra S B] {W : Type _} [CommRing W] {π : W}
  {X E Y F : Type*} [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]
  [AddCommGroup Y]

/-! ### Derived completeness -/

/-! ### Reduction modulo a scalar and the adic step -/

/-! ### p-adic completion of algebras and modules -/

open _root_.AdicCompletion _root_.GRHReadable.New.Adic _root_.Submodule.Quotient _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHReadable.New.Variety.Comparison _root_.LinearEquiv

/-- Completed base change. Let `W` be a discrete valuation ring with uniformiser `p`, `S` a flat
`W`-algebra, `Θ` a functor to `W`-algebras and `X` a functor to `S`-algebras. Assume that `W`,
`S`, every `Θ A` and every `X A` are `p`-torsion-free and `p`-complete, and that the cohomology
of `N` commutes with flat base change. Let `j : S ⊗ Θ ⟶ X` be bijective modulo `p`, and let
`Hⁿ(N, Θ)` have finite rank over `W` whenever the kernel of `Hⁿ(j)` is `p`-divisible. Then
`Hⁿ(j) : Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is bijective for all `n`. -/
lemma HasFlatBaseChange.isBijective_of_isReductionMod [ThePrime p]
    [IsDomain W] [IsDiscreteValuationRing W]
    [Module.Flat W S] {Θ : C ⥤ CommAlg W} {X : C ⥤ CommAlg S} (hN : HasFlatBaseChange N)
    (hW : IsCompleteTorsionFree W) (hS : IsCompleteTorsionFree S)
    (hΘ : ∀ A : C, IsCompleteTorsionFree (Θ.obj A)) (hp : Irreducible (p : W))
    (j : 𝟭 C ⋙ asModules Θ ⋙ tensorWith S S ⟶ asModules X)
    (h_rank : ∀ n : ℕ, IsSMulDivisible (pullₗ j (𝟙 N) n).ker (p : S) →
      Module.rank W (H N (moduleCoeff (asModules Θ)) n) < Cardinal.aleph0)
    (hX : ∀ A : C, IsCompleteTorsionFree (X.obj A))
    -- `j` is bijective mod `p`: it carries a reduction mod `p` back to a reduction mod `p`
    (hj : ∀ (A : C) {Y : Type} [AddCommGroup Y] (q : X.obj A →+ Y),
      IsReductionMod p q → IsReductionMod p (q ∘ j.app A)) :
    (ofModuleHom (𝟭 C) j).IsBijective (𝟙 N) := by
  -- Apply `Comparison.IsBijective.of_mod` with `a = p`. Both `S ⊗ Θ` and `X` are
  -- `p`-torsion-free, and both reduce mod `p` to the same functor, `X` mod `p`.
  let modp : ModuleCat S ⥤ ModuleCat S :=
    { obj M := ModuleCat.of S (QuotSMulTop (p : S) M)
      map f := ofHom (QuotSMulTop.map (p : S) f.hom) }
  let reduce : 𝟭 (ModuleCat S) ⟶ modp := { app _ := ↟(Submodule.mkQ _) }
  let q : asModules X ⟶ asModules X ⋙ modp := (asModules X).whiskerLeft reduce
  have isMod_q (A : C) : IsReductionMod p (q.app A).hom.toAddMonoidHom := by
    -- `q.app A` is the quotient map by `p`, and `p • x = (p : S) • x`
    refine ⟨Submodule.mkQ_surjective _, ?_⟩
    have h_exact_mkQ : Exact (fun x : X.obj A ↦ (p : S) • x) (q.app A).hom.toAddMonoidHom :=
      exact_lsmul_mkQ_smul_top (X.obj A) (p : S)
    simpa [← Nat.cast_smul_eq_nsmul S] using h_exact_mkQ
  have reg_ten (A : C) : IsSMulRegular (S ⊗[W] Θ.obj A) p := fun _ _ e ↦
    (hΘ A).isSMulRegular_natCast.lTensor S (mod_cast e)
  have h_exact_source : ModShortExact (p : S) (coeffMap (j ≫ q)) :=
    modShortExact_of_isSMulRegular_of_isReductionMod reg_ten fun A ↦ hj A _ (isMod_q A)
  have h_exact_target : ModShortExact (p : S) (coeffMap q) :=
    modShortExact_of_isSMulRegular_of_isReductionMod (fun A ↦ (hX A).regular) isMod_q
  -- mod `p` both sides are `X` mod `p` and the comparison is the identity
  refine .of_mod (q := coeffMap (j ≫ q)) (q' := coeffMap q) h_exact_source h_exact_target rfl
    (fun n h_div ↦ ?_) (.cohomology (fun A ↦ (hX A).isDerivedComplete) N)
    (IsCohomEquiv.of_isIso (𝟙 N)).bij
  -- The source is `S ⊗ Hⁿ(N, Θ)` by flat base change, and `Hⁿ(N, Θ)` is complete of finite rank.
  have h_ten : IsDerivedComplete (p : S) (S ⊗[W] H N (moduleCoeff (asModules Θ)) n) := by
    simpa using IsDerivedComplete.baseChange hp
      (.cohomology (fun A ↦ (hΘ A).isDerivedComplete) N n) hW.isDerivedComplete
      (mod_cast hS.isDerivedComplete) (h_rank n h_div)
  exact h_ten.congr (.ofBijective _ (hN W S S (asModules Θ) n))

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.EllAdicCohomology
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.map_map_structureMap _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.structureMap _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-! ### Comparison with finite coefficients -/

/-- If `Ext^n(N, 𝔽_ℓ)` is finite, then `Ext^n(N, ℤ_ℓ)` is a finitely generated `ℤ_ℓ`-module. -/
lemma finite_H_ellAdicCoeff {N : AbFunctor TestRing}
    (h_finite : Finite (H N (locConstCoeff ⟨ZMod ℓ⟩) n)) :
    Module.Finite ℤ_[ℓ] (H N ellAdicCoeff n) := by
  -- Write `H = Ext^n(N, ℤ_ℓ)` and `q` for its reduction modulo `ℓ`. Choose lifts (`invFun q`) of
  -- the classes in the image of `q`: they give a map `f` to `H` from the free module on the finite
  -- set `Ext^n(N, 𝔽_ℓ)` with `H = im f + ℓ H`, and completeness of both sides makes `f` onto.
  obtain ⟨c, h_exact, h_complete⟩ := exists_ellAdicCoeff_modShortExact (ℓ := ℓ)
  let q : H N ellAdicCoeff n →+ H N (locConstCoeff ⟨ZMod ℓ⟩) n := H.push N c n
  let b := basisFun ℤ_[ℓ] (H N (locConstCoeff ⟨ZMod ℓ⟩) n)
  let f : (H N (locConstCoeff ⟨ZMod ℓ⟩) n → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] H N ellAdicCoeff n :=
    b.constr ℕ (invFun q)
  have hZ : IsDerivedComplete (ℓ : ℤ_[ℓ]) ℤ_[ℓ] := .of_isAdicComplete <| by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  -- successive approximation: it is enough to write each `y` as an element of `im f` plus `ℓ • z`
  refine .of_surjective f ((h_complete N n).exists_apply_eq_of_approx hZ.pi f id fun y ↦ ?_)
  -- `y` and the chosen lift of `q y` have the same reduction, so they differ by a multiple of `ℓ`
  have h_push_zero : H.push N c n (y - invFun q (q y)) = 0 := by simp [q, invFun_eq]
  obtain ⟨z, hz⟩ := h_exact.exists_smul_eq_of_push_eq_zero (y - invFun q (q y)) h_push_zero
  have h_approx : y = f (b (q y)) + (ℓ : ℤ_[ℓ]) • z := by simp [f, hz]
  exact ⟨b (q y), z, h_approx⟩

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- Let `D` be étale over `C` with `p = 0` in `D`, and `f : D → E` a ring map with `C → E` étale.
If `s` is inverse to `f` up to the `p`-th power on both sides, then `f` is bijective. -/
lemma bijective_of_etale_of_inverse_up_to_pow [Etale C D] {E : Type} [CommRing E] (f : D →+* E)
    (hf : (f.comp (algebraMap C D)).Etale) (hp : (p : D) = 0) (s : E →+* D)
    (hsf : ∀ x : D, s (f x) = x ^ p) (hfs : ∀ x : E, f (s x) = x ^ p) : Bijective f := by
  -- `E` is étale and faithfully flat over `D`, so by descent it is enough to show
  -- `y ⊗ 1 = 1 ⊗ y` in `E ⊗[D] E` for every `y`.
  algebraize [f, f.comp (algebraMap C D)]
  have : Algebra.Etale D E := .of_restrictScalars C D E
  -- A prime `P` of `D` is the image of `P.comap s`, as `s (f x) = x ^ p`.
  have : Module.FaithfullyFlat D E := .of_comap_surjective fun P ↦ ⟨P.comap s, by
    ext
    simp [algebraMap_toAlgebra, hsf, P.isPrime.pow_mem_iff_mem, pos]⟩
  -- Frobenius of `E ⊗[D] E` factors through the multiplication map to `E` and `s`.
  have h_frob : frobPow (natCast_eq_zero_of_algebra hp (E ⊗[D] E)) 1 =
      (algebraMap D (E ⊗[D] E)).comp (s.comp (lmul' D).toRingHom) := by
    ext y <;> simp [← hfs, ← algebraMap_toAlgebra f, tmul_one_eq_one_tmul]
  -- The separability element `elem D E` multiplies to `1`, so its `p`-th power is `1`.
  have h_pow : elem D E ^ p = 1 := by
    calc elem D E ^ p = frobPow (natCast_eq_zero_of_algebra hp (E ⊗[D] E)) 1 (elem D E) := by simp
      _ = algebraMap D (E ⊗[D] E) (s (lmul' D (elem D E))) := RingHom.congr_fun h_frob _
      _ = 1 := by simp [lmul_elem, Algebra.TensorProduct.one_def]
  have h_unit : IsUnit (elem D E) := .of_pow_eq_one h_pow out
  refine ⟨FaithfulSMul.algebraMap_injective D E, fun y ↦ ?_⟩
  -- `elem D E` equalises `y ⊗ 1` and `1 ⊗ y`, and it is a unit.
  have h_eq : (y ⊗ₜ 1 : E ⊗[D] E) = 1 ⊗ₜ y := h_unit.mul_right_cancel (one_tmul_mul_elem y).symm
  exact (IsEffective.of_faithfullyFlat D E y).mp (sub_eq_zero.mpr h_eq :)

end EtalePerfect

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.FixedPointFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety.SqZeroExt end GRHReadable.New.Variety.SqZeroExt
namespace GRHReadable.Set end GRHReadable.Set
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

section IsolatedCoincidences

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.CommAlgCat _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.TrivSqZeroExt _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Variety.SqZeroExt _root_.CategoryTheory.NatTrans _root_.DualNumber _root_.Module _root_.Matrix.Module

variable {k E : Type} {d : ℕ} [Field k] {W X : CommAlg k ⥤ Type 1} [Field E] [Algebra E k]

/-- For two maps `u c : W ⟶ X`: if the `k[ε]`-valued point `x` of `W` is a coincidence of `u` and
`c`, then it is constant, that is, the image of its base point under `k → k[ε]`. -/
abbrev ConstIfCoincident (u c : W ⟶ X) (x : W.obj (CommAlgCat.of k k[ε])) : Prop :=
  c.app (CommAlgCat.of k k[ε]) x = u.app (CommAlgCat.of k k[ε]) x →
    x = W.map (SqZeroExt.fst ≫ structureMap) x

/-- The tangent vector of a jet `v`, a point of `W` with values in `k ⊕ T*`, in the direction
`φ ∈ T`: the image of `v` under the map `k ⊕ T* → k[ε]` given by evaluation at `φ`. -/
abbrev jetTangent {T : FGModuleCat k} (v : W.obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (φ : T) : W.obj (CommAlgCat.of k k[ε]) :=
  W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T φ))) v

end IsolatedCoincidences

/-!
## Local terms of the diagonal class at simple coincidences

The pull-back of the diagonal class along the twisted graph `scaledGraph t u c` is a sum of point
classes over the coincidences of `u` and `c`. Near one coincidence the computation is the
transformation law `New.Variety.symbolClass_transformation` for Grothendieck symbols.
-/

end New.Variety

/-!
## The product of a point class with a point class of a curve

`New.Variety.IsPointSum.cup_pointClass`: in Hodge cohomology (`New.Variety.HodgeH`) the external
product (`New.Variety.cup`) of the classes `New.Variety.pointClass` of a point of `X` and a point of
a curve `Y` is the class of the product point. On a product chart this is
`New.Variety.symbolClass_succ`, the product rule for the symbols `[dT / T]`; excision carries it to
`X × Y`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.ToricTower
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.IsCell end GRHReadable.New.Variety.IsCell
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
namespace GRHReadable.New.Variety.TimesBNat end GRHReadable.New.Variety.TimesBNat
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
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

section WangSequence

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.FreeAbelianGroup _root_.AddCommGrpCat

namespace New.Variety

variable (C : Type 1) {C' : Type 1} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'}
  {U : C ⥤ Type 1}

open _root_.GRHReadable.New.Variety.TimesBNat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.freeAb _root_.CategoryTheory.ShortComplex _root_.GRHReadable.New.Variety.LongExactSeq _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.AddChar _root_.AddChar

variable {C} (Y : TimesBNat C ⥤ Type 1)

/-! ### Criteria for a bijection on cohomology -/

/-- Let `Y` be a set-valued functor on `C × Bℕ`, let `ψ : C ⥤ C'`, `A : C` and `E : C'`, and let
`F'` be an abelian-group-valued functor on `C'`. Let `e` identify the restriction of `Y` to `C` with
`Hom(E, ψ −)`, let `q : Y → Hom(A, −)` be induced by `i : ψ A → E` (`hq_eq_comp`), and let the
generator of ℕ act on `Y` by `g : E → E` (`h_shift_square`: through `e` it is `reprMap g`,
precomposition with `g` on `reprBy E = Hom(E, −)`). Suppose that restriction along `ψ` is bijective
on the cohomology of `Hom(E, −)` with coefficients `F'` (`New.Variety.IsAcyclicAt`), and that
`F'(i)` and `F'(g)` satisfy `New.Variety.KoszulExact`: `F'(i)` is injective, every fixed point of
`F'(g)` lies in the image of `F'(i)`, and `z ↦ F'(g) z − z` is onto. Then `q` is a line: for every
`n`, the map `Hⁿ(Hom(A, −), F' ∘ ψ) → Hⁿ(Y, F' ∘ ψ)` is bijective. -/
lemma IsLine.of_acyclic {Y : TimesBNat C ⥤ Type 1} {ψ : C ⥤ C'} {A : C} {E : C'}
    {q : Y ⟶ TimesBNat.fst C ⋙ reprBy A} (e : ψ ⋙ reprBy E ≅ incl C ⋙ Y) (hψ : IsAcyclicAt ψ F' E)
    (i : ψ.obj A ⟶ E) (g : E ⟶ E)
    (hq_eq_comp : ∀ (D : C) (f : (ψ ⋙ reprBy E).obj D),
      ψ.map (q ((incl C).obj D) (e.hom D f)).down = i ≫ f.down)
    (h_shift_square : CommSq (ψ.whiskerLeft (reprMap g)) e.hom e.hom (shiftEnd Y 1).asHom)
    (h_koszul : KoszulExact (F'.map i) (F'.map g)) :
    IsLine (ψ ⋙ F') q := by
  -- Use the Wang sequence `0 → S.X₁ → S.X₂ → freeAb.obj Y → 0` (`wangComplex`). Its first two terms
  -- have cohomology `F'.obj E` in degree `0` only, and `S.f` acts there as `F'.map g - 1`; so
  -- `h_koszul` gives the cohomology of `Y`.
  let S : ShortComplex (TimesBNat C ⥤ AddCommGrpCat.{1}) := wangComplex Y
  have hS : S.ShortExact := shortExact_wangComplex Y
  -- `r z` is the section `(x, k) ↦ F'(e⁻¹ x) z` on `S.X₂` (`r_app`). By `isBijective_reprBy_iff`, a
  -- comparison from `reprBy E` is bijective iff this map is and the higher cohomology vanishes.
  let u : (TimesBNat.fst C ⋙ incl C ⋙ Y) ⊗ natWithShift ⟶ TimesBNat.fst C ⋙ ψ ⋙ reprBy E :=
    SemiCartesianMonoidalCategory.fst _ natWithShift ≫ (TimesBNat.fst C).whiskerLeft e.inv
  let r : F'.obj E →+ (S.X₂ ⟶ TimesBNat.fst C ⋙ ψ ⋙ F') :=
    homOfValue (.restrict (TimesBNat.fst C ⋙ ψ) F') u
  -- Restriction along `ψ` composed with the projection from `Y × ℕ`, which `e` makes bijective.
  have h_restrict : (Comparison.restrict (TimesBNat.fst C ⋙ ψ) F').IsBijective
      (freeAbMap (Y := reprBy E) u) := by
    refine (hψ.precomp_of_bijective _ rfl fun D ↦ (e.app D).toEquiv.symm.bijective).trans
      isLine_fst ?_
    exact freeAb.hom_ext fun _ _ ↦ rfl
  obtain ⟨hr_bij, h_high⟩ :
      Bijective r ∧ ∀ n : ℕ, Subsingleton (H S.X₂ (TimesBNat.fst C ⋙ ψ ⋙ F') (n + 1)) :=
    isBijective_reprBy_iff.mp h_restrict
  have r_app (D : TimesBNat C) (x : (incl C ⋙ Y).obj D.1) (k : natWithShift.obj D) (z : F'.obj E) :
      (r z).app D (.of (x, k)) = F'.map (e.inv.app D.1 x).down z := homOfValue_app ..
  -- Under `r`, the map `S.f` acts as `F'.map g - 1` and pull-back from `reprBy A` as `F'.map i`.
  have hf (z : F'.obj E) : S.f ≫ r z = r (F'.map g z - z) := by
    refine hom_ext fun D ⟨x, k⟩ ↦ ?_
    -- the square `h_shift_square` at `x`: `e⁻¹ (t x) = g ≫ e⁻¹ x`, with `t = shiftEnd Y 1`
    have h_square :
        (e.inv.app D.1 ((shiftEnd Y 1).asHom.app D.1 x)).down = g ≫ (e.inv.app D.1 x).down :=
      congrArg (fun α ↦ (α.app D.1 x).down) h_shift_square.vert_inv.w
    calc (S.f ≫ r z).app D (.of (x, k))
        = (r z).app D (.of ((shiftEnd Y 1).asHom.app D.1 x, k)) -
            (r z).app D (.of (x, k.map .succ)) :=
          map_sub ((r z).app D).hom _ _
      _ = (r (F'.map g z - z)).app D (.of (x, k)) := by
          rw [r_app, r_app, r_app D x (k.map .succ), h_square, map_sub, F'.map_comp_apply]
  have hq (y : (ψ ⋙ F').obj A) : S.g ≫ homOfValue (.restrict _ (ψ ⋙ F')) q y = r (F'.map i y) := by
    refine hom_ext fun D ⟨x, k⟩ ↦ (homOfValue_app (c := .restrict ..) q y D _).trans ?_
    -- Move `γ^k` across `q` (naturality; `ℕ` acts trivially on `reprBy A`), then use `hq_eq_comp`
    -- at `e⁻¹ x`. `erw`: `Hom.hom` and `ConcreteCategory.hom` agree only up to instances.
    erw [q.naturality_apply, r_app, ← F'.map_comp_apply, ← hq_eq_comp]
    simp
  obtain ⟨h_inj, h_ker, h_surj⟩ : Injective (F'.map i) ∧
      fixedPoints (F'.map g) ⊆ Set.range (F'.map i) ∧
      Surjective fun z : F'.obj E ↦ F'.map g z - z := h_koszul
  refine isBijective_reprBy_iff.mpr ⟨⟨fun y y' hy ↦ ?_, fun φ ↦ ?_⟩, fun n ↦ ?_⟩
  · -- Injective: pulled back along `S.g`, the section of `y` is `r (F'.map i y)`.
    exact h_inj (hr_bij.injective (by rw [← hq, ← hq, hy]))
  · -- A section `φ` on `Y` pulls back to some `r z` that `S.f` kills, so `z` is fixed by `g`.
    obtain ⟨z, hz⟩ : ∃ z : F'.obj E, r z = S.g ≫ φ := hr_bij.surjective (S.g ≫ φ)
    have hz_fixed : F'.map g z - z = 0 :=
      hr_bij.injective (by rw [← hf, hz, S.zero_assoc, Limits.zero_comp, map_zero])
    obtain ⟨y, rfl⟩ : z ∈ Set.range (F'.map i) := h_ker (sub_eq_zero.mp hz_fixed)
    exact ⟨y, hS.epi_g.left_cancellation _ _ ((hq y).trans hz)⟩
  · -- `S.f` is onto on cohomology in all degrees, so that of `Y` embeds in that of `S.X₂`.
    have hf_surj : ∀ m : ℕ, Surjective (H.map (TimesBNat.fst C ⋙ ψ ⋙ F') S.f m)
      | 0, x => by
        -- a class of degree `0` is some `r (F'.map g z - z)`, the image of `r z`
        obtain ⟨φ, rfl⟩ : ∃ φ, mk₀ φ = x := (mk₀_bijective ..).surjective x
        obtain ⟨z, rfl⟩ : ∃ z : F'.obj E, r (F'.map g z - z) = φ := hr_bij.surjective.comp h_surj φ
        exact ⟨mk₀ (r z), (mk₀_comp_mk₀ _ _).trans (congrArg mk₀ (hf z))⟩
      | m + 1, x => ⟨0, (h_high m).elim _ x⟩
    have hg_inj : Injective (H.map (TimesBNat.fst C ⋙ ψ ⋙ F') S.g (n + 1)) :=
      (contravariant hS _).f_injective_of_g_surjective fun m _ ↦ hf_surj m
    exact ⟨fun _ _ ↦ hg_inj ((h_high n).elim _ _)⟩

end New.Variety

end WangSequence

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
/-- A sequence `f` with a positive period `n` is periodic in the sense of `New.Variety.periodicSeq`:
for `m ≥ n` the number `m !` is a multiple of `n`, hence a period. -/
lemma periodicSeq.mem_of_periodic {f : ℕ → R} (n : ℕ) (hn_pos : 0 < n) (h_periodic : Periodic f n) :
    f ∈ periodicSeq R := by
  filter_upwards [mem_atTop n] with m hm
  simpa [Nat.div_mul_cancel (dvd_factorial hn_pos hm)] using h_periodic.nsmul (m ! / n)

omit [ThePrime p] [Algebra OFlat R] in
/-- If `R` is perfect of characteristic `p`, so is the ring of periodic sequences over `R`:
Frobenius acts termwise, and a sequence is periodic exactly when its termwise image is. -/
lemma periodicSeq.perfectRing [ExpChar R p] [PerfectRing R p] : PerfectRing (periodicSeq R) p where
  bijective_frobenius := by
    let e : (ℕ → R) ≃ (ℕ → R) := (Equiv.refl ℕ).arrowCongr (frobeniusEquiv R p).toEquiv
    have h_mem (f : ℕ → R) : f ∈ periodicSeq R ↔ e f ∈ periodicSeq R := by
      -- without `-RingEquiv.toEquiv_eq_coe` simp unfolds the equivalence to `frobenius`
      simp [periodicSeq, e, -RingEquiv.toEquiv_eq_coe]
    exact (e.subtypeEquiv h_mem).bijective

/-- Every ring map `g` from `O_C` to a cell `T` (`New.Variety.IsCell`: a `p`-adically complete,
absolutely integrally closed valuation domain in which `p ≠ 0`) is injective. -/
lemma injective_of_isCell {T : Type} [CommRing T] [IsCell p T] (g : OC →+* T) :
    Function.Injective g := by
  -- a nonzero element of `OC` divides a power of `p`, which is nonzero in the cell
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ by_contra fun h_ne ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a ∣ p ^ n :=
    OC.exists_dvd_pow (Fact.out : ¬IsUnit (p : OC)) h_ne
  have h_dvd : g a ∣ (p : T) ^ n := by simpa using map_dvd g hn
  rw [ha, zero_dvd_iff] at h_dvd
  exact pow_ne_zero n p_ne_zero h_dvd

/-- Let `v` be a unit of the ring of the test `c`, and `ζ` the character `a ↦ (ε ^ a)^♯` of `ℚ≥0`
in that ring. There are a root system `r` of `v` (a character of `ℚ≥0` with `r 1 = v`) and periodic
sequences `x n` over the tilt of `c` whose untilts are `k ↦ ζ n ^ k * r n`. -/
lemma PadicTest.exists_rootSystem_periodicSeq (c : PadicTest) {v : c.ProdRing}
    (hv : IsUnit v) :
    ∃ (r : Multiplicative ℚ≥0 →* c.ProdRing) (x : Multiplicative ℚ≥0 → periodicSeq c.TiltRing),
      r (ofAdd 1) = v ∧ ∀ (n : Multiplicative ℚ≥0) (k : ℕ),
        ((x n).val k).untilt =
          (c.structureMap.toMonoidHom.comp (untilt.comp epsPowNNRat)) n ^ k * r n := by
  have h_untilt_surj : ∀ y : c.ProdRing, ∃ b : c.TiltRing, b.untilt = y :=
    untilt_surjective_of_isAbsIntegrallyClosed (R := c.ProdRing) (p := p)
  choose σ hσ using h_untilt_surj
  -- The ring of `c` is absolutely integrally closed, so `v` has a compatible system `s` of roots;
  -- `r` is its restriction to `ℚ≥0`.
  obtain ⟨s, hs⟩ : ∃ s : ℚ →+ _root_.Additive c.ProdRingˣ, s 1 = hv.unit :=
    exists_compatible_roots _
  let r : Multiplicative ℚ≥0 →* c.ProdRing :=
    (Units.coeHom _).comp (s.comp coeHom.toAddMonoidHom).toMultiplicativeLeft
  have h_r_one : r (ofAdd 1) = v := by
    have h_r : r (ofAdd 1) = ((Additive.toMul hv.unit : c.ProdRingˣ) : c.ProdRing) := by
      simp [r, hs]
    exact h_r.trans hv.unit_spec
  -- `ζ n` is a root of unity of order dividing the denominator of `n`, a period of `x n`.
  let ζ : Multiplicative ℚ≥0 →* c.ProdRing :=
    c.structureMap.toMonoidHom.comp (untilt.comp epsPowNNRat)
  have hζ (n : Multiplicative ℚ≥0) : ζ n ^ n.toAdd.den = 1 := by
    -- `(ε ^ n)^♯` is a primitive root of unity of order the denominator of `n`
    have h_root : c.structureMap ((epsPow (ofAdd (n.toAdd : ℚ))).untilt ^ (n.toAdd : ℚ).den) =
        c.structureMap 1 :=
      congrArg c.structureMap (isPrimitiveRoot_untilt_epsPow (ofAdd (n.toAdd : ℚ))).pow_eq_one
    simpa [ζ, NNRat.den_coe] using h_root
  have h_periodic (n : Multiplicative ℚ≥0) : Periodic (fun k ↦ σ ((ζ ^ k * r) n)) n.toAdd.den := by
    simp [pow_add, hζ]
  let x (n : Multiplicative ℚ≥0) : periodicSeq c.TiltRing :=
    ⟨fun k ↦ σ ((ζ ^ k * r) n), mem_of_periodic n.toAdd.den n.toAdd.den_pos (h_periodic n)⟩
  exact ⟨r, x, h_r_one, fun n k ↦ hσ _⟩

end KummerTorsor

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.DividedPowerEnvelope
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Divided power envelopes, lifts modulo divided powers, and one divided power variable

For a prime `p` (fixed by the class `New.ThePrime p`) and a `p`-torsion-free, `p`-adically
complete ring `S` (`New.Variety.IsCompleteTorsionFree`), `New.Variety.pdIdeal S` is the ideal of the
`x` with `n ! ∣ x ^ n` for all `n`. The file proves lifting results along `S → S ⧸ pdIdeal S`. It
then constructs the divided power envelope of a subset `J` of `T` and proves its universal property.
Finally it treats one divided power variable `z = t - v`.

## Main definitions and results

* `New.Variety.IsCompleteTorsionFree.monoidHom_lift_bijective`,
  `New.Variety.IsCompleteTorsionFree.existsUnique_witt_lift`: multiplicative maps from a perfect
  monoid, and ring maps from a perfect ring via its Witt vectors, lift uniquely from `S ⧸ pdIdeal S`
  to `S`.
* `New.Variety.IsCompletionBijective.comp_bijective`: maps to a `p`-complete ring extend uniquely
  along a map that is bijective modulo every power of `p` (`New.Variety.IsCompletionBijective`).
* `New.Variety.preEnvelope`, `New.Variety.Envelope`: adjoin the `x ^ n / n !`, `x ∈ J`, inside
  `T ⊗ ℚ`, then complete; `New.Variety.Envelope.existsUnique_lift` is the universal property.
* `New.Variety.exists_preEnvelope_basis`: if `T` has the `B`-basis `u a * v ^ n`, the uncompleted
  envelope of `z = t - v` has the basis `u a * z ^ n / n !`.
* `New.Variety.koszulExact_pd_line`: take an endomorphism `γ` that scales the unit `v` by `1 + q`
  with `p ^ 3 ∣ q`. It must also scale each `u a` with `a ≠ 0` by `1 + η` with `p * η ∣ q`, and
  `u 0 = 1`. Then the sequence `0 → B → E → E → 0` given by `γ - 1` is exact after a base change
  that inverts `q`. The proof uses a shift `S` of the basis such that `(γ - 1) S` is `q * v` times
  `1 - p W` for an endomorphism `W`.

Notions from other files:
* `New.Variety.CrysTest`: the category of `p`-torsion-free, `p`-adically complete `S`-algebras
  (`New.Variety.IsCompleteTorsionFree`); an object `E` is read as its underlying ring.
* `New.Variety.KoszulExact`: for a map `i` and an endomorphism `g`, the map `i` is injective, every
  fixed point of `g` lies in the image of `i`, and `z ↦ g z - z` is onto.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap` for sources.
-/

noncomputable section

/-! ## Lifts modulo divided powers and the divided power envelope -/

section DividedPowerEnvelope

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Perfection _root_.WittVector _root_.IsScalarTower _root_.nonZeroDivisors _root_.AlgHom _root_.DFunLike

namespace New.Variety

variable {p : ℕ} [hp : ThePrime p] {S : Type}
  {T : Type _} [CommRing S] [CommRing T] [Algebra S T] {x : T}
  {M : Type*} [CommMonoid M] [PerfectRing M p] (E : CrysTest S)

/-! ### Lifting modulo the divided power ideal -/

/-- If `S` is `p`-torsion-free and `p`-complete, the quotient map `S → S ⧸ pdIdeal S` is a local
homomorphism: an element whose class is a unit is a unit. -/
lemma IsCompleteTorsionFree.isLocalHom_pdQuotientMk (h : IsCompleteTorsionFree S) :
    IsLocalHom (pdQuotientMk S) := by
  -- If `x ∈ pdIdeal S` then `p ∣ p ! ∣ x ^ p`, so `x ^ p` lies in the Jacobson radical, which is a
  -- radical ideal.
  refine isLocalHom_of_le_jacobson_bot _ fun x hx ↦
    isRadical_jacobson _ ⟨p, h.complete.le_jacobson_bot _ ?_⟩
  grw [mem_span_singleton, ← hx p, ← dvd_factorial Fin.pos' le_rfl]

omit [ThePrime p] in
/-- If a map κ: C → W of S-algebras is bijective modulo every power of p and the S-algebra X is
p-adically complete, then composition with κ is a bijection Hom(W, X) → Hom(C, X). -/
lemma IsCompletionBijective.comp_bijective {C W X : CommAlg S} (κ : C ⟶ W)
    (hκ : IsCompletionBijective p κ.hom.toLinearMap) (hX : IsAdicComplete (span {(p : X)}) X) :
    Bijective (fun g : W ⟶ X ↦ κ ≫ g : (W ⟶ X) → (C ⟶ X)) := by
  -- Linear maps extend uniquely (`IsCompletionBijective.linearMap_comp_bijective`); uniqueness
  -- makes the extension multiplicative.
  have hX_base : IsAdicComplete (span {(p : S)}) X := isAdicComplete_over_base (S := S) hX
  obtain ⟨h_inj, h_surj⟩ := hκ.linearMap_comp_bijective (Y := X)
  refine ⟨fun f g hfg ↦ hom_ext (AlgHom.toLinearMap_injective (h_inj ?_)), fun f ↦ ?_⟩
  · exact congrArg (fun u : C ⟶ X ↦ u.hom.toLinearMap) hfg
  obtain ⟨G, hG⟩ := h_surj f.hom.toLinearMap
  have hGκ (t : C) : G (κ t) = f t := LinearMap.congr_fun hG t
  -- `y ↦ G (x * y)` and `y ↦ G x * G y` are linear, so agree if they do on the image of `κ`.
  have h_mul_of_image (x : W) (hx : ∀ t : C, G (x * κ t) = G x * G (κ t)) (y : W) :
      G (x * y) = G x * G y :=
    have h_lin : G ∘ₗ .mulLeft S x = .mulLeft S (G x) ∘ₗ G := h_inj (LinearMap.ext hx)
    LinearMap.congr_fun h_lin y
  -- Use this twice: first for a left factor in the image of `κ`, then for any left factor.
  have h_image (t u : C) : G (κ t * κ u) = G (κ t) * G (κ u) := by simp only [← map_mul, hGκ]
  have hG_mul_left (t : C) : ∀ y : W, G (κ t * y) = G (κ t) * G y :=
    h_mul_of_image (κ t) (h_image t)
  have h_right (x : W) (t : C) : G (x * κ t) = G x * G (κ t) := by
    rw [mul_comm, hG_mul_left, mul_comm]
  have hG_mul (x y : W) : G (x * y) = G x * G y := h_mul_of_image x (h_right x) y
  have hG_one : G 1 = 1 := by simpa using hGκ 1
  exact ⟨ofHom (.ofLinearMap G hG_one hG_mul), hom_ext (AlgHom.ext hGκ)⟩

/-- A `p`-torsion-free `p`-complete algebra has no additive torsion: `n` divides `p ^ n` there. -/
instance instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree : HasUniqueDiv E where
  nsmul_right_injective n hn x y hxy := by
    -- `n ∣ n ! ∣ p ^ n`, and `p ^ n` can be cancelled.
    obtain ⟨c, hc⟩ : (n ! : E) ∣ p ^ n := E.property.p_mem_pdIdeal n
    have h_fact : ((n * (n - 1) ! : ℕ) : E) = (n ! : E) :=
      congrArg (Nat.cast : ℕ → E) (mul_factorial_pred hn)
    refine E.property.regular.pow n ?_
    grind

/-- In a `p`-torsion-free `p`-complete algebra `E`, `p` vanishes modulo `pdIdeal E`. -/
lemma CrysTest.p_eq_zero_mod_pdIdeal : (p : E ⧸ pdIdeal E) = 0 :=
  eq_zero_iff_mem.mpr E.property.p_mem_pdIdeal

variable (S) (J : Set T)

/-! ### The divided power envelope -/

/-- For a subset J of T, the T-subalgebra of T ⊗_ℤ ℚ generated by the divided powers x^n/n! with
x in J and n ≥ 0. -/
def preEnvelope : Subalgebra T (T ⊗[ℤ] ℚ) := adjoin T {(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (x ∈ J) (n : ℕ)}

/-- The divided power envelope of T along J: the p-adic completion of `New.Variety.preEnvelope`, as
a p-torsion-free p-complete S-algebra. -/
abbrev Envelope : CrysTest S where
  obj := CommAlgCat.of S (PrincipalCompletion (preEnvelope J) p)
  property := isCompleteTorsionFree_completion fun x y hxy ↦ by
    -- `preEnvelope J` has no `p`-torsion because `p` is a unit of `T ⊗ ℚ`.
    have h_unit : IsUnit (includeRight (p : ℚ) : T ⊗[ℤ] ℚ) :=
      (isUnit_of_invertible _).map includeRight
    exact Subtype.ext (h_unit.mul_left_cancel (by simpa using congrArg Subtype.val hxy))

/-- Universal property of the envelope: an S-algebra map h from T to a p-torsion-free p-complete
S-algebra B that sends J into the elements with divided powers factors uniquely through the
canonical map from T to the envelope of J. -/
lemma Envelope.existsUnique_lift {B : CrysTest S} (h : T →ₐ[S] B.obj)
    (hJ : ∀ x ∈ J, h x ∈ pdIdeal B.obj) :
    ∃! g : Envelope S J ⟶ B, g.hom.hom.comp (toAlgHom S T (Envelope S J).obj) = h := by
  let algebra_T_B : Algebra T B.obj := h.toRingHom.toAlgebra
  -- In `B ⊗ ℚ` the generators `x ^ n / n!` of `preEnvelope J` land in `B`, as `n! ∣ h x ^ n`.
  have h_range : preEnvelope J ≤ .comap (rTensor ℚ (ofId T B.obj)) includeLeft.range := by
    refine adjoin_le fun y ⟨x, hx, n, hy⟩ ↦ (hJ x hx n).imp fun c hc ↦ ?_
    -- `h x ^ n ⊗ (n!)⁻¹ = (n! • c) ⊗ (n!)⁻¹ = c ⊗ (n! • (n!)⁻¹) = c ⊗ 1`
    have h_tmul : (n ! • c) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ = c ⊗ₜ[ℤ] (n ! • (n ! : ℚ)⁻¹) := smul_tmul n ! c _
    have h_alg : algebraMap T B.obj x = h x := rfl
    simpa [← hy, ← hc, factorial_ne_zero, h_alg] using h_tmul.symm
  -- `B` is torsion-free, so it is isomorphic to its image in `B ⊗ ℚ`; as `preEnvelope J` maps
  -- into that image, we get a map `F : preEnvelope J → B`.
  let e_B : B.obj ≃ₐ[T] (includeLeft : B.obj →ₐ[T] B.obj ⊗[ℤ] ℚ).range :=
    AlgEquiv.ofInjective _ (includeLeft_injective Int.cast_injective)
  let F_range : preEnvelope J →ₐ[T] (includeLeft : B.obj →ₐ[T] B.obj ⊗[ℤ] ℚ).range :=
    ((rTensor ℚ (ofId T B.obj)).comp (preEnvelope J).val).codRestrict _ fun x ↦ h_range x.property
  let F : preEnvelope J →ₐ[T] B.obj := e_B.symm.toAlgHom.comp F_range
  -- `F` extends uniquely to the completion, since `B` is `p`-complete: `hG` says that `G` extends
  -- `F`, and `h_uniq` that every extension is `G`.
  obtain ⟨G, hG, h_uniq⟩ :=
    (isCompletionBijective_completion.comp_bijective (ofHom _) B.property.complete).existsUnique
      (ofHom (F.restrictScalars S))
  refine ⟨⟨G⟩, AlgHom.ext fun t ↦ ?_, ?_⟩
  · -- `G` restricts to `F`, which is a `T`-algebra map
    have hG_apply : ∀ y : preEnvelope J,
        G (algebraMap (preEnvelope J) (Envelope S J).obj y) = F y := ConcreteCategory.congr_hom hG
    exact (hG_apply (algebraMap T (preEnvelope J) t)).trans (F.commutes t)
  · -- Uniqueness: `G'` restricts to `F` as well, since a nonzero integer multiple of any element
    -- of `preEnvelope J` comes from `T` and `B` is torsion-free.
    rintro ⟨G'⟩ hG'
    refine congrArg _ (h_uniq G' (hom_ext (AlgHom.ext fun x ↦ ?_)))
    obtain ⟨⟨t, n⟩, hx⟩ := IsLocalizedModule.surj ℤ⁰ (toAlgHom ℤ T (T ⊗[ℤ] ℚ)).toLinearMap x.val
    have hx' : (n : ℤ) • x = ofId T _ t := Subtype.ext hx
    refine zsmul_right_injective (coe_ne_zero n) ?_
    have hG'_t : G' (algebraMap T (Envelope S J).obj t) = h t := DFunLike.congr_fun hG' t
    simp only [← AlgHom.map_smul_of_tower, hx']
    -- `using!` unfolds the algebra maps of the envelope.
    simpa using! hG'_t

/-- For a subset J of the S-algebra T and x in J, the image of x in the envelope E of T along J
lies in the ideal 𝔡(E) = `New.Variety.pdIdeal` E: n! divides its n-th power for every n. -/
lemma Envelope.algebraMap_mem_pdIdeal (hx : x ∈ J) :
    algebraMap T (Envelope S J) x ∈ pdIdeal (Envelope S J) := by
  -- Already in `preEnvelope J` the factorial `n!` divides `x ^ n`: the quotient is a generator.
  refine pdIdeal_le_comap (algebraMap (preEnvelope J) _) fun n ↦ ?_
  refine ⟨⟨(x ^ n) ⊗ₜ (n ! : ℚ)⁻¹, subset_adjoin ⟨x, hx, n, rfl⟩⟩, ?_⟩
  ext
  simp [natCast_def', factorial_ne_zero]

end New.Variety

end DividedPowerEnvelope

/-! ## A basis of the envelope of one element and exactness of γ − 1 -/

section DividedPowerLine

open _root_.Module _root_.Submodule _root_.GRHReadable.Nat _root_.Nat _root_.Polynomial _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Set _root_.Set _root_.Algebra _root_.LinearMap _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.algebraMap

namespace New.Variety

variable {p : ℕ} [ThePrime p] {A : Type} [CommRing A] (B : CrysTest A)
  {T I : Type*} [CommRing T] [Algebra B T]

/-- Let B be a p-torsion-free, p-adically complete A-algebra (`New.Variety.CrysTest`), T a
B-algebra with a B-basis b indexed by I × ℕ with b(a, n) = u a * v ^ n, and z = t − v with t in B.
Then the subalgebra `New.Variety.preEnvelope {z}` of T ⊗ ℚ, generated over T by the z ^ n / n!,
contains elements y n with z ^ n = n! * y n, and the u a * y n form a B-basis c of it. -/
lemma exists_preEnvelope_basis (z : T) (b : Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B}
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : t - v = z) :
    ∃ (y : ℕ → preEnvelope {z}) (c : Basis (I × ℕ) B (preEnvelope {z})),
      -- (a) the basis consists of the `u a * y n`
      (∀ (a : I) (n : ℕ), c (a, n) = u a * y n) ∧
      -- (b) the `y n` are the divided powers of `z`
      ∀ n : ℕ, z ^ n = n ! * y n := by
  classical
  -- First pass from the basis `u a * v ^ n` of `T` to the basis `b'` of the `u a * z ^ n`: the
  -- substitution `F : v ↦ t - v` is an involution.
  let F : T →ₗ[B] T := b.constr B fun j ↦ u j.fst * z ^ j.snd
  have hF : F * F = 1 := by
    refine b.ext fun (a, n) ↦ ?_
    -- `u a * (t - w) ^ n` expanded by the binomial formula
    have h_expand (w : T) : u a * (algebraMap B T t - w) ^ n =
        ∑ i ∈ .range (((C t - X) ^ n).natDegree + 1), ((C t - X) ^ n).coeff i • (u a * w ^ i) := by
      -- `(… :)`: with the polynomial ring written out, `simp` leaves `aeval` unsimplified.
      simpa using congrArg (mulLeft B (u a)) (((C t - X) ^ n :).aeval_eq_sum_range w)
    simp [F, h_expand, ← hb, ← h_expand, ← hz]
  let b' : Basis (I × ℕ) B T := b.map (.ofInvolutive F fun x ↦ LinearMap.congr_fun hF x)
  have hb' (j : I × ℕ) : u j.fst * z ^ j.snd = b' j :=
    (b.constr_basis B (fun j ↦ u j.fst * z ^ j.snd) j).symm
  -- The divided powers `y n = z ^ n / n !`.
  let y (n : ℕ) : preEnvelope {z} := ⟨(z ^ n) ⊗ₜ (n ! : ℚ)⁻¹, subset_adjoin ⟨z, rfl, n, rfl⟩⟩
  have hy (n : ℕ) : algebraMap T _ z ^ n = n ! * y n :=
    Subtype.ext (by simp [y, natCast_def', factorial_ne_zero])
  have hy_mul (n m : ℕ) : y n * y m = (n + m).choose n * y (n + m) := by
    ext
    simp only [MulMemClass.coe_mul, tmul_mul_tmul, pow_add, SubringClass.coe_natCast, natCast_def',
        cast_add_choose, one_mul, y]
    field_simp
  let w (j : I × ℕ) : preEnvelope {z} := algebraMap T _ (u j.fst) * y j.snd
  -- Independence: apply the coordinate `i` of `b'` to a relation in `T ⊗ ℚ`, multiply by `i.snd !`,
  -- and use that `B → B ⊗ ℚ` is injective.
  have h_indep : LinearIndependent B w := by
    refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
    apply includeLeft_injective (S := ℤ) (Int.cast_injective (α := ℚ))
    have h_val : ∑ j ∈ s, g j • (w j).val = 0 := by simpa using congrArg Subtype.val hg
    simpa [w, y, hb', Finsupp.single_apply, ite_tmul, hi, natCast_def', smul_tmul',
      factorial_ne_zero] using
      congrArg (fun e : T ⊗[ℤ] ℚ ↦ AlgebraTensorModule.rTensor ℤ ℚ (b'.coord i) e * i.snd !) h_val
  -- Spanning.
  have h_span : span B (Set.range w) = ⊤ := by
    refine top_unique ?_
    -- Over `B`, the envelope is spanned by the `b' i • x` with `x` a product of generators
    -- `z ^ n / n!`; so it suffices that these lie in the span of the `w`.
    suffices h_gen : ∀ (i : I × ℕ), ∀ x ∈ Submonoid.closure ((Subtype.val : preEnvelope {z} → _) ⁻¹'
        {(z' ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (z' ∈ ({z} : Set T)) (n : ℕ)}),
          b' i • x ∈ span B (Set.range w) by
      -- `erw`: `preEnvelope {z}` is `adjoin T _` only after unfolding its definition, and
      -- `adjoin_adjoin_coe_preimage` is stated for `adjoin`.
      erw [← restrictScalars_top _ T, ← top_toSubmodule, ← adjoin_adjoin_coe_preimage,
        adjoin_eq_span, ← span_smul_of_span_eq_top b'.span_eq, span_le, Set.smul_subset_iff,
        Set.forall_mem_range]
      exact h_gen
    rintro ⟨a, k⟩ x hx
    suffices key : ∀ n c : ℕ, algebraMap T _ (u a) * (c * y n) * x ∈ span B (Set.range w) by
      simpa [← hb', smul_def', hy] using key k k !
    -- Induction on the product `x`: a factor `y m` is absorbed into `c * y n` by `hy_mul`.
    induction hx using Submonoid.closure_induction_left with
    | one => simp [w, ← nsmul_eq_mul, nsmul_mem, mem_span_of_mem]
    | mul_left x hx x' _ ih =>
      intro n c
      obtain ⟨_, rfl, m, hm⟩ := hx
      obtain rfl : y m = x := Subtype.ext hm
      have h_eq : algebraMap T _ (u a) * (c * y n) * (y m * x') =
          algebraMap T _ (u a) * ((c * (n + m).choose n : ℕ) * y (n + m)) * x' := by
        push_cast
        linear_combination algebraMap T _ (u a) * c * x' * hy_mul n m
      rw [h_eq]
      exact ih (n + m) (c * (n + m).choose n)
  exact ⟨y, .mk h_indep h_span.ge, fun a n ↦ Basis.mk_apply h_indep h_span.ge (a, n), hy⟩

/-- Taylor's formula for divided powers in a `p`-torsion-free, `p`-complete algebra `E`: if
`y n = x ^ n / n !` and `γ x = x + p ^ 3 * z`, then
`γ (y (n + 1)) ≡ y (n + 1) + p ^ 3 * z * y n` modulo `p ^ 4 * z`. -/
lemma exists_map_dividedPow_succ (E : CrysTest A) (γ : E →+* E) {x z : E} {y : ℕ → E}
    (hy : ∀ n : ℕ, x ^ n = n ! * y n) (hγ : γ x = x + p ^ 3 * z) (n : ℕ) :
    ∃ w : E, γ (y (n + 1)) = y (n + 1) + p ^ 3 * z * (y n + p * w) := by
  -- `x` and `p` have divided powers, so `P = (x + p X) ^ (n + 1) / (n + 1)!` is a polynomial.
  have h_mem_pd : C x + X • C (p : E) ∈ pdIdeal E[X] :=
    (pdIdeal _).add_mem (pdIdeal_le_comap C fun n ↦ ⟨_, hy n⟩)
      (smul_mem _ X (pdIdeal_le_comap C E.property.p_mem_pdIdeal))
  obtain ⟨P, hP⟩ : ((n + 1)! : E[X]) ∣ (C x + X * C (p : E)) ^ (n + 1) := h_mem_pd (n + 1)
  -- Each value is checked after multiplying by `(n + 1)!`, which is regular in `E`.
  have h_reg : Function.Injective fun a : E.obj ↦ (n + 1)! • a :=
    nsmul_right_injective (M := E) (n + 1).factorial_ne_zero
  have h_eval_zero : P.eval 0 = y (n + 1) := by
    apply h_reg
    simpa [hy] using (congrArg (Polynomial.eval 0) hP).symm
  have h_deriv_zero : (derivative P).eval 0 = p * y n := by
    -- the derivative of `(x + p X) ^ (n + 1)` at `0` is `(n + 1) x ^ n p = (n + 1)! * y n * p`
    have h_deriv : (n + 1) * (n ! * y n) * p = (n + 1)! * (derivative P).eval 0 := by
      simpa [derivative_pow, hy] using congrArg (fun Q : E[X] ↦ (derivative Q).eval 0) hP
    apply h_reg
    push_cast [nsmul_eq_mul, factorial_succ] at h_deriv ⊢
    linear_combination -h_deriv
  have h_eval_pt : P.eval (p ^ 2 * z) = γ (y (n + 1)) := by
    have h₁ : (x + p ^ 2 * z * p) ^ (n + 1) = (n + 1)! * P.eval (p ^ 2 * z) := by
      simpa using congrArg (Polynomial.eval (p ^ 2 * z)) hP
    have h₂ : (x + p ^ 3 * z) ^ (n + 1) = (n + 1)! * γ (y (n + 1)) := by
      simpa [hγ] using congrArg γ (hy (n + 1))
    apply h_reg
    linear_combination h₂ - h₁
  -- Expand `P` at `0`: the remainder at `p ^ 2 * z` is a multiple of `p ^ 4 * z ^ 2`.
  obtain ⟨k, hk⟩ := P.binomExpansion 0 (p ^ 2 * z)
  rw [zero_add, h_eval_pt, h_eval_zero, h_deriv_zero] at hk
  refine ⟨z * k, ?_⟩
  linear_combination hk

/-- If the B-algebra E is p-torsion-free and p-adically complete, then 1 − p • W is bijective for
every B-linear endomorphism W of E. -/
lemma IsCompleteTorsionFree.bijective_one_sub_smul {E : Type} [CommRing E] [Algebra B E]
    (hE : IsCompleteTorsionFree E) (W : End B E) :
    Bijective (1 - (p : B) • W : End B E) := by
  refine ⟨fun x z hxz ↦ ?_, fun x ↦ ?_⟩
  · -- the sequences `W ^ i x` and `W ^ i z` have the same image under the injective map
    -- `shiftDiff E p : (x i) ↦ (x i - p • x (i + 1))`
    have h_shift :
        shiftDiff E (p : B) (fun i ↦ W^[i] x) = shiftDiff E (p : B) (fun i ↦ W^[i] z) := by
      funext i
      simpa [shiftDiff, ← End.pow_apply, pow_add] using congrArg (W^[i]) hxz
    exact congrFun (hE.isDerivedComplete.injective h_shift) 0
  · -- every `x` is in the image modulo `p`: `x = (1 - p W) x + p W x`
    exact hE.isDerivedComplete.exists_apply_eq_of_approx hE.isDerivedComplete (1 - (p : B) • W)
      (fun x ↦ x) (fun x ↦ ⟨x, W x, by simp⟩) x

/-- Let `m : N → M` be a split injection (`κ ∘ m = id`) whose image `γ` fixes pointwise. Suppose
that `γ S - S` is bijective for an endomorphism `S` and that `m ∘ κ' - V = S ∘ G` for a bijection
`V`, an endomorphism `G` and a map `κ' : M → N`. Then `m` and `γ` are Koszul-exact
(`New.Variety.KoszulExact`): `m` is injective, every fixed point of `γ` lies in the image of `m`,
and `γ - 1` is onto. -/
lemma koszulExact_of_bijective_sub {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {m : N →ₗ[K] M} {κ κ' : M →ₗ[K] N} {γ S G V : End K M}
    (hκ : κ ∘ₗ m = LinearMap.id) (hγ : γ ∘ₗ m = m) (hS : Bijective (γ ∘ₗ S - S : End K M))
    (hV : Bijective V) (hG : m ∘ₗ κ' - V = S ∘ₗ G) :
    KoszulExact m γ := by
  refine ⟨LeftInverse.injective (g := κ) fun x ↦ LinearMap.congr_fun hκ x, fun z hz ↦ ?_,
    fun z ↦ ?_⟩
  · -- Write `z = V x = m (κ' x) - S (G x)`. Then `γ` fixes `S (G x)`, so `G x = 0`.
    obtain ⟨x, rfl⟩ := hV.surjective z
    have hx : S (G x) = m (κ' x) - V x := (LinearMap.congr_fun hG x).symm
    have hm : γ (m (κ' x)) = m (κ' x) := LinearMap.congr_fun hγ (κ' x)
    have h_fix : (γ ∘ₗ S - S) (G x) = (γ ∘ₗ S - S) 0 := by simp [hx, hm, hz.eq]
    have hG_zero : G x = 0 := hS.injective h_fix
    exact ⟨κ' x, sub_eq_zero.mp (by simpa [hG_zero] using hx.symm)⟩
  · obtain ⟨x, hx⟩ := hS.surjective z
    exact ⟨S x, hx⟩

/-- Let `B → E` be `p`-torsion-free, `p`-complete `A`-algebras, `K` an `A`-algebra in which `q` is a
unit, `v` a unit of `E`, `t ∈ B`, and `γ` a `B`-algebra endomorphism of `E` fixing the image of the
inclusion `m : B → E`. Let `κ : E → B` be a `B`-linear left inverse of `m`, and let `S`, `G`, `W` be
`B`-linear endomorphisms of `E` with `γ ∘ S - S = q v (1 - p W)` and `m ∘ (q t κ) - q v = S ∘ G`,
where `v` acts by multiplication. Then after base change to `K` the map `m ⊗ K` is injective, every
fixed point of `γ ⊗ K` lies in its image, and `z ↦ (γ ⊗ K)(z) - z` is onto
(`New.Variety.KoszulExact`); `ULift` only moves the modules to universe `1`. -/
lemma koszulExact_baseChange_of_sub_comp_eq_smul {K : Type} [CommRing K] [Algebra A K]
    (E : CrysTest A) [Algebra B E] [IsScalarTower A B E] {v : E.obj} {t : B.obj} {q : A}
    (hv_unit : IsUnit v) (hq_unit : IsUnit (algebraMap A K q)) (γ : E →ₐ[B] E)
    {κ : E →ₗ[B] B} {S G W : End B E}
    (hκ_comp : κ ∘ₗ Algebra.linearMap B E = .id)
    (hγ_comp : γ.toLinearMap ∘ₗ Algebra.linearMap B E = Algebra.linearMap B E)
    (hS : γ.toLinearMap ∘ₗ S - S = q • v • (1 - (p : B) • W))
    (hG : Algebra.linearMap B E ∘ₗ (q • t • κ) - q • v • (1 : End B E) = S ∘ₗ G) :
    KoszulExact (ULift.map.{0, _, 1, 1} (((Algebra.linearMap B E).restrictScalars A).baseChange K))
      (ULift.map ((γ.toLinearMap.restrictScalars A).baseChange K)) := by
  -- After the base change `bc` to `K`, where `q` is a unit, the maps `q v (1 - p W')` are
  -- bijective, and `koszulExact_of_bijective_sub` applies with the bijection `q v`.
  let bc {M N : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
      [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] (f : M →ₗ[B] N) :
      K ⊗[A] M →ₗ[K] K ⊗[A] N :=
    (f.restrictScalars A).baseChange K
  have h_bij (W' : End B E) : Bijective (bc (q • v • (1 - (p : B) • W'))) := by
    have h_bij_v : Bijective (bc (v • (1 - (p : B) • W'))) :=
      TensorProduct.map_bijective (f := 1) bijective_id
        (hv_unit.smul_bijective.comp (E.property.bijective_one_sub_smul B W'))
    have h_comp_eq : ⇑(bc (q • v • (1 - (p : B) • W'))) =
        (algebraMap A K q • ·) ∘ ⇑(bc (v • (1 - (p : B) • W'))) :=
      funext fun x ↦ by simp [bc]
    rw [h_comp_eq]
    exact hq_unit.smul_bijective.comp h_bij_v
  have h_koszul : KoszulExact (bc (Algebra.linearMap B E)) (bc γ.toLinearMap) := by
    refine koszulExact_of_bijective_sub (κ := bc κ) (κ' := bc (q • t • κ)) (S := bc S) (G := bc G)
      (V := bc (q • v • (1 : End B E))) ?_ ?_ ?_ (by simpa using h_bij 0) ?_
    · simpa [bc, baseChange_comp] using congrArg bc hκ_comp
    · simpa [bc, baseChange_comp] using congrArg bc hγ_comp
    · have h_bij_S : Bijective (bc (γ.toLinearMap ∘ₗ S - S)) := by simpa [hS] using h_bij W
      simpa [bc, baseChange_comp, sub_eq_add_neg] using h_bij_S
    · simpa [bc, baseChange_comp, sub_eq_add_neg] using congrArg bc hG
  -- `ULift.map` only changes the universe.
  simpa [bc, KoszulExact, subset_def, IsFixedPt, Function.Injective, Surjective,
    ← ULift.down_inj] using h_koszul

/-- Let `B → E` be `p`-torsion-free, `p`-complete `A`-algebras, where `E` has the topological
`B`-basis `u a * y n` (via `j`), `y n = (t - v) ^ n / n !`, `v` a unit, `u 0 = 1`. Let `p ^ 3 ∣ q`
with `q` a unit in `K`, and let `γ` scale `v` by `q + 1` and each `u a` (`a ≠ 0`) by `η + 1` with
`p η ∣ q`. Then `K ⊗ B → K ⊗ E` and `γ` are Koszul-exact: injective, fixed points in the image,
`γ - 1` onto. `ULift` only moves the modules to universe `1`. -/
lemma koszulExact_pd_line {K : Type} [CommRing K] [Algebra A K] (E : CrysTest A) [Algebra B E]
    [IsScalarTower A B E] [Zero I] {b : Basis (I × ℕ) B T} {j : T →ₗ[B] E}
    (hj : IsCompletionBijective p j) {u : I → E} {y : ℕ → E} {v : E.obj} {t : B.obj} {q : A}
    (hb : ∀ (a : I) (n : ℕ), j (b (a, n)) = u a * y n)
    (hy : ∀ n : ℕ, (algebraMap B E t - v) ^ n = n ! * y n) (hv_unit : IsUnit v) (hu_zero : u 0 = 1)
    (hq_dvd : (p : A) ^ 3 ∣ q) (hq_unit : IsUnit (algebraMap A K q)) (γ : E →ₐ[B] E)
    (hγv : γ v = (q + 1) • v)
    (hγu : ∀ a : I, a ≠ 0 → ∃ η : A, γ (u a) = (η + 1) • u a ∧ p * η ∣ q) :
    KoszulExact (ULift.map.{0, _, 1, 1} (((Algebra.linearMap B E).restrictScalars A).baseChange K))
      (ULift.map ((γ.toLinearMap.restrictScalars A).baseChange K)) := by
  classical
  -- A shift `S` of the topological basis makes `(γ - 1) S = q v (1 - p W)`, which is bijective
  -- on `K ⊗ E`; and `q v x` lies in `B` plus the image of `S` for every `x`.
  -- For `a ≠ 0`: `γ (u a) = (η a + 1) * u a` and `q = p * η a * c a`.
  choose! η hγu c hη using hγu
  obtain ⟨d, hd⟩ := hq_dvd
  -- the completeness instances that `hj.linearMap_comp_bijective` needs below
  have hE_complete : IsAdicComplete (Ideal.span {(p : B)}) E :=
    isAdicComplete_over_base E.property.complete
  have hB_complete : IsAdicComplete (Ideal.span {(p : B)}) B := B.property.complete
  have hy_zero : y 0 = 1 := by simpa using (hy 0).symm
  -- `γ` moves `t - v` by `-q • v`, a multiple of `p ^ 3`
  have h_taylor (n : ℕ) : ∃ w : E, γ (y n.succ) = y n.succ - q • v * (y n + p • w) := by
    have hγ : γ (algebraMap B E t - v) = algebraMap B E t - v + p ^ 3 * -d • v := by
      simp [hγv, hd, smul_def']
      ring
    simpa [hd, smul_def', mul_assoc, sub_eq_add_neg]
      using exists_map_dividedPow_succ E γ.toRingHom hy hγ n
  choose w hw using h_taylor
  -- Linear maps from `T` to a complete module extend uniquely along `j`. `F g` is the endomorphism
  -- of `E` with the values `g` on the basis; `κ` is the coefficient of `u 0 * y 0 = 1`.
  have h_extend (g : I × ℕ → E) : ∃ f : E →ₗ[B] E, ∀ x, f (j x) = b.constr B g x := by
    simpa [LinearMap.ext_iff] using hj.linearMap_comp_bijective.surjective (b.constr B g)
  choose F hF using h_extend
  obtain ⟨κ, hκ⟩ : ∃ κ : E →ₗ[B] B, ∀ x, κ (j x) = b.repr x (0, 0) := by
    simpa [LinearMap.ext_iff] using hj.linearMap_comp_bijective.surjective (b.coord (0, 0))
  let m : B →ₗ[B] E := Algebra.linearMap B E
  -- `S` sends `y n` to `-y (n + 1)` and multiplies `u a * y n` by `(q / η a) * v` for `a ≠ 0`.
  let S : End B E := F fun (a, n) ↦ if a = 0 then -y n.succ else p * c a • v * j (b (a, n))
  -- `W` and `G` are read off from the identities `hS` and `hG` below.
  let W : End B E := -F fun (a, n) ↦
    if a = 0 then w n
    else
      c a • γ (u a) * (y n - γ v * match n with
        | 0 => 0
        | k + 1 => y k + p • w k)
  let G : End B E := F fun (a, n) ↦
    if a = 0 then
      -q • j ((n + 1 : B) • b (a, n) - match n with
        | 0 => 0
        | k + 1 => t • b (a, k))
    else -η a • j (b (a, n))
  have hγ_comp : γ.toLinearMap ∘ₗ m = m := by simp [m, LinearMap.ext_ring_iff]
  have hκ_comp : κ ∘ₗ m = .id := by
    simpa [hb, hu_zero, hy_zero, m, LinearMap.ext_ring_iff] using hκ (b (0, 0))
  -- Both identities below are checked on the basis. The first uses `hw`, and
  -- `q = p * η a * c a` for `a ≠ 0`.
  have hS : γ.toLinearMap ∘ₗ S - S = q • v • (1 - (p : B) • W) := by
    refine hj.linearMap_comp_bijective.injective (b.ext fun (a, n) ↦ ?_)
    -- four cases, `n = 0` or not and `a = 0` or not, each an identity in the ring `E`
    rcases n with _ | n <;> simp +zetaDelta [hF] <;> split_ifs with ha
    · simp [smul_def', hw, hd, hy_zero, ha, hb, hu_zero]
      ring
    · simp [smul_def', hη a, hb, hy_zero, hγv, ha, hγu]
      ring
    · simp [smul_def', hw, hd, ha, hb, hu_zero]
      ring
    · simp [smul_def', hη a, hb, hγv, ha, hγu, hw]
      ring
  -- For `a = 0` the second rests on `v * y n = t * y n - (n + 1) * y (n + 1)`, which `hy` gives
  -- after multiplying by `n !`; for `n = 0` the term `t` is supplied by `m` instead of `S`.
  have hG : m ∘ₗ (q • t • κ) - q • v • (1 : End B E) = S ∘ₗ G := by
    refine hj.linearMap_comp_bijective.injective
      (b.ext fun (a, n) ↦ nsmul_right_injective n.factorial_ne_zero ?_)
    have hy_succ : (algebraMap B E t - v) ^ (n + 1) = (n + 1) * n ! * y (n + 1) := by
      simpa [factorial] using hy n.succ
    -- for `a = 0` the identity uses `hy` and `hy_succ`; for `a ≠ 0` it is a ring identity
    rcases n with _ | n <;> simp +zetaDelta [hF, hκ, apply_ite (F _)] <;> split_ifs with ha
    · simp [smul_def', hd, ha, hb, hu_zero, hy_zero]
      grind
    · simp [smul_def', hη a, ha, hb, hy_zero]
      ring
    · simp [smul_def', hd, ha, hb, hu_zero]
      grind
    · simp [smul_def', hη a, ha, hb]
      ring
  exact koszulExact_baseChange_of_sub_comp_eq_smul B E hv_unit hq_unit γ hκ_comp hγ_comp hS hG

end New.Variety

end DividedPowerLine

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GenericFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- For a p-adic test with ring R, the map W(R^♭)[1/p] → R[1/p] obtained from Fontaine's map θ:
W(R^♭) → R by inverting p. -/
def thetaGeneric : Localization.Away (p : WittVector p c.TiltRing) →+* c.GenericRing :=
  IsLocalization.map c.GenericRing (fontaineTheta c.ProdRing p)
    (powers_le_comap_powers p (fontaineTheta c.ProdRing p))

/-- On `A_inf`, the map `θ : W(R♭)[1/p] → R[1/p]` is Fontaine's `θ : A_inf → O_C` followed by the
structure map. -/
lemma thetaGeneric_algebraMap_ainf (a : Ainf) :
    c.thetaGeneric (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) a) =
      c.genericStructureMap (theta a) := by
  -- On `A_inf` the algebra map to `W(R♭)` is induced by the tilt of `O_C → R`, by definition.
  change c.thetaGeneric (algebraMap (WittVector p c.TiltRing) _
    (WittVector.map (tiltMap c.structureMap) a)) = _
  rw [thetaGeneric, IsLocalization.map_eq, fontaineTheta_map_tiltMap, genericStructureMap_coe]

/-- `θ` kills the element `μ = [ε] - 1` of `A_inf`. -/
lemma thetaGeneric_mu :
    c.thetaGeneric (algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) mu) = 0 := by
  simp [thetaGeneric_algebraMap_ainf, mu]

/-- For a p-adic test with ring R, the quotient B = W(R^♭)[1/p]/(ker θ)², where
θ: W(R^♭)[1/p] → R[1/p]. -/
abbrev Thickening : Type := Localization.Away (p : WittVector p c.TiltRing) ⧸ ker c.thetaGeneric ^ 2

/-- For a p-adic test with ring R, the ring map W(R^♭)[1/p]/(ker θ)² → R[1/p] induced by θ. -/
def thickeningProj :
    Localization.Away (p : WittVector p c.TiltRing) ⧸ ker c.thetaGeneric ^ 2 →+* c.GenericRing :=
  Ideal.Quotient.lift (ker c.thetaGeneric ^ 2) c.thetaGeneric (pow_le_self (by simp))

/-- `R[1/p]` is the localisation of `R` at the image under `f : S → R` of the powers of `p`, for any
ring `S`. -/
instance isLocalization_genericRing {S : Type*} [CommRing S] (f : S →+* c.ProdRing) :
    IsLocalization (Submonoid.map f (Submonoid.powers (p : S))) c.GenericRing := by
  rw [Submonoid.map_powers, map_natCast]
  infer_instance

/-- The map `W(R♭)[1/p] / (ker θ)² → R[1/p]` induced by `θ` is onto: Fontaine's `θ` is onto, and it
stays onto after inverting `p`. -/
lemma thickeningProj_surjective : Surjective c.thickeningProj :=
  (surjective_lift _).2 (map_surjective_of_surjective
    (M := Submonoid.powers (p : WittVector p c.TiltRing)) (Q := c.GenericRing)
    (S := Localization.Away (p : WittVector p c.TiltRing))
    fontaineTheta_surjective_of_isAbsIntegrallyClosed)

/-- The kernel of `θ : W(R♭)[1/p] → R[1/p]` is generated by the image of `ξ`: Fontaine's `θ` has
kernel `(ξ)`, and inverting `p` keeps this. -/
lemma ker_thetaGeneric_eq_span_xi :
    ker c.thetaGeneric =
      span {algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi} := by
  -- The image of `ξ` in `W(R♭)[1/p]` passes through `W(R♭)`, by the definition of the algebra.
  change _ = span {(algebraMap (WittVector p c.TiltRing) _
    (WittVector.map (algebraMap OFlat c.TiltRing) xi))}
  simp [thetaGeneric, ker_map, map_span]

lemma thickeningProj_surjective_and_ker_thetaGeneric :
    Surjective c.thickeningProj ∧
      ker c.thetaGeneric =
        span {algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi} :=
  ⟨c.thickeningProj_surjective, c.ker_thetaGeneric_eq_span_xi⟩

lemma ker_thickeningProj_sq : ker c.thickeningProj ^ 2 = ⊥ := by
  simp [thickeningProj, ker_quotient_lift, ← Ideal.map_pow]

/-- The structure map `ℚ̄_p → ℂ_p → R[1/p]` lifts uniquely along `thickeningProj` to a
`ℤ_p`-algebra map into the thickening, since `ℚ̄_p` is formally étale over `ℤ_p`. -/
lemma existsUnique_lift_thickening :
    ∃! ρ : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening,
      ∀ z : PadicAlgCl p, c.thickeningProj (ρ z) = c.genericStructureMap z := by
  -- `thickeningProj` is onto with square-zero kernel, and `ℤ_p → ℚ_p → ℚ̄_p` is formally étale:
  -- a lift exists by formal smoothness and is unique by formal unramifiedness.
  let : Algebra ℤ_[p] c.GenericRing := restrictScalars ℤ_[p] ℂ_[p] c.GenericRing
  have h_nil : IsNilpotent (ker c.thickeningProj) := ⟨2, c.ker_thickeningProj_sq⟩
  have : FormallyEtale ℤ_[p] ℚ_[p] := .of_isLocalization (nonZeroDivisors ℤ_[p])
  have : FormallyEtale ℚ_[p] (PadicAlgCl p) := .of_isSeparable ℚ_[p] (PadicAlgCl p)
  have : FormallyEtale ℤ_[p] (PadicAlgCl p) := .comp ℤ_[p] ℚ_[p] (PadicAlgCl p)
  -- The structure map `ℚ̄_p → ℂ_p → R[1/p]` as a `ℤ_p`-algebra map.
  let s : PadicAlgCl p →ₐ[ℤ_[p]] c.GenericRing :=
    ⟨c.genericStructureMap.comp (algebraMap (PadicAlgCl p) ℂ_[p]), fun _ ↦ rfl⟩
  -- `thickeningProj` is `ℤ_p`-linear, as there is only one ring map `ℤ_p → OC`.
  have h_linear (a : ℤ_[p]) :
      c.thickeningProj (algebraMap ℤ_[p] c.Thickening a) = algebraMap ℤ_[p] c.GenericRing a := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] Ainf c.Thickening]
    exact (c.thetaGeneric_algebraMap_ainf _).trans
      (congrArg c.genericStructureMap ((OC.toPadicIntAlgHom _).commutes a))
  let π : c.Thickening →ₐ[ℤ_[p]] c.GenericRing := ⟨c.thickeningProj, h_linear⟩
  have h_surj : Surjective π := c.thickeningProj_surjective_and_ker_thetaGeneric.left
  exact existsUnique_of_exists_of_unique
    ⟨liftOfSurjective s π h_surj h_nil, liftOfSurjective_apply s π h_surj h_nil⟩
    fun ρ ρ' hρ hρ' ↦ ext' c.thickeningProj h_nil ρ ρ' fun z ↦ by rw [hρ, hρ']

/-- The unique `ℤ_p`-algebra map from `ℚ̄_p` to the thickening that lifts the structure map
`ℚ̄_p → ℂ_p → R[1/p]` along `thickeningProj`. -/
def uniqueLift : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening :=
  c.existsUnique_lift_thickening.exists.choose

lemma thickeningProj_uniqueLift (z : PadicAlgCl p) :
    c.thickeningProj (c.uniqueLift z) = c.genericStructureMap z :=
  c.existsUnique_lift_thickening.exists.choose_spec z

/-- Every `ℤ_p`-algebra map that lifts the structure map along `thickeningProj` is
`uniqueLift`. -/
lemma eq_uniqueLift (ρ : PadicAlgCl p →ₐ[ℤ_[p]] c.Thickening)
    (hρ : ∀ z : PadicAlgCl p, c.thickeningProj (ρ z) = c.genericStructureMap z) :
      ρ = c.uniqueLift :=
  c.existsUnique_lift_thickening.unique hρ c.thickeningProj_uniqueLift

variable {c} {d : PadicTest} (f : c ⟶ d)

/-! ### Maps induced by a morphism of tests -/

/-- For a morphism of p-adic tests, the induced A_inf-algebra map between the quotients
W(R^♭)[1/p]/(ker θ)². -/
def mapThickening : c.Thickening →ₐ[Ainf] d.Thickening :=
  quotientMapₐ (ker d.thetaGeneric ^ 2)
    -- the map of Witt vectors induced by `f`, with `p` inverted
    ⟨IsLocalization.map _ (_ : WittVector p c.TiltRing →+* WittVector p d.TiltRing)
        (powers_le_comap_powers p _),
      fun a ↦ (map_eq ..).trans (congrArg _ (((tilt ⋙ wittFunctor).map f).1.commutes' a))⟩
    -- both kernels are generated by the image of `xi`
    (by simp [thickeningProj_surjective_and_ker_thetaGeneric, span_singleton_pow, -AlgHom.coe_mk])

/-- The maps induced by `f` on the thickenings and on the rings `R[1/p]` commute with the
projections `thickeningProj`. -/
lemma thickeningProj_mapThickening :
    ∀ x : c.Thickening,
      d.thickeningProj (mapThickening f x) = mapGeneric f (c.thickeningProj x) := by
  rintro ⟨x⟩
  change d.thetaGeneric _ = mapGeneric f (c.thetaGeneric x)
  simp [thetaGeneric, mapGeneric, IsLocalization.map_map, RingHom.comp, fontaineTheta_map_tiltMap,
    tilt, wittFunctor]

lemma mapThickening_uniqueLift (z : PadicAlgCl p) :
    mapThickening f (c.uniqueLift z) = d.uniqueLift z := by
  -- `mapThickening f` composed with the lift for `c` lifts `d.genericStructureMap`; such a lift is
  -- unique.
  have h_lift (w : PadicAlgCl p) :
      d.thickeningProj (mapThickening f (c.uniqueLift w)) = d.genericStructureMap w := by
    rw [thickeningProj_mapThickening, thickeningProj_uniqueLift]
    exact (mapGeneric f).commutes _
  exact DFunLike.congr_fun
    (d.eq_uniqueLift (((mapThickening f).restrictScalars ℤ_[p]).comp c.uniqueLift) h_lift) z

/-! ### The functors `c ↦ c.GenericRing` and `c ↦ c.Thickening` -/

end PadicTest

/-- The coefficient on p-adic tests sending a test with ring R to the additive group of R[1/p]. -/
abbrev genericCoeff : AbFunctor PadicTest := moduleCoeff (asModules genericAlg)

/-! ### Comparison with completed tensor products, and Zariski descent -/

end

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

/-- `k` acts on `R[1/p]` through `k → ℂ_p`. -/
instance instCoeffActionPadicTestGenericCoeff : CoeffAction k genericCoeff := ⟨CoeffAction.act.comp (algebraMap k ℂ_[p])⟩

/-- The thickening is a `k`-algebra through `k → ℚ̄_p` followed by `uniqueLift`. -/
instance instAlgebraThickening : Algebra k c.Thickening :=
  (c.uniqueLift.toRingHom.comp (algebraMap k (PadicAlgCl p))).toAlgebra

/-- The functor sending a test `c` to the `k`-algebra `c.Thickening = W(R♭)[1/p] / (ker θ)²`. -/
def thickeningOver : PadicTest ⥤ CommAlg k where
  obj c := .of k c.Thickening
  map f := ofHom
    ⟨mapThickening f, fun a ↦ mapThickening_uniqueLift f (algebraMap k (PadicAlgCl p) a)⟩
  map_id c := by
    ext ⟨x⟩
    exact congrArg (⟦·⟧) (by simpa using! IsLocalization.map_id x)
  map_comp f g := by
    ext ⟨x⟩
    exact congrArg (⟦·⟧) (by simpa using! .symm (IsLocalization.map_map ..))

namespace thickeningOver

/-! ### The square-zero extension `0 → c.GenericRing → c.Thickening → c.GenericRing → 0` -/

/-- The projection `thickeningProj` from the thickening onto `R[1/p]`, as a natural map of
`k`-algebras. -/
def proj : thickeningOver (k := k) ⟶ genericOver where
  app c := CommAlg.homOfRingHom c.thickeningProj fun a ↦
    c.thickeningProj_uniqueLift (algebraMap k (PadicAlgCl p) a)
  naturality c d f := by
    ext x
    exact thickeningProj_mapThickening f x

end thickeningOver

end New.Variety

end GenericFibreTests

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.ComparisonMap
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- B_max is flat over A_max. -/
instance instFlatAmaxBmax : Module.Flat Amax Bmax := by apply_rules +allowSynthFailures [Localization.flat]

/-- The coefficient functor on p-torsion-free p-complete A_max-algebras sending D to B_max
⊗_{A_max} D. -/
abbrev crysPeriodCoeff : AbFunctor (CrysTest Amax) :=
  moduleCoeff (asModules (ObjectProperty.ι _) ⋙ tensorWith Bmax Bmax)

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
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.Map
attribute [-instance] _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.thickeningOver end GRHReadable.New.Variety.thickeningOver
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate maps λ_h on pairs (S, M): construction, properties and restriction

The field `k` is embedded in `ℚ̄_p`, so it has characteristic zero. For a `p`-adic test `S`, put
`T = S[1/p]`, and let `B_S = W(S^♭)[1/p] / (ker θ)²` be the square-zero extension
`New.Variety.thickeningOver` of `T` by `T`.
Put `B_{S,M} = B_S ×_T (T ⊕ M)`. All groups are `Ext` groups of functors to abelian groups
(`New.Variety.H`). On pairs `(S, M)` with `M = T ^ n`, the Hodge–Tate map `λ_h` restricts a Hodge
class to the pairs. It then composes it with the `h`-th Yoneda power of the class of a contraction
cocycle, followed by the projection to degree zero. So `λ_h` lands in the cohomology of `N(B_{S,M})`
on pairs. This map is natural, turns scaling by `t` into multiplication by `t ^ h`, and satisfies a
binomial product rule.

## Main definitions and results

* `New.Variety.HodgeTatePair`: pairs `(S, M)` with `M = T ^ n`; a map has a semilinear part
  `M → T' × M'`.
* `New.Variety.HodgeTatePair.contractionPow`: the `h`-th Yoneda power of the class of the
  contraction cocycle `New.Variety.HodgeTatePair.contractionCocycle`, followed by the projection to
  degree zero. It is `k`-linear (`New.Variety.HodgeTatePair.act_comp_contractionPow`)
  and has weight `h` (`New.Variety.HodgeTatePair.scaleModule_comp_contractionPow`).
* `New.Variety.hodgeTateMap`: restrict a class of `New.Variety.HodgeH` to these pairs and compose
  with `contractionPow h`. `New.Variety.restrictToPairs` maps the degree-`n` cohomology of `N(T)` on
  `p`-adic tests to the same target `New.Variety.PairH`.
* `New.Variety.PairRestrictBijective`: restriction along `B_{S,M} → T` is bijective on cohomology in
  all degrees.
* `New.Variety.PairRestrictBijective.exists_hodgeTateMap_eq`: under this hypothesis,
  `hodgeTateMap h x` for `x` of degree `q` comes from a class of degree `q + h`.
* `New.Variety.IsChartCovered.pairRestrictBijective`: `PairRestrictBijective` holds for `ℤ[X]` if
  `X` is covered by étale charts. The map `B_{S,M} → T` is a square-zero extension
  (`New.Variety.HodgeTatePair.isSquareZero_toGeneric`), so the lifts of a point of a chart of
  dimension `n` are represented by one pair `(S, T ^ n)`.

Notions from other files:
* `New.Variety.PadicTest`: a p-adic test, a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product.
* `New.Variety.Cocycle`: a 1-cocycle from F to G, homomorphisms D(f): F(c) → G(d) for f: c → d, with
  D(gf) = G(g)D(f) + D(g)F(f); `D.cohomClass` is its class in Ext¹(F, G).
* `New.Variety.contraction`: for semilinear φ = (φ₀, φ₁): M → T' × M', the map ⋀M → ⋀M' that
  contracts with φ₀ and applies φ₁.
* `New.Variety.TotalH`: the total Ext group, the direct sum of the Ext^n(N,F) over all n ≥ 0;
  `comp x y` is the Yoneda product, `x` followed by `y`.
* `New.Variety.HodgeH`: Hodge cohomology of a functor N on k-algebras, Ext^q from (A, M) ↦ N(A ⊕ M)
  to (A, M) ↦ ⋀_A M on pairs of a k-algebra A and a free module M = A^ι.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## The site of Hodge–Tate pairs and powers of the contraction class

* `New.Variety.HodgeTatePair.pairAlg`: the ring `B_{S,M} = B_S ×_T (T ⊕ M)`, with its projections
  `New.Variety.HodgeTatePair.toSqZero` to `T ⊕ M` and `New.Variety.HodgeTatePair.toGeneric` to `T`.
* `New.Variety.HodgeTatePair.contractionCocycle`: contraction with the component `M → T'` is a
  1-cocycle from `Λ = ⋀_T M` to `Λ`.
-/

section HodgeTatePairs

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.New.Variety.HodgeTest _root_.TrivSqZeroExt _root_.ExteriorAlgebra _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.thickeningOver _root_.CommAlgCat _root_.CliffordAlgebra

set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-! ### The category of pairs -/

/-- A pair (S, M) of a p-adic test S and the free module M = T^n over T = S[1/p], given by S and
the rank n. -/
structure HodgeTatePair where
  /-- The `p`-adic test `S`. -/
  test : PadicTest
  /-- The rank `n` of the free module `M = T ^ n` over `T = S[1/p]`. -/
  rank : ℕ

variable (X : HodgeTatePair)

namespace HodgeTatePair

/-- For a pair (S, M), the k-algebra T = S[1/p]: `New.Variety.genericOver` of the test S, its ring
with p inverted. -/
abbrev GenericRing : CommAlg k := genericOver X.test

-- Here and below, `seal … in` keeps `PadicTest.genericAlg` folded; unfolded, it makes comparisons
-- of ring instances slow.
seal PadicTest.genericAlg in
/-- Morphisms of pairs. A morphism (S, M) ⟶ (S', M') is a pair (f, φ) of a map of tests
f : S ⟶ S' and a map φ = (φ₀, φ₁) : M → T' × M' that is semilinear over the ring map T → T'
induced by f. The identity is (𝟙, m ↦ (0, m)), and (f, φ) followed by (g, ψ) is
(f ≫ g, m ↦ (g(φ₀ m), 0) + ψ(φ₁ m)). -/
@[simps] instance instCategory : Category HodgeTatePair := by
  refine' @Category.mk _ {
    Hom X Y := Σ f : X.test ⟶ Y.test, (Fin X.rank → X.GenericRing)
      →ₛₗ[((genericOver.map f).hom : X.GenericRing →+* Y.GenericRing)] Y.GenericRing ×
      (Fin Y.rank → Y.GenericRing),
    id _ := ⟨𝟙 _, ⟨(0, ·), by simp⟩, by simp⟩
    comp f g := ⟨f.1 ≫ g.1, ⟨fun m ↦ (genericOver.map g.1 (f.2 m).1, 0) + g.2 (f.2 m).2, by
      simp [add_add_add_comm]⟩, by simp⟩} ..
  all_goals
    intros
    exact congr(⟨_, $(by ext <;> simp [add_assoc])⟩)

/-- The map of tests `S ⟶ S'` of a morphism of pairs `(S, M) ⟶ (S', M')`. -/
abbrev testMap {X Y : HodgeTatePair} (f : X ⟶ Y) : X.test ⟶ Y.test := f.1

/-- The map `φ = (φ₀, φ₁) : M → T' × M'` of a morphism of pairs, semilinear over `T → T'`. -/
abbrev moduleMap {X Y : HodgeTatePair} (f : X ⟶ Y) :
    (Fin X.rank → X.GenericRing) →ₛₗ[((genericOver.map (testMap f)).hom :
      X.GenericRing →+* Y.GenericRing)] Y.GenericRing × (Fin Y.rank → Y.GenericRing) :=
  f.2

/-- The forgetful functor from pairs (S,M) to p-adic tests, sending (f,φ) to f. -/
def toTest : HodgeTatePair ⥤ PadicTest := CategoryTheory.Functor.mk test (·.1)

/-! ### The rings `B_{S,M}` -/

/-- For a pair (S,M), the k-algebra B_S ×_T (T ⊕ M), with B_S as in `New.Variety.thickeningOver`
and T ⊕ M the trivial square-zero extension. -/
abbrev PairRing :
    Subalgebra k (thickeningOver.obj X.test ×
      TrivSqZeroExt (genericOver.obj X.test) (Fin X.rank → X.GenericRing)) :=
  (thickeningOver.proj X.test).hom'.pullback
    (fstHom k (genericOver.obj X.test) (Fin X.rank → X.GenericRing))

/-- The `B_S` component `b` of a point `x = (b, (s, m))` of `B_S ×_T (T ⊕ M)`. -/
abbrev PairRing.base {X : HodgeTatePair} (x : X.PairRing) : thickeningOver.obj X.test := x.val.1

/-- The `T ⊕ M` component `(s, m)` of a point `x = (b, (s, m))` of `B_S ×_T (T ⊕ M)`. -/
abbrev PairRing.sqZero {X : HodgeTatePair} (x : X.PairRing) :
    TrivSqZeroExt (genericOver.obj X.test) (Fin X.rank → X.GenericRing) :=
  x.val.2

/-! ### Coefficients, the contraction cocycle and its powers -/

/-- The coefficient functor `New.Variety.genericCoeff` (S ↦ T = S[1/p]) on p-adic tests, restricted
to pairs along (S,M) ↦ S. -/
abbrev scalarCoeff : HodgeTatePair ⥤ AddCommGrpCat := toTest ⋙ genericCoeff

/-- The field k acts on F = `scalarCoeff`, (S, M) ↦ T, by natural endomorphisms `CoeffAction.act t`,
here multiplication by t on T, through its action on `New.Variety.genericCoeff`. -/
instance instCoeffActionScalarCoeff : CoeffAction k scalarCoeff :=
  ⟨.comp ⟨(restrictAlong _).mapEnd _, rfl, by tauto⟩ CoeffAction.act⟩

end HodgeTatePair

end HodgeTatePairs

/-! ## The Hodge–Tate maps λ_h: naturality, scaling and the product rule -/

/-!
## Bijectivity of restriction along B_{S,M} → S[1/p] for chart-covered functors

`New.Variety.Comparison.pull` is the pull-back of classes between two sites, and
`New.Variety.genericCoeff` is the functor `S ↦ T`.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.Periods
attribute [-instance] _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- An `𝔽_p`-algebra `b` is a `ℤ_[p]`-algebra through reduction modulo `p`. -/
noncomputable local instance instAlgebraPadicInt_solutions : Algebra ℤ_[p] b := .compHom _ (constantCoeff.comp (fromPadicInt p))

local instance instIsScalarTowerPadicIntZMod_solutions : IsScalarTower ℤ_[p] (ZMod p) b := .of_compHom ..

/-- Let `q` and `π` be additive maps on `X` with kernel the multiples of `m`, and `q` onto. If
`π ∘ j` is a reduction modulo `m` (onto, with kernel the multiples of `m`), then so is `q ∘ j`. -/
lemma IsReductionMod.comp_of_exact_of_comp {W X Y Z : Type*} [SMul ℕ W] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup Z] {m : ℕ} {q : X →+ Y} {π : X →+ Z} {j : W → X}
    (hq : IsReductionMod m q) (hπ : Function.Exact (fun x : X ↦ m • x) π)
    (hj : IsReductionMod m (π ∘ j)) :
    IsReductionMod m (q ∘ j) := by
  obtain ⟨hq_surj, hq_ker⟩ := hq
  obtain ⟨hj_surj, hj_ker⟩ := hj
  -- `q` and `π` have the same kernel, the multiples of `m`.
  have h_ker (x : X) : q x = 0 ↔ π x = 0 := (hq_ker x).trans (hπ x).symm
  refine ⟨fun y ↦ ?_, fun w ↦ (h_ker (j w)).trans (hj_ker w)⟩
  -- Write `y = q x`. Some `w` has `π (j w) = π x`, so `q` kills `j w - x` too.
  obtain ⟨x, rfl⟩ := hq_surj y
  obtain ⟨w, hw : π (j w) = π x⟩ := hj_surj (π x)
  have h_diff : q (j w - x) = 0 := (h_ker _).mpr (by simp [hw])
  exact ⟨w, by simpa [sub_eq_zero] using h_diff⟩

end New.Variety
end GRHReadable
end


