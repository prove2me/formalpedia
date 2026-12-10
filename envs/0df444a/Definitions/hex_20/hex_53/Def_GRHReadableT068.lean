-- Prove2me | Definitions.hex_20.hex_53.Def_GRHReadableT068
-- name    : GRHReadableT068
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:23:42.369496+00:00
-- url     : https://prove2.me/theorems/2053d3f4-48a0-5f1a-bc97-a0813ef9112e
-- title:
--   Definitions bundle GRHReadableT068 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 60 declarations of that development: 22 definitions, 3 instances and 35 theorems. The definitions and types are `GRHReadable.New.GaloisRep.OccursIn`, `GRHReadable.New.GaloisRep.decompComap`, `GRHReadable.New.PlaceAboveLevel`, `GRHReadable.New.Variety.ComparedTheory.mulClassOp`, `GRHReadable.New.Variety.ComparedTheory.rootPairs`, `GRHReadable.New.Variety.IdealFamily.extendToZeros`, `GRHReadable.New.Variety.IdealFamily.ofMaximalIdeal`, `GRHReadable.New.Variety.IdealFamily.zerosEquiv`, `GRHReadable.New.Variety.Theory.onZeros`, `GRHReadable.New.Variety.ellAdicCohom.frobEnd`, `GRHReadable.New.Variety.sameClassLocus`, `GRHReadable.New.Variety.spanOn`, `GRHReadable.New.Variety.testSpec`, `GRHReadable.New.Variety.testSpec.asAlgHom`, `GRHReadable.New.Variety.testUnitLocus`, `GRHReadable.New.conjProIwahori`, `GRHReadable.New.cyclicSpan`, `GRHReadable.New.iwahoriDoubleCoset`, `GRHReadable.New.iwahoriHeckeHom`, `GRHReadable.New.smoothVectorRep`, `GRHReadable.New.smoothVectors`, `GRHReadable.New.twistedConj`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.GreenbergWiles.SelmerLevels`, `Lib.Cohomology.ProjectiveLine.TiltedLineFormula`, `Lib.Cohomology.ProperBaseChange.SubringSplitting`, `Lib.Cohomology.ProperBaseChange.Theorem`, `Lib.Cohomology.TorsionTheories`, `Lib.GaloisRep.Main.LocalConditions`, `Lib.LocalGL.Iwahori.ParahoricStructure`, `Lib.PadicComparison.Duality.GoodPairs`, `Lib.PadicComparison.Duality.LineIntegration`, `Lib.PadicHodge.Crystalline.Regularity`, `Lib.Shimura.CongruenceRelation.EichlerShimura`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Weil.Unramified.HeckeGL`, `Lib.Weil.Unramified.SplitHecke`.
--
--   **Imports.** It imports the bundles `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT048`, `GRHReadableT053` and `GRHReadableT054` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT084`, `GRHReadableT085` and `GRHReadableT089`; the statements `GRHReadable_New_DiscreteModule_local_duality_card_dvd`, `GRHReadable.New.exists_sorted_isIwahoriEigen_of_diagGL_smul` and `GRHReadable.New.exists_sorted_of_detChar`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_15.hex_35.Def_GRHReadableT053
import Definitions.hex_65.hex_de.Def_GRHReadableT054

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer cocycles, N-units, split places and the equivariant S-unit theorem

This file prepares the counting of Selmer groups over a number field `K`. Here `G` is the profinite
Galois group of an algebraically closed field `Ω` over `K`, and finite places of `Ω` are valuation
subrings (`ClosurePlace`), and `B N` is the valuation of `N` at `B`. `New.DiscreteUnits Ω` is `Ωˣ`
written additively, and `New.Z1` are the continuous 1-cocycles.

## Main definitions and results

* `New.IsLargeLevel.sUnits`, `New.IsLargeLevel.fixedSUnits`, `New.IsLargeLevel.fixedSUnitsRep`: the
  `N`-units of `Ω`, those fixed by an open normal subgroup `U`, and the latter as a representation
  of `G ⧸ U`.
* `New.selmerZ1`: cocycles with local conditions.
* `New.IsLargeLevel.SplitPlaces`: a family of distinct primes outside `N`, each with a Frobenius
  element in `U`. Here `N` is adapted to `U`: inertia above primes not dividing `N` lies in `U`, and
  the primes dividing `N` generate the class groups of the number fields between `K` and the fixed
  field of `U`.
* `New.IsLargeLevel.dirichlet_fixedSUnits`: for an open normal subgroup `Q` of `G`, the `N`-units of
  the fixed field of `Q`, times `ℤ`, form a finitely generated group of rank at most the number of
  places of that field above `N` and infinity, and have linearly independent equivariant additive
  maps to `ℝ` indexed by these places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.IsPlaceOver`: the valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.IsFrob`: for a given q, σ stabilises A and σx ≡ x^q modulo the maximal ideal of A for every x
  in A.
* `New.inertiaAbove`: for a set S of primes of K, the union of the inertia groups in Gal(Ω/K) of all
  valuation subrings of Ω over a prime in S.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

namespace New

variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
  (m N : ℕ) [NeZero m] [MulAction G X]
  (I : Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K}
  {B : ClosurePlace} (U : OpenNormalSubgroup G)

open _root_.NeZero _root_.NumberField _root_.Pointwise _root_.MulSemiringAction _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.QuotientGroup

/-! ### Inertia, places above `N` and cocycles -/

/-- The places of Ω above N and infinity: valuation subrings in which N has valuation below 1,
together with the infinite places. -/
def PlaceAboveLevel : Type := {B : ClosurePlace // B N < 1} ⊕ InfinitePlace Ω
  deriving Nonempty

/-! ### Selmer cocycles, `N`-units and split places -/

end New

/-!
## Places above N and infinity and the equivariant unit theorem

For an open normal subgroup `Q` of `G`, `New.IsLargeLevel.fixedSUnits N Q` is the group of `N`-units
of `Ω` fixed by `Q`, written additively, with its action of `G ⧸ Q`. The unit theorem is stated for
its product with `ℤ`: this summand shifts all the logarithms at infinity at once and makes up for
the `- 1` in Dirichlet's rank.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The coefficient obtained from the theory Θ by dividing by the sections at c that are killed
by every map c → d with I_d = 0 (`New.Variety.IdealFamily.zerosCoeff`). -/
def Theory.onZeros : TorsionCoeff g where
  functor := I.zerosCoeff Θ.functor
  prime_smul_eq_zero c := Quot.ind fun x ↦ congrArg _ (Θ.prime_smul_eq_zero c x)
  zariski_descent Y U hU := by
    -- The locus `I.botLocus` is dense, so it suffices to work over a point `z` of it.
    refine ((Θ.isCohomDense_botLocus I).preimage (toUnit _)).trans fun d z n ↦ ?_
    -- There `I.toZerosCoeff Θ.functor` is bijective, so descent follows from descent for
    -- `Θ.functor`.
    have h_bij (e : C) (f : (reprBy d).obj e) : Bijective ((I.toZerosCoeff Θ.functor).app e) :=
      I.bijective_toZerosCoeff _ _ ((pointMap z).app e f).2
    exact (bijective_iff_of_comm_sq (map_push _ _) (push_bijective_of_points _ h_bij n)
        (push_bijective_of_points _ (fun e f ↦ h_bij e (Subtype.val f)) n)).1
      (Θ.zariski_descent hU ..)

variable [NeZero ℓ] [HasFlatValues N]

omit [NeZero ℓ] in
/-- Let `g` be a functor from a category `C` to tests over `A`, with a theory `Θ` whose coefficient
is the locally constant `ℤ/ℓ`-valued functions, and `I` a family of ideals of the rings `g(c)`.
Then for every functor `φ : C' ⥤ C` and every coefficient `F'` on `C'` with Zariski descent for the
rings of `φ ⋙ g`, the map `New.Variety.IdealFamily.constToZeros`, restricted along `φ`, is an
equivalence for `F'` (`New.Variety.IsCohomEquiv`). -/
lemma IdealFamily.isCohomEquiv_constToZeros (hΘ : Θ.functor = locConstAlong g)
    (hF : HasZariskiDescent (ringOf (φ ⋙ g)) F') :
    IsCohomEquiv F' (φ.whiskerLeft I.constToZeros) := by
  -- The map is locally injective and locally surjective, for sieves dense for `F'`
  -- (`LocalIso.isCohomEquiv`). It sends `n` times the generator to the constant function `n`.
  refine LocalIso.isCohomEquiv ⟨fun c ↦ Quot.ind fun s hn ↦ ?_, fun c t ↦ ?_⟩
  · -- Kernel: the section is the class of a multiple `n` of the generator.
    have h_mult : s ∈ AddSubgroup.zmultiples (relFreeAb.mk (I.topLocus.whisker φ) ⟨⟩) :=
      relFreeAb.mem_of_mk_mem (.zmultiples (relFreeAb.mk (I.topLocus.whisker φ) ⟨⟩)) (by simp) s
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h_mult
    -- The constant `n` dies where `I` does, so locally it is zero or `I` is everything.
    have h_loc : IsZariskiLocallyTop (ringOf g)
        (zeroSection (kerComplex (I.toZerosCoeff (locConstAlong g))).X₁ ⊔
          I.topLocus.preimage (toUnit _)) := by
      rw [← hΘ]
      exact Θ.isZariskiLocallyTop_ker_toZerosCoeff I
    have h_ker_n : (I.toZerosCoeff (locConstAlong g)).app (φ.obj c)
        ⟨LocallyConstant.const _ (n : ZMod ℓ)⟩ = 0 :=
      (I.constToZeros_zsmul_mk _ n).symm.trans hn
    refine (hF (h_loc.whisker φ)).of_preimage_le (pointMap ⟨⟨.const _ n⟩, h_ker_n⟩)
      fun B f hf ↦ ?_
    by_cases hB : ⟨⟩ ∈ (I.topLocus.whisker φ).obj B
    · -- where `I` is everything the relative group is zero
      have h_rel_zero (x : (relFreeAb (I.topLocus.whisker φ)).obj B) : x = 0 :=
        AddSubgroup.mem_bot.1 (relFreeAb.mem_of_mk_mem ⊥ (fun _ ↦ relFreeAb.mk_eq_zero hB) x)
      exact congrArg (Quot.mk _) (h_rel_zero _)
    · -- otherwise the ring has a maximal ideal; the value `n` of the constant there is `0`
      obtain ⟨m, hm, -⟩ := exists_le_maximal (I.ideal (φ.obj B)) hB
      have h_cast : (n : ZMod ℓ) = 0 :=
        congrArg (fun t ↦ t.val.down.toFun ⟨m, hm.isPrime⟩) (hf.resolve_right hB)
      obtain ⟨r, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h_cast
      refine (eq_zero_iff _).2 ⟨r • relFreeAb.mk (I.topLocus.whisker φ) ⟨⟩, ?_⟩
      -- both sides are `ℓ * r` times the generator at `B`, which `φ.map f` fixes
      have h_map : (relFreeAb I.topLocus).map (φ.map f.down)
          (relFreeAb.mk (I.topLocus.whisker φ) ⟨⟩) = relFreeAb.mk (I.topLocus.whisker φ) ⟨⟩ := rfl
      simp [mul_smul, h_map]
  · -- Cokernel: a locally constant function is constant near each maximal ideal, and constants
    -- are in the image.
    have h_loc : IsZariskiLocallyTop (ringOf g) (zeroSection (abCoker I.constToZeros)) := by
      rintro c ⟨⟨s : locConstAlong g c⟩⟩ m hm
      obtain ⟨a, ha, h_const⟩ := exists_locConst_eq_const s ⟨m, hm.isPrime⟩
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (s.down.toFun ⟨m, hm.isPrime⟩)
      refine ⟨a, ha, fun B f hf ↦ (eq_zero_iff _).2 ⟨_, (I.constToZeros_zsmul_mk B n).trans ?_⟩⟩
      rw [hn]
      exact congrArg _ (h_const B f hf).symm
    exact (hF (h_loc.whisker φ)).preimage _

end Theories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.SubringSplitting
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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
/-- Let `K` be algebraically closed, `γ : D →+* K` a ring map, `J` an ideal of `D`, `ℓ` a prime
invertible in `D`, and divisibility in `D` total (`PreValuationRing D`). Let `B` be an absolutely
integrally closed subring of `K` containing the image of `γ` (`absIntegrallyClosedSubrings γ`) that
is not a valuation ring of `K`. Then there are such rings `B₁`, `B₂`, strictly larger than `B` and
generating `B₃`, with every valuation ring of `K` over `B` containing one of them (`IsSplitting`),
such that `0 → C B → C B₁ × C B₂ → C B₃ → 0` is exact. Here `C S` is the group of locally constant
functions `Spec (S / J S) → ZMod ℓ`, the first map is the pair of pull-backs and the second is their
difference. -/
lemma absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact [IsAlgClosed K]
    [PreValuationRing D] (hℓ : IsUnit (ℓ : D)) (B : absIntegrallyClosedSubrings γ)
    (hB : ¬∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    ∃ (B₁ B₂ B₃ : absIntegrallyClosedSubrings γ) (h_split : IsSplitting B B₁ B₂ B₃),
      IsMayerVietorisExact (quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩)
        h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le := by
  -- Choose `t` with `t, t⁻¹ ∉ B`, in one of the cases that `exists_eq_locConstSpec_map_sub_map`
  -- allows. Let `B₁`, `B₂` be the integral closures of `B[t]` and `B[t⁻¹]`, and `B₃` the ring they
  -- generate. The spectra of `B₁`, `B₂` modulo `J` cover that of `B`, which gives exactness on the
  -- left; `exists_eq_basicOpen_of_isClopen_of_preimage_eq` gives it in the middle and
  -- `exists_eq_locConstSpec_map_sub_map` on the right.
  have hB_aic : IsAbsIntegrallyClosed B.val := absIntegrallyClosedSubrings.isAbsIntegrallyClosed B
  obtain ⟨t, ht, ht_inv, h_case⟩ : ∃ t : K, t ∉ B.val ∧ t⁻¹ ∉ B.val ∧
      ((∃ b : B.val, b * (1 - t) = 1 ∧ IsLineChartCase (extendedIdeal J γ B) b) ∨
        IsAbsIntegrallyClosedLocal B.val) :=
    hB_aic.exists_notMem_and_inv_notMem (extendedIdeal J γ B) hB
  have ht_ne : t ≠ 0 := (ne_of_mem_of_not_mem (zero_mem B.val) ht).symm
  let S₁ : Subring K := integralClosureAdjoin B.val t
  let S₂ : Subring K := integralClosureAdjoin B.val t⁻¹
  let S₃ : Subring K := S₁ ⊔ S₂
  let t₁ : S₁ := ⟨t, mem_integralClosureAdjoin B.val t⟩
  let t₂ : S₂ := ⟨t⁻¹, mem_integralClosureAdjoin B.val t⁻¹⟩
  have hS₁_aic : IsAbsIntegrallyClosed S₁ := isAbsIntegrallyClosed_integralClosureAdjoin B.val t
  have hS₂_aic : IsAbsIntegrallyClosed S₂ := isAbsIntegrallyClosed_integralClosureAdjoin B.val t⁻¹
  -- The inclusions as algebras; `S₃` is a localisation of each of `S₁`, `S₂`.
  have hB_le₁ : Fact (B.val ≤ S₁) := ⟨le_integralClosureAdjoin B.val t⟩
  have hB_le₂ : Fact (B.val ≤ S₂) := ⟨le_integralClosureAdjoin B.val t⁻¹⟩
  have h_le₁₃ : Fact (S₁ ≤ S₃) := ⟨le_sup_left⟩
  have h_le₂₃ : Fact (S₂ ≤ S₃) := ⟨le_sup_right⟩
  have hB_le₃ : Fact (B.val ≤ S₃) := ⟨hB_le₁.out.trans h_le₁₃.out⟩
  have h_away₁ : Away t₁ S₃ :=
    hS₁_aic.isLocalization_away t₁ (h_le₂₃.out t₂.prop) (mul_inv_cancel₀ ht_ne)
      fun _ hU h_mem ↦ sup_le hU (integralClosureAdjoin_le_iff.mpr ⟨hB_le₁.out.trans hU, h_mem⟩)
  have h_away₂ : Away t₂ S₃ :=
    hS₂_aic.isLocalization_away t₂ (h_le₁₃.out t₁.prop) (inv_mul_cancel₀ ht_ne)
      fun _ hU h_mem ↦ sup_le (integralClosureAdjoin_le_iff.mpr ⟨hB_le₂.out.trans hU, h_mem⟩) hU
  let B₁ : absIntegrallyClosedSubrings γ := ⟨S₁, (range_le B).trans hB_le₁.out, hS₁_aic⟩
  let B₂ : absIntegrallyClosedSubrings γ := ⟨S₂, (range_le B).trans hB_le₂.out, hS₂_aic⟩
  let B₃ : absIntegrallyClosedSubrings γ := ⟨S₃, (range_le B).trans hB_le₃.out,
    hS₁_aic.of_isLocalization (.powers t₁)⟩
  have h_split : IsSplitting B B₁ B₂ B₃ :=
    isSplitting_of_integralClosureAdjoin ht ht_inv rfl rfl rfl
  -- The hypotheses of `exists_eq_basicOpen_of_isClopen_of_preimage_eq` and
  -- `exists_eq_locConstSpec_map_sub_map`.
  have h_mul : algebraMap S₁ S₃ t₁ * algebraMap S₂ S₃ t₂ = 1 := Subtype.ext (mul_inv_cancel₀ ht_ne)
  have h_cases : (∃ b : B.val, algebraMap B.val S₁ b * (1 - t₁) = 1 ∧
        (algebraMap B.val S₂ b - 1) * (t₂ - 1) = 1 ∧ Away b S₁ ∧
        IsLineChartCase (extendedIdeal J γ B) b) ∨
      IsAbsIntegrallyClosedLocal B.val := by
    refine h_case.imp_left fun ⟨b, (hb : b * (1 - t) = 1), hb_case⟩ ↦ ?_
    have hb_sub : (b.val - 1) * (t⁻¹ - 1) = 1 := by
      field_simp
      linear_combination hb
    -- `S₁ = B[1 / b]`, since `b⁻¹ = 1 - t`.
    have h_away : Away b S₁ := hB_aic.isLocalization_away_integralClosureAdjoin (h := hB_le₁) b hb
    exact ⟨b, Subtype.ext hb, Subtype.ext hb_sub, h_away, hb_case⟩
  -- the extensions of `J B` to `S₁`, `S₂`, `S₃` are `J B₁`, `J B₂`, `J B₃`
  have h_ideal₁ : (extendedIdeal J γ B).map (algebraMap B.val S₁) = extendedIdeal J γ B₁ :=
    map_extendedIdeal J γ h_split.lt_left.le
  have h_ideal₂ : (extendedIdeal J γ B).map (algebraMap B.val S₂) = extendedIdeal J γ B₂ :=
    map_extendedIdeal J γ h_split.lt_right.le
  have h_ideal₃ : (extendedIdeal J γ B).map (algebraMap B.val S₃) = extendedIdeal J γ B₃ :=
    map_extendedIdeal J γ (h_split.lt_left.le.trans h_split.left_le)
  -- `J B₁` and `J B₂` map into `J B₃`
  have h_le₁ : extendedIdeal J γ B₁ ≤ (extendedIdeal J γ B₃).comap (algebraMap S₁ S₃) :=
    map_le_of_le_comap le_comap_map
  have h_le₂ : extendedIdeal J γ B₂ ≤ (extendedIdeal J γ B₃).comap (algebraMap S₂ S₃) :=
    map_le_of_le_comap le_comap_map
  -- `S₃` is integral over `B[t, t⁻¹]`
  have h_integral (x : S₃) :
      IsIntegral (Algebra.adjoin B.val {algebraMap S₁ S₃ t₁, algebraMap S₂ S₃ t₂}) x :=
    isIntegral_adjoin_pair_of_le_sup (algebraMap S₁ S₃ t₁) (algebraMap S₂ S₃ t₂) le_rfl x
  -- an element of `K` that lies in `S₁` and in `S₂` lies in `B`
  have h_onto (x : S₁) (y : S₂) (hxy : algebraMap S₁ S₃ x = algebraMap S₂ S₃ y) :
      (x, y) ∈ Set.range (algebraMap B.val (S₁ × S₂)) :=
    mem_range_algebraMap_prod_of_inf_eq h_split.inf_eq x y hxy
  refine ⟨B₁, B₂, B₃, h_split,
    { eq_zero := h_split.eq_zero_of_map_eq_zero J
      exists_glue := h_split.exists_map_eq_and_map_eq J fun X₁ X₂ hX₁ hX₂ h_eq ↦ ?_
      exists_eq_sub := exists_eq_locConstSpec_map_sub_map (extendedIdeal J γ B) t₁ t₂ h_mul
        h_integral (isUnit_natCast_of_isUnit hℓ B) h_cases (exists_mem_extendedIdeal_dvd J γ B)
        h_ideal₁ h_ideal₂ h_ideal₃ h_le₁ h_le₂ }⟩
  -- Compatible clopens of the two charts are the basic opens of one `k ∈ B`.
  obtain ⟨k, hkX₁, hkX₂⟩ : ∃ k : B.val,
      X₁ = (basicOpen (algebraMap B.val (S₁ ⧸ extendedIdeal J γ B₁) k)).carrier ∧
      X₂ = (basicOpen (algebraMap B.val (S₂ ⧸ extendedIdeal J γ B₂) k)).carrier :=
    exists_eq_basicOpen_of_isClopen_of_preimage_eq (extendedIdeal J γ B) t₁ t₂ h_mul h_integral
      h_onto
      (exists_mem_extendedIdeal_dvd J γ B) h_ideal₁ h_ideal₂ h_ideal₃ h_le₁ h_le₂ hX₁ hX₂ h_eq
  exact ⟨(basicOpen (mk (extendedIdeal J γ B) k)).carrier, isOpen_basicOpen, hkX₁, hkX₂⟩

end New.Variety

end SubringSplitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.Theorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Let `D` be absolutely integrally closed, with one of any two elements dividing the other. Let
`s : Y → h_D`, let `z` be a valuative lift of `ξ ∈ Y(P)`, let `q` be a maximal ideal of `P` and `J`
a prime ideal of `D`. Places are taken of `P` over `D` via the map `D → P` given by `s` at `ξ`. If
`B` is a valuation ring of the residue field at `q`, the places that are finite on `B` and kill `J`
have the cohomology of the test ring `B / J B`: the map `v` to `h_{B / J B}`, which sends the class
of the residue of `t` to the value of the place at `t` (as `ResiduePlace.valueMap` does), is acyclic
over `Λ`. -/
lemma New.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem {Λ : Ab} {Y : PointFunctor}
    {D P : CommRingCat}
    [IsAbsIntegrallyClosed D] [PreValuationRing D] {s : Y ⟶ reprBy D} {ξ : Y.obj P}
    {z : ValuativeLift s ξ} {q : Ideal P} [hq : q.IsMaximal] {J : Ideal D} [hJ : J.IsPrime]
    {B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)}
    (hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val)
    {v : (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B)}
    (hv : ∀ {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
      (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
        baseRingMap (B := C) v x (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c) :
    IsAcyclicOver (mapOnTests v) Λ := by
  have h_alg : ∀ (q' : Ideal P) [q'.IsPrime], IsAlgClosed _ := z.isAlgClosed_residueField
  let j : ResiduePlace (baseRingMap s ξ) :=
    ⟨⟨q, hq.isPrime⟩, ⟨B.val, hB⟩, fun d ↦ B.prop.1 ⟨d, rfl⟩⟩
  -- `J B` is radical: if `x ^ 2 ∈ J B`, then `x ^ 2` is divisible by the image of some `c ^ 2 ∈ J`,
  -- so `x` is divisible by the image of `c`, and `c ∈ J`.
  have h_rad : (extendedIdeal J _ B).IsRadical := by
    refine (Ideal.isRadical_iff_pow_one_lt 2 .refl).mpr fun x hx ↦ ?_
    obtain ⟨a, ha, hdvd⟩ := exists_map_dvd_of_mem_map hx
    obtain ⟨c, rfl⟩ : ∃ c : D, c ^ 2 = a := IsAbsIntegrallyClosed.exists_pow_eq 2 a
    rw [map_pow] at hdvd
    refine mem_of_dvd _ ?_ (mem_map_of_mem _ (hJ.isRadical ⟨2, ha⟩))
    exact (IsIntegrallyClosed.pow_dvd_pow_iff (R := j.valuationSubring) two_ne_zero).mp hdvd
  -- So `B / J B` is a test ring, and it remains to see that it represents the functor on tests.
  refine .of_bijective ((isTest_of_preValuationRing (A := j.valuationSubring)).quotient h_rad)
    fun {C} ↦ ?_
  let π : CommRingCat.of B.val ⟶ .of (B.val ⧸ extendedIdeal J _ B) := ofHom (Ideal.Quotient.mk _)
  let T : CommRingCat ⥤ Type 1 := (placesFiniteOn z J B.val).toFunctor
  -- The point given by the place `j` and a map `φ` on `B` has the values `φ` on `B`.
  have h_val {C : CommRingCat} {φ : CommRingCat.of j.valuationSubring ⟶ C} {x : T.obj C}
      (hx : x.val.val = ⟨⟦j.projHom ≫ φ⟧⟩) : π ≫ baseRingMap v x = φ := by
    ext ⟨y, hy⟩
    obtain ⟨t, rfl⟩ := q.algebraMap_residueField_surjective y
    refine hv hy ?_
    rw [hx]
    exact j.mem_fractionGraph_projHom t hy
  -- The inverse sends `φ : B / J B ⟶ C` to the image of the universal point `x₀`.
  let x₀ : T.obj (.of (B.val ⧸ extendedIdeal J _ B)) := by
    refine ⟨⟨⟨⟦j.projHom ≫ π⟧⟩, projHom_mem_killingPlaces j π⟩, fun a ha ↦ ?_, ?_⟩
    · -- The value of the place at `a ∈ J` is the class of the image of `a` modulo `J B`, so `0`.
      refine (placeGraph_unique (baseRingMap_mem_placeGraph a) ?_).trans
        (mk_ker.ge (mem_map_of_mem _ ha))
      apply mem_fractionGraph_projHom
    · exact q.algebraMap_residueField_surjective.forall.mpr fun t ht ↦
        ⟨⟨_, j.mem_fractionGraph_projHom t ht⟩, rfl⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun φ ↦ T.map φ.down x₀, fun x ↦ Subtype.ext (Subtype.ext ?_), fun φ ↦ ?_⟩
  · -- The space of places is separated: compare in each local ring of `C`, where the image `y`
    -- of `x` is given by the place `j` and some `φ`.
    let loc (m : MaximalSpectrum C.obj) :
        CommRingCat.of C.obj ⟶ CommRingCat.of (Localization.AtPrime m.asIdeal) :=
      ofHom (algebraMap C.obj (Localization.AtPrime m.asIdeal))
    refine isProperOver_placeSpace.ext_of_jointly_injective loc
      (fun c hc ↦ eq_zero_of_localization c fun m hm ↦ hc ⟨m, hm⟩) fun m ↦ ?_
    let y := T.map (loc m) x
    obtain ⟨φ, hφ⟩ : ∃ φ, y.val.val = ⟨⟦j.projHom ≫ φ⟧⟩ :=
      exists_eq_projHom_comp_of_le_finiteValueSubring y.val.prop j.valuationSubring j.base_mem
        y.prop.2
    -- The rewrite is done in `hφ` rather than in the goal, where it is slow to elaborate.
    rw [← h_val hφ, baseRingMap_map] at hφ
    exact hφ.symm
  · -- The image of `x₀` under `φ` has the values `π ≫ φ` on `B`, and `π` is surjective.
    have h_comp : π ≫ baseRingMap v (T.map φ.down x₀) = π ≫ φ.down := h_val (φ := π ≫ φ.down) rfl
    exact down_injective (hom_ext (ringHom_ext (congrArg Hom.hom h_comp :)))

section ValueMaps

variable {Λ : Ab} {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P}
  {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal] {J : Ideal D}

/-- If every valuation ring over `B` contains `B₁` or `B₂`, then among the places that are finite on
`B` and kill `J`, those that are finite on `B₁` or on `B₂` are dense (coefficients `Λ`). -/
lemma New.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting
    [IsAlgClosed q.ResidueField]
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃) :
    IsCohomDense (locConstCoeff Λ)
      (((placesFiniteOn z J B₁.val ⊔ placesFiniteOn z J B₂.val).preimage
        (placesFiniteOn z J B.val).ι).whisker testIncl) := by
  -- A place on a valuation ring lies in the piece for `B₁` (`true`) or for `B₂` (`false`).
  refine .of_affine_cover
    (V := fun b ↦ (placesFiniteOn z J (cond b B₁.val B₂.val)).preimage (placesFiniteOn z J B.val).ι)
    (fun _ ↦ isRelAffine_placesFiniteOn.preimage _) fun _C x ↦ ?_
  obtain ⟨hx_zero, hx_finite⟩ := x.prop
  obtain hx | hx := h_split.le_or_le ⟨_, finiteValueSubring_mem_or_inv_mem _⟩ hx_finite
  exacts [⟨true, by tauto, hx_zero, hx⟩, ⟨false, by tauto, hx_zero, hx⟩]

/-- The step of the downward induction in `ResiduePlace.exists_isAcyclicOver_placesFiniteOn` at a
ring `B` that splits into `B₁` and `B₂` (`IsSplitting`: both strictly contain `B`, and every
valuation ring containing `B` contains one of them), which generate `B₃`, such that the locally
constant functions on the spectra modulo `J` form an exact Mayer–Vietoris sequence. Let `v` be value
maps as in `ResiduePlace.antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq`, and suppose that
over `B₃` the comparison map `locConstClass` is injective in degree `0` and surjective in every
degree below `n`. Then a class `y` of degree `n` (coefficients `Λ`) over `B` whose restrictions to
`B₁` and `B₂` come from locally constant functions comes from a locally constant function itself. -/
lemma New.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting
    [IsAlgClosed q.ResidueField]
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
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃)
    (h_exact : IsMayerVietorisExact (quotientFunctor J _ ⋙ locConstSpec Λ)
      h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le)
    (n : ℕ) (h_inj₃ : Function.Injective (locConstClass (Λ := Λ) (mapOnTests (v B₃)) 0))
    (h_surj₃ : ∀ m < n, Function.Surjective (locConstClass (Λ := Λ) (mapOnTests (v B₃)) m))
    (y : (TestCohomology.antitoneFamily h_anti Λ n).obj B)
    (h_above₁ : ∃ f₁ : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B₁,
      locConstClass (mapOnTests (v B₁)) n f₁ =
        (TestCohomology.antitoneFamily h_anti Λ n).map h_split.lt_left.le.hom y)
    (h_above₂ : ∃ f₂ : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B₂,
      locConstClass (mapOnTests (v B₂)) n f₂ =
        (TestCohomology.antitoneFamily h_anti Λ n).map h_split.lt_right.le.hom y) :
    ∃ f : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B,
      locConstClass (mapOnTests (v B)) n f = y := by
  -- Find `f` over `B` with the same classes over `B₁` and `B₂` as the restrictions of `y`; then
  -- `y` and the class of `f` are equal by Mayer–Vietoris for the places finite on `B₁`, `B₂`.
  let γ : D →+* q.ResidueField := (algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom
  let LC : absIntegrallyClosedSubrings γ ⥤ Ab := quotientFunctor J γ ⋙ locConstSpec Λ
  -- `σ B'` is the value map `v B'` on test rings.
  let σ (B' : absIntegrallyClosedSubrings γ) := mapOnTests (v B')
  let Coh := TestCohomology.antitoneFamily h_anti Λ
  have h_nat (m : ℕ) {B' B'' : absIntegrallyClosedSubrings γ} (l : B' ⟶ B'') (f : LC.obj B') :
      (Coh m).map l (locConstClass (σ B') m f) = locConstClass (σ B'') m (LC.map l f) :=
    antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq hv h_anti m l f
  obtain ⟨l₁, l₂⟩ : B ≤ B₁ ∧ B ≤ B₂ := ⟨h_split.lt_left.le, h_split.lt_right.le⟩
  obtain ⟨h₁, h₂⟩ : B₁ ≤ B₃ ∧ B₂ ≤ B₃ := ⟨h_split.left_le, h_split.right_le⟩
  obtain ⟨f₁, hf₁⟩ := h_above₁
  obtain ⟨f₂, hf₂⟩ := h_above₂
  -- A function `f` over `B` with the same classes as `f₁`, `f₂`: in degree `0` they agree over `B₃`
  -- by injectivity and glue; in higher degree `locConstClass` is zero.
  obtain ⟨f, hff₁, hff₂⟩ : ∃ f : LC.obj B,
      locConstClass (σ B₁) n (LC.map l₁.hom f) = locConstClass (σ B₁) n f₁ ∧
        locConstClass (σ B₂) n (LC.map l₂.hom f) = locConstClass (σ B₂) n f₂ := by
    cases n
    · -- Both functions have the class of the restriction of `y` to `B₃`.
      have h_agree : LC.map h₁.hom f₁ = LC.map h₂.hom f₂ := by
        apply h_inj₃
        calc locConstClass (σ B₃) 0 (LC.map h₁.hom f₁)
            = (Coh 0).map h₁.hom (locConstClass (σ B₁) 0 f₁) := (h_nat 0 h₁.hom f₁).symm
          _ = (Coh 0).map h₂.hom (locConstClass (σ B₂) 0 f₂) := by
            rw [hf₁, hf₂, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
            rfl
          _ = locConstClass (σ B₃) 0 (LC.map h₂.hom f₂) := h_nat 0 h₂.hom f₂
      exact (h_exact.exists_glue f₁ f₂ h_agree).imp fun f hf ↦
        ⟨congrArg _ hf.left, congrArg _ hf.right⟩
    · exact ⟨0, rfl, rfl⟩
  -- The class of `f` and `y` have the same restrictions, so they are equal by Mayer–Vietoris.
  have h_res₁ : (Coh n).map l₁.hom (locConstClass (σ B) n f) = (Coh n).map l₁.hom y :=
    (h_nat n l₁.hom f).trans (hff₁.trans hf₁)
  have h_res₂ : (Coh n).map l₂.hom (locConstClass (σ B) n f) = (Coh n).map l₂.hom y :=
    (h_nat n l₂.hom f).trans (hff₂.trans hf₂)
  refine ⟨f, (TestCohomology.mayer_vietoris_injective (h_anti l₁) (h_anti l₂) ?_ n
    (T := placesFiniteOn z J B₃.val) ?_).left ?_ (Prod.ext h_res₁ h_res₂)⟩
  · exact isCohomDense_placesFiniteOn_sup_of_isSplitting h_split
  · exact placesFiniteOn_eq_inf_of_isSplitting h_split
  · -- In lower degrees a class over `B₃` comes from a function, which is a difference.
    refine fun m hm ↦ (h_surj₃ m hm).forall.mpr fun g ↦ ?_
    obtain ⟨g₁, g₂, hg⟩ : ∃ (g₁ : LC.obj B₁) (g₂ : LC.obj B₂),
        g = LC.map h₁.hom g₁ - LC.map h₂.hom g₂ := h_exact.exists_eq_sub g
    refine ⟨locConstClass (σ B₁) m g₁, locConstClass (σ B₂) m g₂, ?_⟩
    rw [hg, _root_.map_sub, ← h_nat, ← h_nat]
    rfl

end ValueMaps

/-- Let `D` be absolutely integrally closed, with one of any two elements dividing the other and the
prime `ℓ` invertible in `D`. Let `s : Y → h_D`, let `z` be a valuative lift of `ξ ∈ Y(P)`, let `q`
be a maximal ideal of `P` and `J` a prime ideal of `D`. For every absolutely integrally closed
subring `B` of the residue field at `q` containing the image of `D`, the places of `P` over `D`
vanishing on `q` that are finite on `B` and kill `J` have the cohomology of `B / J B`. That is,
there is a map `σ` from them to `h_{B / J B}` on test rings that is acyclic over `ZMod ℓ`, so their
cohomology vanishes in positive degrees and in degree `0` consists of the locally constant functions
on the spectrum of `B / J B`. -/
lemma New.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn {ℓ : ℕ} [ThePrime ℓ]
  {Y : PointFunctor}
    {D P : CommRingCat} [IsAbsIntegrallyClosed D] [PreValuationRing D] {s : Y ⟶ reprBy D}
      {ξ : Y.obj P}
    (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : D)) {q : Ideal P} [q.IsMaximal] (J : Ideal D)
    [J.IsPrime] (B : absIntegrallyClosedSubrings
      ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)) :
    ∃ σ : ((placesFiniteOn z J B.val).whisker testIncl).toFunctor ⟶
        testIncl ⋙ reprBy ((quotientFunctor J _).obj B),
      IsAcyclicOver σ ⟨ZMod ℓ⟩ := by
  -- Downward induction on `B` by Zorn's lemma: either `B` is a valuation ring, or it splits into
  -- two larger rings `B₁`, `B₂` and Mayer–Vietoris applies.
  have h_alg : ∀ (q : Ideal P) [q.IsPrime], IsAlgClosed q.ResidueField := z.isAlgClosed_residueField
  let γ : D →+* q.ResidueField := (algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom
  let LC : absIntegrallyClosedSubrings γ ⥤ Ab := quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩
  -- `v B` is the value map of `B`, with its values at residues given by `hv`.
  let v (B : absIntegrallyClosedSubrings γ) := valueMap z J B
  have hv : ∀ (B : absIntegrallyClosedSubrings γ) {C : CommRingCat}
    {x : (placesFiniteOn z J B.val).toFunctor.obj C}
      {t : P} {c : C} (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
      baseRingMap (B := C) (v B) x (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c :=
    baseRingMap_valueMap_mk
  let σ (B : absIntegrallyClosedSubrings γ) :
      ((placesFiniteOn z J B.val).whisker testIncl).toFunctor ⟶
        testIncl ⋙ reprBy ((quotientFunctor J γ).obj B) :=
    mapOnTests (v B)
  refine ⟨σ B, ?_⟩
  have h_anti : Antitone fun B : absIntegrallyClosedSubrings γ ↦ placesFiniteOn z J B.val :=
    -- A place that is finite on a ring is finite on every smaller ring.
    antitone_const.inf fun B B' hBB' _C _y hy ↦ (show B.val ≤ B'.val from hBB').trans hy
  -- `Coh n` sends `B` to the cohomology in degree `n` of the places for `B`.
  let Coh := TestCohomology.antitoneFamily h_anti ⟨ZMod ℓ⟩
  have h_nat (n : ℕ) {B B' : absIntegrallyClosedSubrings γ} (l : B ⟶ B') (f : LC.obj B) :
      (Coh n).map l (locConstClass (σ B) n f) = locConstClass (σ B') n (LC.map l f) :=
    antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq hv h_anti n l f
  -- Both sides turn the union of a directed family into a colimit, so by
  -- downward induction (`injective_of_isFilteredColimit_of_map_eq_zero` and
  -- `surjective_of_isFilteredColimit_of_exists_lift`) it is enough to treat an element over `B`
  -- whose images over all strictly larger rings vanish (injectivity) or lift (surjectivity).
  have h_colim (n : ℕ) {c : Set (absIntegrallyClosedSubrings γ)} [IsDirectedOrder c]
    [hne : Nonempty c] :
      ∃ m : Limits.Cocone (Subtype.mono_coe fun B : absIntegrallyClosedSubrings γ ↦ B ∈ c).functor,
        IsFilteredColimit (LC.mapCocone m) ∧ IsFilteredColimit ((Coh n).mapCocone m) := by
    -- The cocone point is the union of `c` (`hm_pt`).
    obtain ⟨m, hm_pt, hm_colim⟩ := exists_cocone_iSup (Λ := ⟨ZMod ℓ⟩) J c
    refine ⟨m, hm_colim, (isProperOver_placeSpace.isCohomContinuous.of_isRelAffine
      (isRelAffine_killingPlaces q)).isFilteredColimit_antitoneFamily h_anti
      (fun _ ↦ isRelAffine_placesFiniteOn) fun hx ↦ ?_⟩
    exact ⟨(hx hne.some).1, hm_pt.trans_le (iSup_le fun B ↦ (hx B).2)⟩
  have h_inj : ∀ B : absIntegrallyClosedSubrings γ,
    Function.Injective (locConstClass (Λ := ⟨ZMod ℓ⟩) (σ B) 0) := by
    refine injective_of_isFilteredColimit_of_map_eq_zero (h_nat 0) (h_colim 0)
      fun B f hf h_above ↦ ?_
    by_cases hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val
    · obtain ⟨h_inj_B, -⟩ : IsAcyclicOver (σ B) ⟨ZMod ℓ⟩ :=
        isAcyclicOver_of_mem_or_inv_mem hB (hv B)
      exact (injective_iff_map_eq_zero _).mp h_inj_B f hf
    · obtain ⟨B₁, B₂, B₃, h_split, h_exact⟩ := exists_isSplitting_isMayerVietorisExact J γ hℓ B hB
      exact h_exact.eq_zero f (h_above B₁ h_split.lt_left) (h_above B₂ h_split.lt_right)
  -- Surjectivity, by strong induction on the degree.
  refine ⟨h_inj B, fun n ↦ ?_⟩
  induction n using Nat.strongRecOn generalizing B with | ind n ih => ?_
  refine surjective_of_isFilteredColimit_of_exists_lift (h_nat n) (h_colim n)
    (fun B y h_above ↦ ?_) B
  by_cases hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val
  · obtain ⟨-, h_surj_B⟩ : IsAcyclicOver (σ B) ⟨ZMod ℓ⟩ := isAcyclicOver_of_mem_or_inv_mem hB (hv B)
    exact h_surj_B n y
  · obtain ⟨B₁, B₂, B₃, h_split, h_exact⟩ := exists_isSplitting_isMayerVietorisExact J γ hℓ B hB
    exact exists_locConstClass_eq_of_isSplitting hv h_anti h_split h_exact n (h_inj B₃)
      (fun m hm ↦ ih m hm B₃) y (h_above B₁ h_split.lt_left) (h_above B₂ h_split.lt_right)

/-- Proper base change for the places `killingPlaces z q` that vanish on a maximal ideal `q` of `P`.
Let `A` be an absolutely integrally closed local domain in which of any two elements one divides the
other and the prime `ℓ` is invertible; let `s : Y → h_A` and let `z` be a valuative lift of
`ξ ∈ Y(P)`. Then the inclusion into `killingPlaces z q` of those of its places that lie over the
closed fibre of `Y` (the points whose structure map kills the maximal ideal of `A`) induces
isomorphisms on cohomology with coefficients `ZMod ℓ` on test rings. -/
lemma New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces {ℓ : ℕ} [ThePrime ℓ]
    {A : Type} [CommRing A]
    [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {Y : PointFunctor} {P : CommRingCat}
    {s : Y ⟶ reprBy ⟨A⟩}
    {ξ : Y.obj P} (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : A)) (q : Ideal P) [q.IsMaximal] :
    IsTestCohomEquiv ⟨ZMod ℓ⟩
      ((killingPlaces z q).fromPreimage
        ((zeroPoints s (maximalIdeal A)).preimage (placeSpaceMap z)).ι) := by
  -- Apply `exists_isAcyclicOver_placesFiniteOn` to the image `B` of `A` in the residue field, on
  -- which every place is finite, with `J = ⊥` (all places) and `J` the maximal ideal (the closed
  -- fibre).
  let γ := (algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom
  have h_surj : Function.Surjective γ.rangeRestrict := γ.rangeRestrict_surjective
  let B : absIntegrallyClosedSubrings γ := ⟨γ.range, le_rfl, .of_surjective h_surj⟩
  let T (J : Ideal A) := (placesFiniteOn z J B.val).whisker testIncl
  have h_all (C : CommRingCat) (x : (killingPlaces z q).toFunctor.obj C) :
      x ∈ placesFiniteOn z ⊥ B.val C :=
    ⟨by simp [zeroPoints], fun _ ⟨d, hd⟩ ↦ ⟨⟨_, baseRingMap_mem_placeGraph d⟩, hd⟩⟩
  obtain ⟨σ_bot, h_bot⟩ := exists_isAcyclicOver_placesFiniteOn z hℓ ⊥ B
  obtain ⟨σ_max, h_max⟩ := exists_isAcyclicOver_placesFiniteOn z hℓ (maximalIdeal A) B
  -- Both quotients of `B` are domains, so both functors have the cohomology of a point.
  have h_prime_bot : (extendedIdeal ⊥ γ B).IsPrime := by simp [isPrime_bot]
  have h_prime_max : (extendedIdeal (maximalIdeal A) γ B).IsPrime :=
    map_isPrime_of_surjective h_surj (le_maximalIdeal (ker_ne_top _))
  have h_le : T (maximalIdeal A) ≤ T ⊥ := fun _C x _hx ↦ h_all _ x
  have h_eqv : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) (freeAb.map (homOfLe h_le)) :=
    h_bot.isCohomEquiv (isDomain _) (isDomain _) _ h_max
  have h_top : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) (freeAb.map (T ⊥).ι) :=
    IsCohomDense.isCohomEquiv (.of_top_le fun _C x _hx ↦ h_all _ x)
  -- The map in question is injective with image `T (maximalIdeal A)`.
  refine (isCohomEquiv_iff_range (hg := mono_of_app_injective ?_) (U := T (maximalIdeal A)) ?_).mpr
    ?_
  · -- A point of the preimage is a place with a property, so the inclusion is injective.
    rintro _ ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ⟨⟩
    rfl
  · ext C x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.prop, (h_all _ _).right⟩
    · rintro ⟨hx_zero, -⟩
      exact ⟨⟨⟨x.val, hx_zero⟩, x.prop⟩, rfl⟩
  · -- The inclusion of `T (maximalIdeal A)` factors through `T ⊥`; both factors are equivalences.
    rw [← homOfLe_ι h_le, Functor.map_comp]
    exact h_eqv.comp_iff.mpr h_top

/-- Proper base change for the space of places of `z`, which is the source of `placeSpaceMap z`. Let
`A` be an absolutely integrally closed local domain in which one of any two elements divides the
other and the prime `ℓ` is a unit; let `s : Y → h_A` and let `z` be a valuative lift of `ξ ∈ Y(P)`.
Then the inclusion of the preimage of the closed fibre of `Y` (the points where the maximal ideal of
`A` maps to `0`) into the space of places induces isomorphisms on cohomology with coefficients
`ZMod ℓ` on test rings. -/
lemma New.Variety.ResiduePlace.isTestCohomEquiv_closedFibre {ℓ : ℕ} [ThePrime ℓ] {A : Type}
    [CommRing A]
    [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {Y : PointFunctor} {P : CommRingCat}
    {s : Y ⟶ reprBy ⟨A⟩} {ξ : Y.obj P} (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : A)) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ ((zeroPoints s (maximalIdeal A)).preimage (placeSpaceMap z)).ι := by
  have hW : IsProperOver (placeSpaceMap z ≫ s) := isProperOver_placeSpace
  -- The family `killingPlaces z a` behaves like zero loci, which leaves two claims: the pieces for
  -- `e` and `1 - e`, `e` idempotent, are dense together, and the result holds over each proper
  -- ideal `q` that contains `e` or `1 - e` for every such `e`.
  refine IsTestCohomEquiv.of_connected
    (hW.isCohomContinuous.of_isRelAffine ((isRelAffine_zeroPoints s _).preimage _))
    hW.isCohomContinuous _ (isZeroLocusFamily_killingPlaces z) (fun e he ↦ ?_) fun q hq_ne hq ↦ ?_
  · -- A point in a valuation ring is given by a place `j`, whose prime contains `e` or `1 - e`.
    refine .of_affine_cover (V := fun b ↦ killingPlaces z (span {cond b e (1 - e)}))
      (fun _ ↦ isRelAffine_killingPlaces _) fun O x ↦ ?_
    obtain ⟨j, φ, -, hx⟩ := exists_isLocalHom_eq_projHom_comp x
    have hxj : x ∈ killingPlaces z j.prime.asIdeal ⟨O⟩ := by
      rw [hx j.valuationSubring j.base_mem le_rfl]
      exact projHom_mem_killingPlaces j _
    obtain ⟨b, hle⟩ : ∃ b : Bool, span {cond b e (1 - e)} ≤ j.prime.asIdeal := by
      simpa [or_comm] using j.prime.isPrime.mem_or_mem (x := e) (y := 1 - e) (by simp [he])
    refine ⟨b, ?_, fun t ht ↦ hxj t (hle ht)⟩
    -- The piece for `b` is one of the two pieces of the union.
    cases b
    exacts [fun _C _x hx ↦ Or.inr hx, fun _C _x hx ↦ Or.inl hx]
  · -- Such a `q` is maximal: for `t ∉ q` and `y * t * t = t`, the idempotent `y * t` is not in `q`,
    -- so `1 - y * t ∈ q`, and an ideal that contains `q` and `t` contains `1`.
    have hq_max : q.IsMaximal := by
      refine isMaximal_iff.mpr ⟨q.ne_top_iff_one.mp hq_ne, fun J t hqJ htq htJ ↦ ?_⟩
      obtain ⟨y, hy⟩ : ∃ y : P, y * t * t = t := z.absolutely_flat t
      have h_notMem : y * t ∉ q := fun h ↦ htq (by simpa [hy] using q.mul_mem_right t h)
      have h_idem : IsIdempotentElem (y * t) := by grind [IsIdempotentElem]
      have h_compl : 1 - y * t ∈ q := (hq (y * t) h_idem).resolve_left h_notMem
      simpa using J.add_mem (hqJ h_compl) (J.mul_mem_left y htJ)
    exact isTestCohomEquiv_closedFibre_killingPlaces z hℓ q

/-- Proper base change. Let `A` be an absolutely integrally closed local domain that is a valuation
ring (`PreValuationRing`: of any two elements one divides the other) and in which the prime `ℓ` is
invertible, and let `s : Y ⟶ reprBy A` be proper. Then the inclusion of the closed fibre of `Y` (the
points whose structure map kills the maximal ideal of `A`) into `Y` induces isomorphisms on
cohomology with coefficients in `ZMod ℓ` on test rings, in every degree. -/
lemma New.Variety.IsProperOver.proper_base_change {ℓ : ℕ} [ThePrime ℓ] {Y : CommRingCat ⥤ Type 1}
    {A : Type} [CommRing A] [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {s : Y ⟶ reprBy ⟨A⟩}
    (hs : IsProperOver s) (hℓ : IsUnit (ℓ : A)) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ (zeroPoints s (maximalIdeal A)).ι := by
  -- Induction on `r` for all proper `Y` at once, by Čech descent along the cover by places.
  -- The comparison map is that of the inclusion of the closed fibre; its type is left to the
  -- elaborator, since unifying the written-out type is slow.
  refine (show IsBijective _ (freeAbMap (Y := _ ⋙ Y) _) from
    allBijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_).eqv
  induction r generalizing Y with
  | zero =>
    -- Bijectivity up to degree `0` says nothing: no `n` has `2 * n < 0`.
    exact fun n ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    -- The space of places of `z` has dense image in `Y`; `bijectiveUpTo_of_cech_pred` needs the
    -- claim for it in all degrees and the induction hypothesis for its fibre powers over `Y`.
    obtain ⟨P, ξ, z, hdense⟩ := hs.exists_valuativeLift_hasCohomDenseImage (Λ := ⟨ZMod ℓ⟩)
    have hW : IsProperOver (placeSpaceMap z ≫ s) := isProperOver_placeSpace
    refine bijectiveUpTo_of_cech_pred (p' := mapOnTests (fromPreimage _ (placeSpaceMap z)))
      (v := mapOnTests (ι _)) rfl hdense.isCohomEquiv
      (hdense.of_preimage_le (mapOnTests (ι _)) ?_).isCohomEquiv ?_ fun m ↦ ?_
    · -- The cover stays dense on the closed fibre.
      rintro _ ⟨_, hy⟩ ⟨x, ⟨⟩⟩
      exact ⟨⟨x, hy⟩, rfl⟩
    · exact (isTestCohomEquiv_closedFibre z hℓ).bij
    -- The fibre powers of the cover are proper, so the induction hypothesis applies to them.
    -- `s'` is the structure map to `h_A` of the `m`-th fibre power of the cover.
    let s' := cech.proj (placeSpaceMap z) m 0 ≫ placeSpaceMap z ≫ s
    have h_proper_pow : IsProperOver s' := by
      induction m with
      | zero => exact hW.of_isPullback hW (.of_vert_isIso (g := 𝟙 _) ⟨rfl⟩) hW (𝟙 _) rfl
      | succ m hm => exact hW.of_isPullback hs isPullback_cech hm (𝟙 _) rfl
    -- The closed fibre of a fibre power is the fibre power of the cover of the closed fibre.
    refine (bijectiveUpTo_congr (p := 𝟙 _)
        (((zeroPoints s' (maximalIdeal A)).whisker testIncl).lift_ι _ ?_) (.of_isIso _)
        (.of_bijective fun C ↦ ?_)).mp ?_
    · rintro _ _ ⟨x, rfl⟩
      exact (x.val 0).prop
    · refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦
        ⟨fun i ↦ ⟨x.val.val i, ?_⟩, fun i j ↦ Subtype.ext (x.val.prop i j)⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      -- All coordinates of `x` have the same image in `Y`, and it lies in the closed fibre.
      have h_zero : (placeSpaceMap z).app _ (x.val.val 0) ∈ (zeroPoints s (maximalIdeal A)).obj _ :=
        x.prop
      rwa [x.val.prop 0 i] at h_zero
    · exact ih h_proper_pow

end ProperBaseChange2

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.TiltedLineFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.PerfectLine end GRHReadable.New.Variety.PerfectLine
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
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

/-- For a local ring A, the compatible family of ideals on tests over A that assigns to a test B the
ideal of B generated by the image of the maximal ideal of A. Compatible means: for a map B → B', the
ideal at B' is generated by the image of the ideal at B. -/
noncomputable def IdealFamily.ofMaximalIdeal [IsLocalRing A] :
    IdealFamily (ringOf (𝟭 (TestOver A))) where
  ideal c := (maximalIdeal A).map (algebraMap A c.1)
  map_eq f := (Ideal.map_map _ _).trans (congrArg (maximalIdeal A).map f.1.1.comp_algebraMap)

/-- For a coefficient `F` that satisfies `New.Variety.IsDetectedAtPoints`, a map `φ : V ⟶ k` of
tests that are fields induces bijections on cohomology with coefficients in `F`. -/
lemma IsDetectedAtPoints.isCohomEquiv_of_isField {F : AbFunctor D}
    (h_detect : IsDetectedAtPoints g F) (V k : TestOver A) (φ : V ⟶ k) (hV : IsField V.obj)
    (hk : IsField k.obj) :
    IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ))) :=
  h_detect.2 V k φ hV hk

/-! ## Tests over A: covering points and the projective line -/

/-- Every A-algebra B is covered by one test: there are a test c over A and an A-algebra map
B → c through which every A-algebra map from B to a test factors. Here the functor is the
inclusion `ι` of tests over A into commutative A-algebras. -/
instance TestOver.hasCoveringPoints : HasCoveringPoints (ι _ : TestOver A ⥤ CommAlg A) := by
  refine ⟨fun B _ _ ↦ ?_⟩
  -- `c` is the envelope `E B`, a test ring, made an `A`-algebra through `η : B → E B`.
  obtain ⟨E, η, hE, hfac⟩ := Envelope.exists_natTrans_isTest_and_factors
    ![(forget₂ _ CommRingCat) B]
  let := ((η (.of B)).hom.comp (algebraMap A B)).toAlgebra
  let c : TestOver A := ⟨of A (E (.of B)), hE _⟩
  let y : B ⟶ c.1 := ofHom ⟨(η (.of B)).hom, fun _ ↦ rfl⟩
  refine ⟨c, ⟨y⟩, fun c' φ ↦ ?_⟩
  -- A point `φ` of `B` in a test factors as `η ≫ ψ`, and `ψ` is a map of `A`-algebras.
  obtain ⟨ψ, hψ⟩ := hfac 0 ⟨_, c'.2⟩ ((forget₂ ..).map φ.1)
  exact ⟨⟨⟨CommAlg.homOfRingHom ψ.hom fun a ↦ congr($hψ _).trans (φ.1.1.2 a)⟩⟩,
    congr(⟨ofHom ⟨$(hψ).1, _⟩⟩)⟩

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

-- Keeps definitional checks from unfolding the Ext groups and their group structure.
seal CategoryTheory.Abelian.Ext addCommGroupH in
/-- Let `S` have flat values, let `M` be a torsion coefficient and let `v` lie in total Ext(S, M).
Take the product `v η` in total Ext(S ⊗ ℤ[ℙ¹], M), with η = `etaClass g`, and move it by
`sliceEquiv` to the category of points (c, x) of ℙ¹. The result is the restriction of `v` there
composed with `cupClass`, the product with η at the tautological point x. -/
lemma TorsionCoeff.sliceEquiv_mulClass (v : TotalH S M.functor) :
    sliceEquiv (M.mulClass (etaClass g).toTotalH v) =
      comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) v) M.cupClass.toTotalH := by
  let π : (projLineAlong g).Elements ⥤ C := elementsProj (projLineAlong g)
  let η : TotalH (freeAb (projLineAlong (π ⋙ g))) (tateModule (π ⋙ g)) :=
    (etaClass (π ⋙ g)).toTotalH
  -- Restricting along `π` and composing with the identity class is restricting along `π`.
  have h_id {N : AbFunctor C} (x : TotalH N M.functor) :
      mapThenComp (restrictAlong π) (homClass (𝟙 (π ⋙ M.functor))) x = TotalH.map (restrictAlong π)
        x :=
    comp_id
  -- Restriction to the points of the line commutes with the product by η, and η restricts to η.
  have h_res : TotalH.map (restrictAlong π) (M.mulClass (etaClass g).toTotalH v) =
      M.onElements.mulClass (S := π ⋙ S) η (TotalH.map (restrictAlong π) v) :=
    calc TotalH.map (restrictAlong π) (M.mulClass (etaClass g).toTotalH v)
      _ = M.onElements.mulClass (S := π ⋙ S) (TotalH.map (restrictAlong π) (etaClass g).toTotalH)
          (mapThenComp (restrictAlong π) (homClass (𝟙 (π ⋙ M.functor))) v) :=
        (h_id _).symm.trans (M.mulClass_naturality π M.onElements _ _ v)
      _ = M.onElements.mulClass (S := π ⋙ S) η (TotalH.map (restrictAlong π) v) :=
        congrArg₂ (fun ξ y ↦ M.onElements.mulClass (S := π ⋙ S) ξ y)
          (map_restrictAlong_etaClass ..) (h_id v)
  -- Restricting and then evaluating at the tautological point is the definition of `sliceEquiv`.
  calc sliceEquiv (M.mulClass (etaClass g).toTotalH v)
    _ = pullbackAlong (tensorPoint (freeAb.map tautologicalSection) (π ⋙ S))
        (M.onElements.mulClass (S := π ⋙ S) η (TotalH.map (restrictAlong π) v)) :=
      congrArg _ h_res
    _ = comp (TotalH.map (restrictAlong π) v) M.cupClass.toTotalH :=
      M.onElements.mulClass_eq_comp_etaAt (S := π ⋙ S) η _ rfl _

end New.Variety

end TiltedLineFormula
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators

This file develops the structure theory of `GL_n(F)` that is needed to describe representations by
their vectors of Iwahori level. Here `F` is a field with a discrete valuation and compact ring of
integers. The valuation `v` is multiplicative with values in `ℤᵐ⁰`, and `v x ≤ 1` means that `x` is
integral. The file defines the parahoric and pro-`p` Iwahori subgroups. For a complex representation
`ρ` of a group `G`, it also constructs the subrepresentation generated by a vector and the
subrepresentation of smooth vectors.

## Main definitions and results

* `New.blockParahoric`, `New.proIwahori`: parahoric subgroups and the pro-`p` Iwahori subgroup I₁.
  They are compact and open.
* `New.exists_iwasawa_bruhat`: the Iwasawa–Bruhat decomposition and the Iwahori factorisation.
* `New.iwahoriHeckeHom`: the operators `U_t` = (mean over I₁) ∘ `ρ(t)` on the I₁-fixed vectors are
  multiplicative in the dominant diagonal `t` (`New.dominantTorus`).
* `New.IsIwahoriEigen`, `New.IsExponent`: eigenvectors and eigenforms of the `U_t`. `New.torusChar`
  builds characters of the torus from characters of `Fˣ`.

Notions from other files:
* `New.IsSmoothRep`: The representation ρ is smooth: every vector is fixed by all g in some
  neighbourhood of 1.
* `New.intGL`: For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.
* `New.parabolic`: The subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.diagGL`: The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R)
  with these entries.
* `New.unitriangular lev R`: the matrices in GL_n(R) that agree with the identity matrix at every
  entry `(i, j)` with `lev j ≤ lev i`; for `lev = id` these are the upper unitriangular matrices.

## Relation to the literature

Known result: Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Only existence is proved here. By row operations, every element is a unitriangular
matrix times a monomial matrix times an element of the pro-p Iwahori group, and that group factors
into upper and lower parts. The statement does not use double cosets, and uniqueness is not proved.
Source: Iwahori–Matsumoto, Publ. IHES 25 (1965); Casselman, Introduction to admissible
representations of p-adic groups: GL_n (notes), §13.

The last section proves conjugacy in I₁ t I₁, twisted by an isometric automorphism of the field
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`). Source: Görtz–Haines–Kottwitz–Reuman, Compositio 146
(2010), Thm 1.1.5 (conjugacy in I t I).

See also `Lib.LocalGL.Iwahori.HeckeDegrees`.
-/

noncomputable section

/-!
## Iwahori level structure of GL_n and the operators U_t

`New.compactMean` is the mean over a compact subgroup, and `New.levelSpace ρ K` is the space of
vectors fixed by `K`.
-/

section IwahoriDefs

open _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.Equiv _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

/-! ### Parahoric and pro-`p` Iwahori subgroups -/

variable {P} (ρ : Rep ℂ (GL n F)) [IsSmoothRep ρ.ρ] (ξ : (n → Fˣ) →* ℂˣ) (l : ρ →ₗ[ℂ] ℂ)

/-! ### Eigenforms, eigenvectors and characters of the torus -/

variable {ρ} {t t' : n → Fˣ} {x : ρ}

/-! ### Membership in the pro-`p` Iwahori subgroup -/

variable (ρ)

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
attribute [local simp] _root_.GRHReadable.New.mem_proIwahori
attribute [local simp] _root_.GRHReadable.New.compactMean_diagGL_compactMean_diagGL
/-- The monoid homomorphism `t ↦ U_t`, `U_t = compactMean ρ.ρ proIwahori ∘ ρ (diagGL t)`, from
dominant diagonal elements to endomorphisms of the vectors fixed by the pro-`p` Iwahori subgroup. -/
def iwahoriHeckeHom :
    dominantTorus (n := n) (F := F) →* Module.End ℂ (levelSpace ρ.ρ proIwahori) where
  toFun t :=
    (compactMean ρ.ρ proIwahori * ρ (diagGL t)).restrict fun _ _ ↦ compactMean_mem_levelSpace _
  map_one' := by
    ext
    simp [compactMean_eq_self]
  map_mul' _ _ := by
    ext
    simp [compactMean_diagGL_compactMean_diagGL]

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

section CyclicSubrep

open _root_.Submodule

namespace New

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The subspace spanned by the translates `ρ g y` of the vector `y`. -/
abbrev cyclicSpan (y : V) : Submodule ℂ V := span ℂ (Set.range fun g : G ↦ ρ g y)

variable {ρ} {y : V} {K : Subgroup G}

lemma self_mem_cyclicSpan : y ∈ cyclicSpan ρ y := subset_span ⟨1, by simp⟩

lemma apply_mem_cyclicSpan (g : G) : ∀ x ∈ cyclicSpan ρ y, ρ g x ∈ cyclicSpan ρ y := by
  -- `ρ g` sends the generator `ρ a y` to the generator `ρ (g * a) y`
  refine mapsTo_span ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨g * a, by simp⟩

end New

namespace New

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- The smooth vectors of `ρ`: the `x` fixed by all `g` in some neighbourhood of `1`. -/
def smoothVectors : Submodule ℂ V where
  carrier := {x : V | ∀ᶠ g : G in nhds 1, ρ g x = x}
  add_mem' hx hy := (hx.and hy).mono fun g ⟨hgx, hgy⟩ ↦ by rw [map_add, hgx, hgy]
  zero_mem' := by simp
  smul_mem' c x hx := hx.mono fun g hgx ↦ by rw [map_smul, hgx]

/-- The subrepresentation of `ρ` on its smooth vectors `New.smoothVectors ρ`. -/
def smoothVectorRep : Representation ℂ G (smoothVectors ρ) :=
  ρ.subrepresentation (smoothVectors ρ) fun a x hx ↦ by
    -- `g` fixes `ρ a x` when `a⁻¹ * g * a` fixes `x`, and this conjugate is near `1` with `g`.
    have h_conj : ∀ᶠ g : G in nhds 1, ρ (a⁻¹ * g * a) x = x :=
      ((continuous_const_mul a⁻¹).mul_const a).tendsto 1 (by simpa)
    exact h_conj.mono (by simp [Representation.inv_apply_eq_iff])

/-- The smooth vectors of `ρ` form a smooth representation. -/
instance instIsSmoothRepSubtypeMemSubmoduleComplexSmoothVectorsSmoothVectorRep : IsSmoothRep (smoothVectorRep ρ) := ⟨fun x ↦ x.prop.mono fun _ hg ↦ Subtype.ext hg⟩

end New

end CyclicSubrep

/-!
## Twisted conjugacy in the double cosets of the pro-p Iwahori subgroup

Twisted conjugacy in the double coset `K t K` (`New.iwahoriDoubleCoset`) of the pro-`p` Iwahori
subgroup `K = New.proIwahori` of `GL_N(F)`. Here `t` is diagonal and the valuations `v` of its
entries increase strictly.

* `New.exists_inv_mul_mul_map_eq_diagGL_mul`: every `g ∈ K t K` can be moved by `g ↦ k⁻¹ g σ(k)`,
  `k ∈ K`, to `t d` with `d` diagonal in `K`. Here `σ` is a continuous endomorphism of `F` that
  keeps `v` and is surjective on `GL_N(F)`; it may be the identity.
* `New.eventually_pow_mul_mem_dominantTorus`: for all large `k`, `t ^ k * s` is dominant
  (`New.dominantTorus`).
* `New.diagGL_mem_proIwahori`: a diagonal matrix lies in `K` if and only if each entry is congruent
  to `1` modulo the maximal ideal.
-/

section IwahoriConjugation

open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Matrix.GeneralLinearGroup _root_.DoubleCoset _root_.Filter

namespace New

variable {F F' : Type*} {N : ℕ} [Field F] [Valued F ℤᵐ⁰] [Field F']
  [Valued F' ℤᵐ⁰] {g : GL (Fin N) F} {t : Fin N → Fˣ}

/-- The double coset `I₁ diag(t) I₁` in `GL (Fin N) F`, where `I₁ = New.proIwahori` is the pro-`p`
Iwahori subgroup and `t` is a family of units of `F`. -/
abbrev iwahoriDoubleCoset (t : Fin N → Fˣ) : Set (GL (Fin N) F) :=
  doubleCoset (diagGL t) (proIwahori : Subgroup (GL (Fin N) F))
    (proIwahori : Subgroup (GL (Fin N) F))

/-- A diagonal matrix lies in the pro-`p` Iwahori subgroup exactly when each diagonal entry is
`≡ 1` modulo the maximal ideal. -/
lemma diagGL_mem_proIwahori : diagGL t ∈ proIwahori ↔ ∀ i : Fin N, v ((t i : F) - 1) < 1 := by
  -- Off the diagonal the entries are `0`. On it, `v (t i - 1) < 1 = v 1` forces `v (t i) = 1`, so
  -- the diagonal entries are integral.
  have h_entry (i j : Fin N) : (diagGL t : Matrix (Fin N) (Fin N) F) i j =
      if i = j then (t i : F) else 0 := by simp [diagonal_apply]
  simp only [mem_proIwahori, h_entry, ite_true]
  constructor
  · rintro ⟨-, -, h_diag⟩
    exact h_diag
  · intro h_diag
    refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, h_diag⟩
    · -- integral entries
      have h_v_one : v (t i : F) = 1 := by simpa using v.map_one_add_of_lt (h_diag i)
      split_ifs <;> simp [h_v_one]
    · -- below the diagonal the entries are `0`
      simp [hji.ne']

/-- For a diagonal `t` and an integer `j`, the subgroup `diag(t)⁻ʲ I₁ diag(t)ʲ` of the `x` with
`diag(t) ^ j * x * diag(t) ^ (-j)` in the pro-`p` Iwahori subgroup `I₁`. -/
abbrev conjProIwahori (t : Fin N → Fˣ) (j : ℤ) : Subgroup (GL (Fin N) F) :=
  (MulAut.conj (diagGL t) ^ j).comapSubgroup proIwahori

/-- For `k` in the pro-`p` Iwahori subgroup, the twisted conjugate `k⁻¹ * g * σ(k)` of `g`, divided
on the left by `diag(t)`. -/
abbrev twistedConj (t : Fin N → Fˣ) (g : GL (Fin N) F) (σ : F →+* F)
    (k : (proIwahori : Subgroup (GL (Fin N) F))) : GL (Fin N) F :=
  (diagGL t)⁻¹ * ((k : GL (Fin N) F)⁻¹ * g * GeneralLinearGroup.map σ (k : GL (Fin N) F))

/-- If `σ` keeps the valuation, then applying `σ` entrywise keeps `x` in `diag(t)⁻ʲ I₁ diag(t)ʲ` and
out of it. -/
lemma map_mem_conjProIwahori_iff {σ : F →+* F} (hσ : ∀ x : F, v (σ x) = v x) {j : ℤ}
    {x : GL (Fin N) F} :
    GeneralLinearGroup.map σ x ∈ conjProIwahori t j ↔ x ∈ conjProIwahori t j := by
  -- membership is a condition on the valuations of the entries, which `σ` keeps
  simp [← map_inv, ← hσ (x _ _ - 1), mul_left_comm (_ ^ j), hσ, ← map_zpow, mul_assoc,
    mem_proIwahori, zpow_ne_zero]

/-- Let `v (t i)` increase strictly, let `σ` keep the valuation and act surjectively on
`GL (Fin N) F`, and let `g` lie in `I₁ diag(t) I₁`. Then for all `a b : ℕ` some `k` in `I₁` has
`diag(t)⁻¹ * (k⁻¹ * g * σ(k))` in `diag(t)⁻ʲ I₁ diag(t)ʲ` for every integer `j` with
`-a ≤ j ≤ b`. -/
lemma exists_twistedConj_mem_conjProIwahori (ht : StrictMono fun i : Fin N ↦ v (t i : F))
    {σ : F →+* F} (hσ : ∀ x : F, v (σ x) = v x)
    (hσ_surj : Function.Surjective (GeneralLinearGroup.map (n := Fin N) σ))
    (hg : g ∈ iwahoriDoubleCoset t) (a b : ℕ) :
    ∃ k : proIwahori, ∀ j : ℤ, -a ≤ j → j ≤ b → twistedConj t g σ k ∈ conjProIwahori t j := by
  -- Start the range at `[0, 0]`, widen it at the top and shift it downwards.
  -- Start: for `g = k t k'` the element `twistedConj t g σ k = k' σ(k)` lies in `I₁`.
  have h_start : ∃ k : proIwahori, twistedConj t g σ k ∈ conjProIwahori t 0 := by
    obtain ⟨k, hk, k', hk', rfl⟩ : ∃ k ∈ proIwahori, ∃ k' ∈ proIwahori, g = k * diagGL t * k' :=
      mem_doubleCoset.mp hg
    exact ⟨⟨k, hk⟩, by simpa [twistedConj, mul_assoc] using
      (conjProIwahori t 0).mul_mem hk' ((map_mem_conjProIwahori_iff hσ).mpr hk)⟩
  -- Widening, from `[0, b]` to `[0, b + 1]`.
  have h_widen (b : ℕ) (k : proIwahori)
      (hk : ∀ j : ℤ, 0 ≤ j → j ≤ b → twistedConj t g σ k ∈ conjProIwahori t j) :
      ∃ k' : proIwahori, ∀ j : ℤ, 0 ≤ j → j ≤ b + 1 →
        twistedConj t g σ k' ∈ conjProIwahori t j := by
    -- Write `twistedConj t g σ k = u σ(z)` with `u` upper unitriangular in `I₁` and `σ(z)` in
    -- `diag(t) I₁ diag(t)⁻¹`.
    obtain ⟨u, hu, hu_conj⟩ : ∃ u ∈ unitriangular id F ⊓ proIwahori,
        (diagGL t)⁻¹ * (u⁻¹ * twistedConj t g σ k) * diagGL t ∈ proIwahori :=
      exists_unipotent_conj_mem_proIwahori ht.monotone (hk 0 le_rfl (by lia))
    obtain ⟨z, hz⟩ : ∃ z : GL (Fin N) F, GeneralLinearGroup.map σ z = u⁻¹ * twistedConj t g σ k :=
      hσ_surj _
    have hu_mem (j : ℕ) : u ∈ conjProIwahori t j := by
      simpa [← map_pow] using conj_unitriangular_mem_proIwahori (pow_mem ht.monotone j) hu
    have hz_mem (j : ℕ) (hj : j ≤ b + 1) : z ∈ conjProIwahori t (j + -1) := by
      rw [← map_mem_conjProIwahori_iff hσ, hz]
      cases j with
      | zero =>
        -- for the index `-1`, membership is conjugation by `diag(t)⁻¹`, which is `hu_conj`
        simpa [_root_.zpow_neg_one, mul_assoc] using hu_conj
      | succ j =>
        -- `σ(z) = u⁻¹ * twistedConj t g σ k` and both factors lie in `diag(t)⁻ʲ I₁ diag(t)ʲ`
        rw [Nat.cast_succ, add_neg_cancel_right]
        exact mul_mem (inv_mem (hu_mem j)) (hk j (by lia) (by lia))
    -- For `k' = k z⁻¹` one has `twistedConj t g σ k' = (t⁻¹ z t) u`.
    refine ⟨k * ⟨z, hz_mem 1 (by lia)⟩⁻¹, fun j hj₀ hj ↦ ?_⟩
    lift j to ℕ using hj₀
    simpa [hz, mul_assoc, _root_.zpow_add] using proIwahori.mul_mem (hz_mem j (by lia)) (hu_mem j)
  -- Shifting, from `[-a, b + 1]` to `[-a - 1, b]`: `y = t (twistedConj t g σ k) t⁻¹` lies in `I₁`,
  -- and `twistedConj t g σ (k y) = σ(y)`.
  have h_shift (a b : ℕ) (k : proIwahori)
      (hk : ∀ j : ℤ, -a ≤ j → j ≤ b + 1 → twistedConj t g σ k ∈ conjProIwahori t j) :
      ∃ k' : proIwahori, ∀ j : ℤ, -(a + 1) ≤ j → j ≤ b →
        twistedConj t g σ k' ∈ conjProIwahori t j := by
    let y : proIwahori :=
      ⟨(MulAut.conj (diagGL t) ^ (1 : ℤ)) (twistedConj t g σ k), hk 1 (by lia) (by lia)⟩
    refine ⟨k * y, fun j hj₀ hj ↦ ?_⟩
    have hy : (y : GL (Fin N) F) ∈ conjProIwahori t j := by
      simpa [y, _root_.zpow_add] using hk (j + 1) (by lia) (by lia)
    simpa [y, mul_assoc] using (map_mem_conjProIwahori_iff hσ).mpr hy
  induction a generalizing b with
  | succ a ih => exact (ih (b + 1)).elim (h_shift a b)
  | zero =>
    induction b with
    | succ b ih => exact ih.elim (h_widen b)
    | zero => exact h_start.imp fun k hk j hj₀ hj ↦ by rwa [show j = 0 by lia]

/-- If `v (t i)` increases strictly and `x` lies in `diag(t)⁻ʲ I₁ diag(t)ʲ` for every integer `j`,
then `x` is a diagonal matrix. -/
lemma isDiag_of_forall_mem_conjProIwahori (ht : StrictMono fun i : Fin N ↦ v (t i : F))
    {x : GL (Fin N) F} (hx : ∀ j : ℤ, x ∈ conjProIwahori t j) :
    (x : Matrix (Fin N) (Fin N) F).IsDiag := by
  intro i j hij
  by_contra h_ne
  -- Membership for the power `m` says `v (x i j) * (v (t i) / v (t j)) ^ m ≤ 1`; in logarithms:
  have h_log (m : ℤ) : (v (x i j)).log + m * ((v (t i : F)).log - (v (t j : F)).log) ≤ 0 := by
    obtain ⟨h_int, -, -⟩ := mem_proIwahori.mp (hx m)
    simpa [← map_inv, ← log_le_log, h_ne, mul_add, sub_eq_add_neg, add_left_comm, ← map_zpow,
      mul_assoc, zpow_ne_zero] using h_int i j
  have h_log_ne : (v (t i : F)).log ≠ (v (t j : F)).log := fun h_log_eq ↦
    hij (ht.injective (by simpa using congrArg exp h_log_eq))
  -- The bound fails for `m = 1 - log v (x i j)` or for its negative.
  rcases h_log_ne.lt_or_gt with h_lt | h_lt <;>
    nlinarith only [h_lt, h_log (1 - (v (x i j)).log), h_log (-(1 - (v (x i j)).log))]

/-- Let `σ` be a continuous endomorphism of the local field `F` that keeps the valuation and whose
entrywise action on `GL_n(F)` is surjective, and let `t` be diagonal with `v (t i)` strictly
increasing in `i`. Let `K = proIwahori` be the pro-`p` Iwahori subgroup. Every `g` in `K t K`
satisfies `k⁻¹ g σ(k) = t d` for some `k ∈ K` and some `d` diagonal in `K`. -/
lemma exists_inv_mul_mul_map_eq_diagGL_mul [CompactSpace 𝒪[F]]
    (ht : StrictMono fun i : Fin N ↦ v (t i : F)) (σ : F →+* F)
    (hσ : ∀ x : F, v (σ x) = v x) (hσ_cont : Continuous σ)
    (hσ_surj : Function.Surjective (GeneralLinearGroup.map (n := Fin N) σ))
    (hg : g ∈ iwahoriDoubleCoset t) :
    ∃ k ∈ proIwahori, ∃ d : Fin N → Fˣ,
      diagGL d ∈ proIwahori ∧
      k⁻¹ * g * k.map σ = diagGL (t * d) := by
  -- Put `X k = t⁻¹ k⁻¹ g σ(k)` (`twistedConj`) and `H j = t⁻ʲ K tʲ` (`conjProIwahori`) with
  -- `K = proIwahori`. For every finite range of `j`, some `k` in `K` has `X k` in `H j` on that
  -- range; a cluster point in the compact `K` has it for all `j`, and only diagonal matrices lie in
  -- all `H j`.
  choose f hf using exists_twistedConj_mem_conjProIwahori ht hσ hσ_surj hg
  obtain ⟨k, hk⟩ : ∃ k : proIwahori, ClusterPt k (atTop.map fun m ↦ f m m) :=
    exists_clusterPt_of_compactSpace _
  have h_all (j : ℤ) : twistedConj t g σ k ∈ conjProIwahori t j := by
    have h_cont :
        Continuous fun k : proIwahori ↦ (MulAut.conj (diagGL t) ^ j) (twistedConj t g σ k) := by
      -- `simp` writes the conjugation by `diagGL t ^ j` as a product, which `fun_prop` handles
      simp [← map_zpow, mul_assoc]
      fun_prop
    have h_closed : IsClosed (twistedConj t g σ ⁻¹' conjProIwahori t j) :=
      (proIwahori.isClosed_of_isOpen isOpen_proIwahori).preimage h_cont
    refine h_closed.mem_of_mapClusterPt hk ?_
    filter_upwards [mem_atTop j.natAbs] with m hm using hf m m j (by lia) (by lia)
  -- The diagonal entries are `≡ 1`, so have valuation `1`, as `X k` lies in `K = H 0`.
  have hX_mem : twistedConj t g σ k ∈ proIwahori := by simpa using h_all 0
  have h_unit (i : Fin N) : twistedConj t g σ k i i ≠ 0 :=
    v.pos_iff.mp (one_pos.trans_eq (v_diag_eq_one_of_mem_proIwahori hX_mem i).symm)
  let d (i : Fin N) : Fˣ := .mk0 (twistedConj t g σ k i i) (h_unit i)
  have hX : diagGL d = twistedConj t g σ k :=
    Units.ext (isDiag_of_forall_mem_conjProIwahori ht h_all).diagonal_diag
  obtain ⟨-, -, hX_diag⟩ := mem_proIwahori.mp hX_mem
  refine ⟨k, k.prop, d, diagGL_mem_proIwahori.mpr hX_diag, ?_⟩
  rw [map_mul, hX, twistedConj, mul_inv_cancel_left]

end New

end IwahoriConjugation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeGL
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators of GL_n at a finite place and local criteria for principal level

Let w be a finite place with uniformiser ϖ, let K = `New.localIntGL` = GL_n(O_w), and let k_w be the
residue field. `New.basicDoubleCoset` n w j is the set of g with g and ϖ g⁻¹ integral and det g of
order j. T_j = `New.heckeGL` is the action of its indicator function with vol K = 1. On K-fixed
vectors, T_j is computed as a sum over subspaces of k_w^n, and T_i and T_j are related when
n = i + j.

## Main definitions and results

* `New.basicCosetRep`, `New.basicDoubleCoset_eq`: a representative for each subspace;
  `New.basicDoubleCoset` is one double coset.
* `New.heckeGL_eq_sum`: on K-fixed vectors, T_j is a sum over the subspaces of dimension j.
* `New.heckeGL_dual`: for n = i + j, T_j is ϖ times the operator of the inverse coset of T_i.
* `New.sub_one_mem_span_iff_atPlace`: for an integral point, a congruence modulo `a` is tested at
  the primes dividing `a`.
* `New.inf_supportedOn_le_principalLevel`: integral points supported on primes that, with their
  conjugates, do not divide `a` have principal level `a`.
* `New.block_embFin`: the block matrix `diag (γ, 1)`, relabelled along `ε`, commutes with the
  embedding into finite adeles.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives
  g of G/K (zero if infinitely many terms are nonzero): the action of f for vol K = 1.
* `New.U.block`: The block diagonal embedding U(1_m) × U(1_l) → U(1_n) of unitary groups of identity
  matrices, along a bijection of the disjoint union of m and l with n.

## Relation to the literature

Known result: the decomposition of the double coset of diag(ϖ 1_j, 1) in GL_n(E_w) into single
cosets, indexed by the subspaces of dimension j of k_w^n.

See also `Lib.Adelic.Unitary.CongruenceLevels`.
-/

noncomputable section

/-!
## Basic double cosets of GL_n at a place, indexed by subspaces

For g in `New.basicDoubleCoset` n w j, the coset K g is determined by the kernel of g mod w
(`New.residueKer`), a subspace of k_w^n of dimension j. Every such subspace occurs.

Valuations are multiplicative: `v x ≤ 1` means integral and `v ϖ = exp (-1)`.
-/

section HeckeGL

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Module _root_.Matrix.Module _root_.Valued _root_.DoubleCoset _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.WithZero _root_.Projectivization

namespace New

section

variable (n : Type*)
  {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  (w : FinPlace E) [CommRing A] [AddCommGroup W] [Module A W]

/-- The ring of integers O_w of the local field E_w is compact. -/
instance instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt : CompactSpace 𝒪[LocField w] := compactSpace_LocInt w

/-! ### Congruence subgroups of GL_n(O_w) -/

end

attribute [local simp] WithZero.exp_neg

/-! ### Reduction of matrices and the kernel of the reduction -/

/-! ### The double cosets and their parametrisation by subspaces -/

/-! ### The Hecke operators on vectors fixed by GL_n(O_w) -/

end New

end HeckeGL

/-! ## Local criteria for principal level and block embeddings -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators and Hecke polynomials at split places; spherical eigenvectors

Let `w` be a split finite place (`star w ≠ w`) with residue field of order `q`. Through
`New.ofSplitPlace`, the spherical Hecke operators of `GL_n(E_w)` act on representations of the
finite adelic unitary group `New.Gf`. A vector is spherical at `w` when it lies in
`New.sphericalAt`, that is, when it is fixed by the integral elements `New.maxCompactAt` supported
at `w` and `w̄`.

## Main definitions and results

* `New.heckeSplit`: the operator `T_{w,j}` of the double coset `New.basicDoubleCoset` of
  `diag (ϖ 1_j, 1)`.
* `New.heckeSplit_star`: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
  double coset. Hence `New.heckeSplit_dual` (`ϖ T_{w̄,i} = T_{w,n-i}` on such vectors) and
  `New.heckeSplit_adjoint` (`T_{w̄,j}` is adjoint to `T_{w,j}` on spherical vectors, for a
  `G_f`-invariant pairing).
* `New.heckeSplit_comm`: the operators at two split places commute on vectors spherical at both.
* `New.IsUnitary.le_span_joint_eigenvectors`: in a representation unitary for a form `B`
  (`B y y > 0` for `y ≠ 0`, `B (π g x) (π g y) = B x y`), a finite-dimensional stable space of
  spherical vectors is spanned by joint eigenvectors. `New.IsUnitary.le_span_hecke_eigenvectors` is
  the form for places given by a predicate.
* `New.heckePolyEval`, `New.heckePolyOp`: the Hecke polynomial `∑ (-X)^i q^(i choose 2) T_{w,i}`,
  where `i` runs from `0` to `n`, `q` is the order of the residue field at `w`, and
  `New.heckePolyOp` takes the `T_{w,i}` to be the operators `New.heckeSplit`, while
  `New.heckePolyEval` allows any coefficients `t i`.
* `New.HasHeckePolynomial`: vectors spherical at `w` (`New.sphericalAt`) on which this polynomial
  acts by given scalars.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over representatives g of
  G/K.
* `New.stdLevel`: The subgroup K₀ = G_f ∩ GL_n(Ô) of the finite adelic unitary group.
* `New.Gf.supportedOn`: The subgroup of G_f of elements supported on S ∪ S̄, that is, with component
  1 at every place outside S ∪ S̄; `New.Gf.trivialOn`: those with component 1 at every place in S.
* `New.localIntGL`: For a finite place w of E, the subgroup GL_n(O_w) of GL_n(E_w) of matrices that,
  with their inverses, have entries in the local integers.

## Relation to the literature

Known; see `Lib.General.LinearAlgebra.IntegralLattices` for sources.
-/

namespace New

section SplitHecke

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.New.Gf _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable {π} {σ : A →+* A}

/-! ### The operators on spherical vectors -/

omit [IsCMField E] in
/-- The function `g ↦ 1_D(g⁻¹)`, for `D` the double coset `New.basicDoubleCoset n w j`, is
bi-invariant under `GL_n(O_w)` and lives on finitely many cosets. -/
lemma isHeckeFunction_basicDoubleCoset_inv (w : FinPlace E) (j : ℕ) :
    IsHeckeFunction (A := A) (localIntGL n w)
      (fun g : GL n (LocField w) ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) := by
  -- Part (a) of `IsHeckeFunction.heckeFun_adjoint` holds for any pairing: take the zero pairing
  -- on the trivial representation and the vector `0`.
  have h_zero : (0 : A) ∈ levelSpace (Representation.trivial A (GL n (LocField w)) A)
    (localIntGL n w) := zero_mem _
  exact ((isHeckeFunction_basicDoubleCoset j).heckeFun_adjoint (σ := RingHom.id A) (Z := A) 0
    h_zero (by simp) h_zero).left

/-! ### Joint eigenvectors in a unitary representation -/

/-- Let `B` be a sesquilinear form with `B y y ≠ 0` for `y ≠ 0`, and let `T'` be adjoint to `T`
and commute with it. If a power of `T' - c` kills `x`, then `T x = star c • x`. -/
lemma eigenvector_of_pow_adjoint {V : Type*} [AddCommGroup V] [Module ℂ V] {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    {T T' : Module.End ℂ V} {c : ℂ} (hB : ∀ y : V, B y y = 0 → y = 0)
    (h_adj : ∀ y z : V, B (T y) z = B y (T' z)) (h_comm : ∀ y : V, T (T' y) = T' (T y)) (k : ℕ)
    (x : V) (hx : ((T' - c • 1) ^ k) x = 0) :
    T x = star c • x := by
  induction k generalizing x with
  | zero => simp_all
  | succ k ih =>
    -- `y = (T - c̄) x` is killed by `T' - c`, as `T - c̄` kills `(T' - c) x` by induction.
    -- Moving `T - c̄` across `B` turns it into `T' - c`, so `B y y = 0`.
    set y : V := T x - star c • x with hy
    have h_ih : T (T' x - c • x) = star c • (T' x - c • x) := ih _ (by simpa [pow_succ] using hx)
    have h_kill : T' y - c • y = 0 := by
      simpa [hy, h_comm, smul_sub, smul_comm c, sub_sub_sub_comm] using sub_eq_zero.mpr h_ih
    refine sub_eq_zero.mp (hB y ?_)
    calc B y y = B (T x) y - c * B x y := by simp [hy]
      _ = B x (T' y - c • y) := by simp [h_adj]
      _ = 0 := by simp [h_kill]

end SplitHecke

/-! ## The Hecke polynomial at a split place -/

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

section

/-! ### The operators attached to Weil pairs

Here `hs : IsWeilPair (toGp s) m` says that `(toGp s, m)` is a Weil pair: `toGp s` acts on the
residue field of the integers of `Q̄_p` as `x ↦ x ^ (1 / p ^ m)`. -/

attribute [local simp] _root_.GRHReadable.New.Period.linearFrob_apply
include h hs in
/-- Let `ρ`, `ρ'` be potentially crystalline (`h`, `h'`) and let `(toGp s, m)` be a Weil pair
(`hs`), meaning `toGp s` acts on the residue field of Q̄_p's valuation ring as
`x ↦ x ^ (1 / p ^ m)`. Here `linearFrob ρ s m` is the `Bmax`-linear endomorphism of `Bmax ⊗ T` that
equals `φ ^ m s ⊗ ρ s` on `Dpcris ρ` (the elements of `Bmax ⊗ T` fixed by `toGp g ⊗ ρ g` for all `g`
near `1`; potentially crystalline means that they span over `Bmax`), where `φ` is Frobenius. The
claim: if a `ℤ_[p]`-linear map `f : T → T'` satisfies `f ∘ ρ g = ρ' g ∘ f` for all `g` near `1` and
for `g = s` (`hf`), then its base change to `Bmax` intertwines `linearFrob ρ s m` and
`linearFrob ρ' s m`. -/
lemma baseChange_linearFrob (h' : IsPotentiallyCrystalline ρ') (f : T →ₗ[ℤ_[p]] T')
    (hf : ∀ᶠ g : Γ in nearOne Γ ⊔ pure s, ∀ x : T, f (ρ g x) = ρ' g (f x)) (x : Bmax ⊗[ℤ_[p]] T) :
    f.baseChange Bmax (linearFrob ρ s m x) = linearFrob ρ' s m (f.baseChange Bmax x) := by
  -- Both sides are linear in `x`, and on `Dpcris ρ`, which spans, `linearFrob` is given by
  -- `linearFrob_apply`.
  obtain ⟨hf_near, hf_s⟩ := eventually_sup.mp hf
  rw [eventually_pure] at hf_s
  induction eq_top_iff'.mp h x using span_induction with
  | mem d hd =>
    simp_all [fixedPeriods.periodTensorMap_mem hf_near, tensorAction_periodTensorMap hf_s,
      baseChange_eq_periodTensorMap]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]

include h hs in
/-- For `ρ` potentially crystalline (`h`) and `(toGp s, m)` a Weil pair (`hs`), the action of `a` in
`R` on `Bmax ⊗ T` (`coeffEnd`) commutes with `linearFrob ρ s m`. -/
lemma commute_coeffEnd_linearFrob (a : R) : Commute (coeffEnd R T a) (linearFrob ρ s m) :=
  ext (baseChange_linearFrob h hs h _ (by simp))

end

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.LocalConditions
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local conditions on ℓ-adic Galois representations and their passage to retracts

This file defines local conditions on an `ℓ`-adic representation `r` of `Gal(Ω/E)` (`New.GalRep`) at
a place `A` of `Ω`, that is a `ClosurePlace`: a valuation subring of the fixed field `Ω`, with
valuation `A.valuation`. For `A` above `ℓ`, each condition is stated along the local data
`New.GaloisRep.PadicPlaceEmbedding E A ℓ`. These data consist of an embedding of `Ω` in `ℚ̄_ℓ` that
induces `A`, and a map with open image from the decomposition group to the Galois group of `ℚ_ℓ`.
This map respects Frobenius elements, inertia and the cyclotomic character. Finite type and killing
polynomials pass from a representation to one that embeds in it near the identity. This covers
subrepresentations, restriction to open subgroups and conjugation by automorphisms of `Ω`.

## Main definitions and results

* `New.GaloisRep.IsGoodAt`: unramified, or crystalline.
* `New.GaloisRep.IsFiniteTypeAt`: trivial on an open part of inertia, or potentially crystalline.
* `New.GaloisRep.PolyKillsAt`: the polynomial `P` kills `s`.
* `New.GaloisRep.JumpsRelAt`, `New.GaloisRep.HasJumpsAt`: the Hodge–Tate jumps compared with
  multisets `J`.
* `New.GaloisRep.IsSphericalAbove`: the three conditions that hold at a spherical place `w` of `E`.
* `New.GaloisRep.isFiniteTypeAt_of_retract`, `New.GaloisRep.polyKillsAt_of_retract`,
  `New.GaloisRep.jumpsRelAt_of_retract` (under an extra hypothesis), bundled in
  `New.GaloisRep.local_clauses_of_retract`: finite type, killing polynomials and jumps pass from
  `r'` to a representation `r` that embeds in `r'` near the identity.

Notions from other files:
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.IsCrystalline`: The elements of B⊗T fixed by the whole group (for
  `New.Period.IsPotentiallyCrystalline`: by the elements near 1) span B⊗T over the period ring B.
* `New.Period.IsWeilPair`: (s, m) with s in G_p acting on the residue field as x ↦ x^(1/p^m).
* `New.Period.IsKilledBy`: T is potentially crystalline and P(β_{s,m}) = 0 on B⊗T, where β_{s,m} is
  the operator `New.Period.linearFrob` of the pair (s, m).
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.inertiaGroup`: the σ with `New.IsFrob A 1 σ`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` and `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Local conditions at a place

All conditions except those on jumps also have a clause for `A` not above `ℓ` (`A.valuation ℓ = 1`).
-/

namespace New.GaloisRep

open _root_.GRHReadable.New.Period

variable (ℓ : ℕ) [ThePrime ℓ] (E m : Type) [Fintype m] [DecidableEq m] [Field E] [Algebra E Ω]

variable {ℓ E m}
  (A : ClosurePlace)
  [NumberField E]
  [PadicIso ℓ]
  (R : ℕ → ℕ → Prop)
  (J : (E →+* ℂ) → Multiset ℤ)
  (w : FinPlace E)

/-- Occurrence, as a relation between multiplicities: if m is nonzero, so is n. -/
abbrev OccursIn (m n : ℕ) : Prop := m ≠ 0 → n ≠ 0

end New.GaloisRep

/-!
## Local embeddings and Frobenii, inertia and the cyclotomic character

Take the data `New.GaloisRep.PadicPlaceEmbedding E A ℓ`. The map of the decomposition group of `A`
into Gal(ℚ̄_ℓ over ℚ_ℓ) respects Frobenius elements
(`New.GaloisRep.PadicPlaceEmbedding.isFrob_iff`). It respects inertia
(`New.GaloisRep.PadicPlaceEmbedding.isWeilPair_zero_iff`). It respects the cyclotomic character
(`New.GaloisRep.PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar`).
-/

/-!
## Passage of local conditions to retracts and open embeddings

`New.GaloisRep.isFiniteTypeAt_of_retract`, `New.GaloisRep.jumpsRelAt_of_retract` and
`New.GaloisRep.polyKillsAt_of_retract` move local conditions from a Galois representation `r'` to a
representation `r` that embeds in it near the identity (for jumps, isomorphically near the
identity), possibly over another number field. They also cover isomorphic representations.
-/

section LocalTransfer

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology _root_.GRHReadable.New.Period

open _root_.Matrix in
/-- If `P' * P = 1`, then `P *ᵥ x = 0` only for `x = 0`. -/
lemma Matrix.eq_zero_of_mulVec_eq_zero_of_mul_eq_one {R m m' : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype m'] {P : Matrix m' m R} {P' : Matrix m m' R}
    (hP : P' * P = 1) {x : m → R} (hx : P *ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← hP, ← mulVec_mulVec, hx, mulVec_zero]

/-! ### Local data read through conjugation by an automorphism `c` of `Ω` -/

namespace New.GaloisRep

variable {ℓ : ℕ}
  [ThePrime ℓ]
  {E E' m m' : Type}
  [Fintype m]
  [DecidableEq m]
  [Fintype m']
  [DecidableEq m']
  [Field E]
  [Algebra E Ω]
  [Field E']
  [EmbeddedNumberField E']
  {A : ClosurePlace}
  (c : Ω ≃+* Ω)
  {φ : Gal(Ω/E') →* Gal(Ω/E)}
  {r' : Gal(Ω/E') →* GL m' (PadicAlgCl ℓ)}
  {P : Matrix m' m (PadicAlgCl ℓ)}
  {P' : Matrix m m' (PadicAlgCl ℓ)}
  {S : Set Gal(Ω/E')}

/-- Let `φ : Gal(Ω/E') → Gal(Ω/E)` be conjugation by the automorphism `c` of `Ω`, that is
`φ g (c x) = c (g x)`. Then `φ g` lies in the decomposition group of `A` exactly when `g` lies in
that of `A.comap c`. -/
lemma apply_mem_decompGroup_iff
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) (g : Gal(Ω/E')) :
    φ g ∈ decompGroup Gal(Ω/E) A ↔ g ∈ decompGroup Gal(Ω/E') (A.comap c.toRingHom) := by
  -- Both are read on `c x`, `x ∈ Ω`, as `c` is onto.
  rw [mem_decompGroup_iff, mem_decompGroup_iff, c.surjective.forall]
  simp [hφ]

/-- For `φ` conjugation by `c` as in `New.GaloisRep.apply_mem_decompGroup_iff`: if `φ g` lies in
the inertia group of `A`, then `g` lies in that of `A.comap c`. -/
lemma mem_inertiaGroup_comap_of_apply_mem_inertiaGroup
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) {g : Gal(Ω/E')}
    (hg : φ g ∈ inertiaGroup Gal(Ω/E) A) : g ∈ inertiaGroup Gal(Ω/E') (A.comap c.toRingHom) := by
  obtain ⟨hg_dec, hg_small⟩ : φ g ∈ decompGroup Gal(Ω/E) A ∧
      ∀ y : Ω, A.valuation y ≤ 1 → A.valuation (φ g • y - y ^ 1) < 1 := hg
  refine ⟨(apply_mem_decompGroup_iff c hφ g).mp hg_dec, fun x hx ↦ comap_apply_lt_one_iff.mpr ?_⟩
  have h_eq : φ g • c x - c x ^ 1 = c (g • x - x ^ 1) := by simp [hφ]
  have hx_mem : c x ∈ A :=
    ValuationSubring.mem_comap.mp (((A.comap c.toRingHom).valuation_le_one_iff x).mp hx)
  change A.valuation (c (g • x - x ^ 1)) < 1
  rw [← h_eq]
  exact hg_small (c x) ((A.valuation_le_one_iff (c x)).mpr hx_mem)

/-- For `φ` conjugation by `c`, the map `g ↦ φ g` from the decomposition group of `A.comap c` in
`Gal(Ω/E')` to that of `A` in `Gal(Ω/E)`. -/
noncomputable def decompComap (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    decompGroup Gal(Ω/E') (A.comap c.toRingHom) →* decompGroup Gal(Ω/E) A :=
  φ.restrict fun g hg ↦ (apply_mem_decompGroup_iff c hφ g).mpr hg

omit [ThePrime ℓ] in
/-- If `ℓ` is a unit at `A`, it is a unit at `A.comap c`, for an automorphism `c` of `Ω`. -/
lemma valuation_comap_eq_one (hℓ : A.valuation ℓ = 1) :
    (A.comap (c : Ω →+* Ω)).valuation ℓ = 1 := by
  simpa [isEquiv_comap.eq_one_iff_eq_one] using hℓ

end New.GaloisRep

end LocalTransfer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.LineIntegration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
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

section AtSection

variable (Θ : Theory g)

namespace IdealFamily

variable {X : TestOver A ⥤ Type 1} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 (TestOver A))))
  (q : (g ⋙ X).sections)

/-- The isomorphism of total Ext groups into Θ given by pull-back along
`New.Variety.IdealFamily.constToZeros` (constants mod ℓ to functions on the zeros of I), restricted
along the section q. -/
def zerosEquiv :
    TotalH (sectionLift g q ⋙ zerosCoeff (locConstAlong (elementsProj X ⋙ 𝟭 (TestOver A))) I)
        Θ.functor ≃+
      TotalH (sectionLift g q ⋙ abCoker (ℓ • 𝟙 (relFreeAb I.topLocus))) Θ.functor :=
  AddEquiv.ofBijective (pullbackAlong ((sectionLift g q).whiskerLeft I.constToZeros))
    (I.isCohomEquiv_constToZeros (sectionLift g q) (Theory.onElements Theory.locallyConstant) rfl
      Θ.zariski_descent).bijective_pullbackAlong

/-- From classes on (ℤ[X]/ℤ[`New.Variety.IdealFamily.topPoints`])/ℓ along g to classes on the
locally constant ℤ/ℓ-valued functions modulo those dying where I = 0
(`New.Variety.IdealFamily.zerosCoeff`), taken along q: pull back along q, then invert
`New.Variety.IdealFamily.zerosEquiv`. -/
def extendToZeros :
    TotalH (abCoker (ℓ • 𝟙 (g ⋙ relFreeAb I.topPoints))) Θ.functor →+
      TotalH (sectionLift g q ⋙ zerosCoeff (locConstAlong (elementsProj X ⋙ 𝟭 (TestOver A))) I)
        Θ.functor :=
  (I.zerosEquiv Θ q).symm.toAddMonoidHom.comp (pullbackAlong (I.atSectionMod q))

/-- The defining property of `I.extendToZeros Θ q x`: its image under `I.zerosEquiv Θ q` is the
pull-back of `x` along the section `q`. -/
lemma zerosEquiv_extendToZeros (x : TotalH (abCoker (ℓ • 𝟙 (g ⋙ relFreeAb I.topPoints)))
  Θ.functor) :
    I.zerosEquiv Θ q (I.extendToZeros Θ q x) = pullbackAlong (I.atSectionMod q) x :=
  (I.zerosEquiv Θ q).apply_symm_apply _

end IdealFamily

end AtSection

namespace IdealFamily

variable {X : TestOver A ⥤ Type 1} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 (TestOver A))))

/-- Let `K` be a torsion coefficient along `g`. Suppose every maximal ideal of each ring `g c` is
the kernel of the ring map along some `c ⟶ c'` (`h_max`). Let `t` send `d` sections of `ℙ¹` to a
section of `g ⋙ X`, pointwise (`t_congr`). Let `δ` be a class in the total Ext group from
`ℤ[pt]/ℤ[O_q]` to `K.functor`, where `O_q` is where the pull-back of `I` along `t q` is the unit
ideal. Then some `δ'` (for `q'`) satisfies the following. Take any `φ : C' ⥤ C`, theory `Θ` along
`φ ⋙ g`, class `T` from `K.functor` restricted along `φ` to `Θ.functor`, and class `w` from
`ℤ[X]/ℤ[I.topPoints]` along `φ ⋙ g` to `Θ.functor`. If `δ · T` is the pull-back of `w` along `t q`,
then `δ' · T` is the pull-back along `t q'` of `w` followed by the products with `η` at `q_j + q'_j`
for all `j`. -/
lemma exists_move_kernel (K : TorsionCoeff g)
    (h_max : ∀ (c : C) (m : Ideal ((ringOf g).obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker ((ringOf g).map f).hom = m)
    (t : (Fin d → (projLineAlong g).sections) → (g ⋙ X).sections)
    (t_congr : ∀ {r r' : Fin d → (projLineAlong g).sections} (c : C),
      (∀ j : Fin d, (r j).val c = (r' j).val c) → (t r).val c = (t r').val c) :
    ∀ (q q' : Fin d → (projLineAlong g).sections)
      (δ : TotalH (relFreeAb (I.whisker (sectionLift g (t q))).topLocus) K.functor),
      ∃ δ' : TotalH (relFreeAb (I.whisker (sectionLift g (t q'))).topLocus) K.functor,
        ∀ (C' : Type 1) [Category C'] (φ : C' ⥤ C) (Θ : Theory (φ ⋙ g))
          (T : TotalH ((restrictAlong φ).obj K.functor) Θ.functor)
          (w : TotalH (φ ⋙ g ⋙ relFreeAb I.topPoints) Θ.functor),
          mapThenComp (restrictAlong φ) T δ =
              pullbackAlong (φ.whiskerLeft (I.atSection (t q))) w →
            mapThenComp (restrictAlong φ) T δ' =
              pullbackAlong (φ.whiskerLeft (I.atSection (t q')))
                (foldr d (fun (j : Fin d) ↦ comp.flip (Θ.etaAt (φ.whiskerLeft
                  (freeAbSectionMap (q j) + freeAbSectionMap (q' j)))).toTotalH) w) := by
  -- Induction on `d`: move the last `d` coordinates, then the first one.
  induction d with
  | zero =>
    -- with no coordinates the families `q` and `q'` are empty, so `t q = t q'`, and the product
    -- over `j` is empty: take `δ' = δ`
    simp only [forall_fin_zero_pi]
    intro δ
    exact ⟨δ, fun C' _ φ Θ T w hw ↦ hw⟩
  | succ d ih =>
    simp only [forall_fin_succ_pi]
    intro x q x' q' δ₀
    have t_congr_tail : ∀ {r r' : Fin d → (projLineAlong g).sections} (c : C),
        (∀ j : Fin d, (r j).val c = (r' j).val c) →
          (t (cons x r)).val c = (t (cons x r')).val c :=
      fun c hr ↦ t_congr c (cases rfl hr)
    -- the induction hypothesis moves the last `d` coordinates, with first coordinate `x`
    obtain ⟨δ, hδ⟩ := ih (fun r ↦ t (cons x r)) t_congr_tail q q' δ₀
    -- the sections `t (x, q')` and `t (x', q')` agree wherever `x` and `x'` do
    have h_agree (c : C) (hc : x.val c = x'.val c) :
        (t (cons x q')).val c = (t (cons x' q')).val c :=
      t_congr c (cases hc fun _ ↦ rfl)
    -- the first coordinate is moved from `x` to `x'` by the one-coordinate case
    obtain ⟨δ', hδ'⟩ :=
      I.exists_move_kernel_of_eq_imp_eq K h_max x x' (t (cons x q')) (t (cons x' q')) h_agree δ
    refine ⟨δ', fun C' _ φ Θ T w hw ↦ ?_⟩
    rw [foldr_succ]
    exact hδ' C' φ Θ T _ (hδ C' φ Θ T w hw)

end IdealFamily

end MovingKernel

/-!
## Integration over the line and compared cohomology theories

`New.Variety.lerayHirsch θ` is the map `w ↦ ∑ Φ (w i) · θ i` for an exact functor `Φ`, here a
restriction, where x · y = `New.Variety.TotalH.comp x y` is the Yoneda product (x followed by y).
-/

section ComparedTheories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.Functor.Elements _root_.Finsupp
open _root_.Function hiding comp comp_id id_comp
open _root_.GRHReadable.Function

set_option backward.isDefEq.respectTransparency false

/-! ### Compared theories and natural operations -/

end ComparedTheories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.GoodPairs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- For an A-algebra T, its functor of points c ↦ Hom_A(T, c) on tests over A. -/
abbrev testSpec (A T : Type) [CommRing A] [CommRing T] [Algebra A T] :
    (ObjectProperty.FullSubcategory fun (x : CommAlg A) ↦ IsTest x) ⥤ Type 1 :=
  (ObjectProperty.ι _ : TestOver A ⥤ CommAlg A) ⋙ reprBy (of A T)

/-- A point ψ of Spec T with values in a test A-algebra c, viewed as an A-algebra homomorphism
T → c. -/
abbrev testSpec.asAlgHom {c : ObjectProperty.FullSubcategory fun (x : CommAlg A) ↦ IsTest x}
    (ψ : testSpec A T c) : T →ₐ[A] c.obj := ψ.down.hom

/-- For a in T, the subfunctor of Spec T (on tests over A) of the points ψ at which ψ(a) is a
unit. -/
def testUnitLocus (a : T) : Subfunctor (testSpec A T) where
  obj _ := {ψ | IsUnit (testSpec.asAlgHom ψ a)}
  map f _ h_unit := h_unit.map f.hom.hom

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

/-- The pairs of points of `E` with the same image under `u` that have the same class in
`ℤ E / ℤ (u⁻¹ U)`. -/
def sameClassLocus (u : E ⟶ Y) (U : Subfunctor Y) : Subfunctor (fibreProd u u) where
  obj c := {x : (fibreProd u u).obj c |
    relFreeAb.mk (U.preimage u) ((fibreProd.fst u u).app c x) =
      relFreeAb.mk (U.preimage u) ((fibreProd.snd u u).app c x)}
  map f _ := congrArg ((relFreeAb (U.preimage u)).map f)

namespace ComparedTheory

/-! ### Excision and the Thom retraction -/

/-- Excision along a locally bijective map of pairs. Locally every point of `Y` lies in the image
of `u` or in `U` (`h_surj`), and locally two points of `E` with the same image have the same class
modulo the preimage of `U` (`h_inj`). Then the pair `(E, u⁻¹ U)` is good for the compared theory
`D` iff `(Y, U)` is. Here `E` and `Y` are set-valued functors on the tests over `A`, `u : E ⟶ Y`
and `U` is a subfunctor of `Y`. -/
lemma isFiniteLerayHirsch_iff_of_locally_bijective (u : E ⟶ Y)
    (h_surj : IsZariskiLocallyTop (ringOf (𝟭 (TestOver A))) (Subfunctor.range u ⊔ U))
    (h_inj : IsZariskiLocallyTop (ringOf (𝟭 (TestOver A))) (sameClassLocus u U)) :
    D.IsFiniteLerayHirsch (relFreeAb (U.preimage u)) ↔ D.IsFiniteLerayHirsch (relFreeAb U) := by
  -- Under Zariski descent what holds near every closed point holds on a dense subfunctor, so it
  -- suffices that the kernel and the cokernel of `relFreeAb.map u` are locally zero.
  refine D.isFiniteLerayHirsch_iff_of_isCohomEquiv (relFreeAb.map u le_rfl) fun g' h_zar ↦ ?_
  refine LocalIso.isCohomEquiv ⟨fun c ↦ Quot.ind ?_, fun c ↦ ?_⟩
  · -- The kernel is spanned by differences of points with equal image and by points over `U`.
    refine relFreeAb.mem_of_map_eq_zero u (relFreeAb.π _) _ (fun x y hxy ↦ ?_) fun x hx ↦ ?_
    · exact (h_zar (h_inj.whisker g')).of_preimage_le (pointMap ⟨(x, y), hxy⟩)
        fun c' z ↦ sub_eq_zero.mpr
    · -- A point over `U` has class zero.
      rw [show (relFreeAb.π (U.preimage u)).app (g'.obj c) (FreeAbelianGroup.of x) = 0 from
        relFreeAb.mk_eq_zero hx]
      exact zero_mem _
  · -- Locally a generator `y` lies in the image of `u`, or it lies in `U` and its class is zero.
    refine relFreeAb.mem_of_mk_mem (U := U.whisker g') (.comap _ (locallyZero ..)) fun y ↦
      (h_zar (h_surj.whisker g')).of_preimage_le (pointMap y) ?_
    rintro c' f (⟨x, hx⟩ | hU)
    · exact (QuotientAddGroup.eq_zero_iff _).mpr
        ⟨relFreeAb.mk (U.preimage u) x, congrArg (relFreeAb.mk U) hx⟩
    · exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨0, (relFreeAb.mk_eq_zero hU).symm⟩

-- Unsealed, `Ext` is unfolded when the two forms of the restricted Tate module are compared.
seal Abelian.Ext in
/-- For a flat functor `N`, a class `ξ` in the total Ext from `P` to the Tate module, a map
`p : N' ⟶ N ⊗ P` and a map `π : N ⟶ K`: the operation `y ↦ p^*((π^* y) · ξ)` from the total Ext of
`K ∘ g` to that of `N' ∘ g`, with coefficients in a theory `Θ` along `g`, natural in `Θ`. -/
def mulClassOp {N N' K P : AbFunctor (TestOver A)} [HasFlatValues N]
    (ξ : TotalH P (tateModule (𝟭 (TestOver A)))) (p : N' ⟶ abTensor N P) (π : N ⟶ K) :
    NaturalOp 0 K N' where
  -- pull back along `π`, multiply by `ξ`, pull back along `p`
  app t :=
    (pullbackAlong (t.toTestOver.whiskerLeft p)).comp
      ((t.theory.mulClass (TotalH.map (restrictAlong t.toTestOver) ξ)).comp
        (pullbackAlong (t.toTestOver.whiskerLeft π)))
  naturality := by
    intro C _ t φ Θ l b x
    -- `erw`: the restriction of `tateModule (𝟭 _)` along `t.toTestOver` is
    -- `tateModule t.toTestOver` only after unfolding.
    erw [mapThenComp_comp map_homClass, TorsionCoeff.mulClass_naturality (S := _ ⋙ N) (P := _ ⋙ P),
      map_restrictAlong_restrictAlong _ _ ξ, map_comp_assoc, map_homClass]
    rfl

-- Keeps definitional checks from unfolding the Ext groups.
seal CategoryTheory.Abelian.Ext in
/-- A pair is a retract of its product with `(ℙ¹, S)`, where `S ≅ 𝔸¹` is the complement
`affineChart` of `(0 : 1)`. Let `V` be a subfunctor of `Y`. If the product pair
`(Y × ℙ¹, V × ℙ¹ ∪ Y × S)` is good for the compared theory `D` (`h_prod`), so is `(Y, V)`. -/
lemma isFiniteLerayHirsch_of_prod_projLine
    (h_prod : D.IsFiniteLerayHirsch (relFreeAb
      (V.preimage (fst Y (ringOf (𝟭 (TestOver A)) ⋙ projLine)) ⊔
        (affineChart.whisker (ringOf (𝟭 (TestOver A)))).preimage
          (snd Y (ringOf (𝟭 (TestOver A)) ⋙ projLine))))) :
    D.IsFiniteLerayHirsch (relFreeAb V) := by
  -- Let `N'` be the pair of the product. Multiplying by a relative lift `ξ` of `etaClass` (the
  -- Chern class of `O(1)`), restricting to the graph of the tautological point of the line and
  -- integrating over the line sends a class on the quotient of `relFreeAb V` by `ℓ` to its
  -- pull-back to `relFreeAb V`, so `isFiniteLerayHirsch_of_retract` applies.
  let S' : Subfunctor (projLineAlong (𝟭 (TestOver A))) := affineChart.whisker _
  let N' : AbFunctor (TestOver A) := relFreeAb
    (V.preimage (fst Y (projLineAlong (𝟭 _))) ⊔ S'.preimage (snd Y (projLineAlong (𝟭 _))))
  -- `etaClass` dies on `S'`, where the first entry of the row is a unit, so it comes from the pair.
  obtain ⟨w, h_short⟩ := relFreeAb.shortExact S'
  obtain ⟨h_exact_mid, -, -⟩ := TotalH.exact_triangle h_short (tateModule (𝟭 (TestOver A)))
  obtain ⟨ξ, hξ⟩ :
      ∃ ξ : TotalH (relFreeAb S') (tateModule (𝟭 _)),
        pullbackAlong (relFreeAb.π S') ξ = (etaClass (𝟭 _)).toTotalH :=
    (h_exact_mid _).mp (pullbackAlong_etaClass_eq_zero_of_isUnit S'.ι fun c x ↦ x.property)
  -- restriction along `y ↦ (y, points)` for the parameter `points` in the line
  let restrict : NaturalOp 1 N' (relFreeAb V) :=
    { app t := pullbackAlong (relFreeAb.map (U := .whisker (_ ⊔ _) t.toTestOver)
      (U' := V.whisker t.toTestOver)
          (lift (𝟙 _) (toUnit _ ≫ sectionMap (projLinePow.component t.points 0))) fun _ _ ↦ .inl)
      naturality := by
        intros
        exact mapThenComp_comp map_homClass }
  refine D.isFiniteLerayHirsch_of_retract ![mulClassOp ξ (relFreeAb.prod V S') (abCoker.π _)]
    ![restrict.integrate] (fun t x ↦ ?_) h_prod
  -- The integral of `y · eta` is `y` (`integrate_mul_cupClass`), so it is enough to show that the
  -- integrand is the pull-back of `x` times `eta`.
  rw [Fin.sum_univ_one]
  refine .trans (congrArg t.line_formula.integrate ?_) (t.line_formula.integrate_mul_cupClass _ 0)
  refine (congrArg _ map_pullbackAlong).trans ?_
  -- Write the product with `eta` as `sliceEquiv` of the product with `etaClass`, and `etaClass` in
  -- terms of `ξ`.
  -- `erw`: the cup class of the theory on elements matches the goal only after unfolding.
  conv_rhs =>
    erw [map_zero, add_zero, ← TorsionCoeff.sliceEquiv_mulClass,
      ← map_restrictAlong_etaClass (g := 𝟭 _), ← hξ, map_pullbackAlong, map_comp_assoc,
      map_homClass]
  refine (TotalH.comp_assoc_of_sq ?_ _).trans (congrArg _ map_pullbackAlong).symm
  -- What remains is a square of morphisms of functors, which commutes on generators.
  rw [← homClass_comp, ← homClass_comp]
  exact congrArg homClass (relFreeAb.hom_ext (U := .whisker ..))

variable [Algebra A R] (P : StandardEtalePair R)

open _root_.AdjoinRoot _root_.Ideal.Quotient _root_.GRHReadable.New.Variety.testSpec _root_.Finsupp

/-! ### Standard étale charts -/

/-- For a standard étale pair `P = (f, g)` over `R`, the pairs `(w, ψ)` of a point `w` of
`Spec (R[X] / f)[1 / g]` and a point `ψ` of `Spec R[X][1 / g]` that agree on `R` and such that
`f x` is an associate of `x - y`, where `y = w (root f)` and `x = ψ X`. So `y` is a root of `f`,
and `g` is a unit at `y` and at `x`. -/
def rootPairs :
    Subfunctor
      ((testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
        (testUnitLocus P.g).toFunctor) where
  obj _ :=
    fun (w, ψ) ↦
      Associated (asAlgHom ψ.val P.f) (asAlgHom ψ.val X - asAlgHom w.val (root P.f)) ∧
      ∀ r : R, asAlgHom w.val (AdjoinRoot.of P.f r) = asAlgHom ψ.val (C r)
  map f := by
    rintro ⟨w, ψ⟩ ⟨h_assoc, h_const⟩
    refine ⟨?_, fun r ↦ congrArg f.hom.hom (h_const r)⟩
    show Associated (f.hom.hom (asAlgHom ψ.val P.f))
      (f.hom.hom (asAlgHom ψ.val X) - f.hom.hom (asAlgHom w.val (root P.f)))
    simpa only [map_sub] using h_assoc.map f.hom.hom

/-- Taylor expansion at a root of `P.f`, to first order. Let `w` be a root of `P.f` and `ψ` a
point of `Spec R[X]` with values in the same ring that agree on `R` (`hC`), with
`ψ X = w (root P.f) + t` (`hX`) and `t ∈ m`. Then every `ψ p` is `w p + s * t` for some `s`
that is congruent to `ψ p'` modulo `m`. -/
lemma exists_eq_add_mul_and_sub_derivative_mem {P : StandardEtalePair R} {c : TestOver A}
    {t : c.obj} {m : Ideal c.obj} (w : AdjoinRoot P.f →ₐ[A] c.obj) (ψ : R[X] →ₐ[A] c.obj)
    (ht : t ∈ m) (hX : ψ X = w (root P.f) + t) (hC : ∀ r : R, w r = ψ (C r)) (p : R[X]) :
    ∃ s : c.obj, ψ p = w (AdjoinRoot.mk P.f p) + s * t ∧ s - ψ (derivative p) ∈ m := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨0, by simp⟩
  | MC p a _h_coeff _h_ne ih => simpa [hC, add_right_comm _ (ψ (C a))] using ih
  | MX p _h_ne ih =>
    obtain ⟨s, h_eq, h_slope⟩ := ih
    refine ⟨s * w (root P.f) + ψ p, ?_, ?_⟩
    · simp only [map_mul, AdjoinRoot.mk_X, hX, h_eq]
      ring
    · have h_diff : s * w (root P.f) + ψ p - ψ (derivative (p * X)) =
          (s - ψ (derivative p)) * w (root P.f) - ψ (derivative p) * t := by
        rw [derivative_mul, derivative_X, mul_one, map_add, map_mul, hX]
        ring
      rw [h_diff]
      exact sub_mem (m.mul_mem_right _ h_slope) (m.mul_mem_left _ ht)

/-- Near the prime `m` of the test ring, the pair `(w, ψ)` lies in `rootPairs P`: `w` is a root of
`P.f`, `ψ` a point of `Spec R[X]`, they agree on `R` (`hC`), `ψ X = w (root P.f) + t` with
`t ∈ m` (`hX`), and `P.g` is a unit at `w` or at `ψ`. So if a property `S` of maps `f` out of
`c` holds wherever `ε ∉ m` is a unit and `f` sends `(w, ψ)` into `rootPairs P` (`hS`), then there
is `a ∉ m` such that `S` holds along every `f` that makes `a` a unit. -/
lemma exists_notMem_of_rootPairs {P : StandardEtalePair R} {c : TestOver A} {t : c.obj}
    {m : Ideal c.obj} {ε : c.obj} (w : AdjoinRoot P.f →ₐ[A] c.obj) (ψ : R[X] →ₐ[A] c.obj)
    [IsPrime m] (h_unit : IsUnit (w (AdjoinRoot.mk P.f P.g)) ∨ IsUnit (ψ P.g))
    {S : ∀ d : TestOver A, (c ⟶ d) → Prop} (hε : ε ∉ m) (ht : t ∈ m)
    (hS : ∀ (d : TestOver A) (f : c ⟶ d)
      (hw : ⟨ofHom w ≫ f.hom⟩ ∈ (testUnitLocus (AdjoinRoot.mk P.f P.g)).obj d)
      (hψ : ⟨ofHom ψ ≫ f.hom⟩ ∈ (testUnitLocus P.g).obj d), IsUnit (f.hom.hom ε) →
      (⟨⟨ofHom w ≫ f.hom⟩, hw⟩, ⟨⟨ofHom ψ ≫ f.hom⟩, hψ⟩) ∈ rootPairs P d → S d f)
    (hX : ψ X = w (root P.f) + t) (hC : ∀ r : R, w r = ψ (C r)) :
    ∃ a ∉ m, ∀ (d : TestOver A) (f : c ⟶ d), IsUnit (f.hom.hom a) → S d f := by
  -- Write `ψ P.f = r * t`. The étale condition shows `r ∉ m`, and where `r`, `ε` and both values of
  -- `P.g` are units the pair `(w, ψ)` lies in `rootPairs P`, so that `hS` applies.
  obtain ⟨r, h_f_taylor, h_r_slope⟩ := exists_eq_add_mul_and_sub_derivative_mem w ψ ht hX hC P.f
  obtain ⟨r', h_g_taylor, -⟩ := exists_eq_add_mul_and_sub_derivative_mem w ψ ht hX hC P.g
  -- The étale condition: `f'` and `f` generate a power of `g`.
  obtain ⟨p₁, p₂, N, h_etale⟩ :
      ∃ (p₁ p₂ : R[X]) (N : ℕ), derivative P.f * p₁ + P.f * p₂ = P.g ^ N :=
    P.cond
  have hg_notMem : w (.mk _ P.g) ∉ m ∨ ψ P.g ∉ m := h_unit.imp m.notMem_of_isUnit m.notMem_of_isUnit
  refine ⟨w (.mk _ P.g) * ψ P.g * ε * r, fun h_mem ↦ ?_, fun d f ha ↦ ?_⟩
  · -- Modulo the prime `m` the two values of `P.g` agree, so neither lies in `m`. And `r ∉ m`:
    -- else `ψ (derivative P.f) ∈ m` and `ψ P.f = r * t ∈ m` would put `ψ P.g ^ N` in `m`.
    have h_g_sub : ψ P.g - w (AdjoinRoot.mk P.f P.g) ∈ m := by
      simpa [h_g_taylor] using m.mul_mem_left r' ht
    obtain ⟨h_wg, h_ψg⟩ : w (AdjoinRoot.mk P.f P.g) ∉ m ∧ ψ P.g ∉ m := by
      grind [m.sub_mem_iff_left, m.sub_mem_iff_right]
    have h_r : r ∉ m := fun h_r ↦ h_ψg <| IsPrime.mem_of_pow_mem inferInstance N <| by
      have h_deriv : ψ (derivative P.f) ∈ m := (m.sub_mem_iff_right h_r).mp h_r_slope
      have h_f : ψ P.f ∈ m := by simpa [h_f_taylor] using m.mul_mem_left r ht
      rw [← map_pow, ← h_etale, map_add, map_mul, map_mul]
      exact m.add_mem (m.mul_mem_right _ h_deriv) (m.mul_mem_right _ h_f)
    have h_prime : m.IsPrime := inferInstance
    exact h_prime.mul_notMem (h_prime.mul_notMem (h_prime.mul_notMem h_wg h_ψg) hε) h_r h_mem
  · -- Where `a` is a unit, so are its four factors, and `(w, ψ)` lies in `rootPairs P`.
    simp only [map_mul, IsUnit.mul_iff] at ha
    obtain ⟨⟨⟨hw, hψ⟩, hε_unit⟩, hr_unit⟩ := ha
    have h_assoc :
        Associated (f.hom.hom (ψ P.f)) (f.hom.hom (ψ X) - f.hom.hom (w (root P.f))) := by
      simp [h_f_taylor, hX, hr_unit, associated_unit_mul_left]
    exact hS d f hw hψ hε_unit ⟨h_assoc, fun r₀ ↦ congrArg f.hom.hom (hC r₀)⟩

/-! ### Principal open sets of affine space and standard étale charts -/

end ComparedTheory

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.CongruenceRelation.EichlerShimura
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.ellAdicPull end GRHReadable.New.Variety.ellAdicPull
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The congruence relation and the trivial action of inertia on ℓ-adic cohomology

The Eichler–Shimura argument: a relation between Frobenius twists of points in characteristic p
gives a relation between pull-backs and Galois action on ℓ-adic cohomology.

* `New.Variety.ellAdicCohom.ellAdicPull_frobEnd`: the absolute Frobenius acts trivially on
  cohomology.
* `New.Variety.ellAdicCohom.congruence_relation`: the congruence relation
  `New.Variety.CongruenceRelation` on points gives ∑ mᵢ uᵢ^* g^(−eᵢ) = 0 on Vⁿ(Y), for a Frobenius
  element g.
* `New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia`: inertia acts trivially (the case q = 1
  of the relation).

The idea: extend classes from Ω to the valuation ring A, then restrict to the special fibre.
`New.Variety.ellAdicCohom` is X ↦ Vⁿ(X) = ℚ_ℓ ⊗ Hⁿ(X_Ω, ℤ_ℓ), with the action
`New.Variety.ellAdicCohom.galoisAction` of Γ; `New.Variety.ellAdicPull` is the pull-back along a map
of free abelian functors (`freeAb` sends a functor to its pointwise free abelian group);
`New.Variety.IsCharted` is the hypothesis on Y that stands in for smoothness: it gives smooth base
change, so that pull-back from A to Ω is bijective on the cohomology of Y.

Notions from other files:
* `New.IsFrob`: σ stabilises the valuation subring A and σx ≡ x^q modulo the maximal ideal for all x
  in A; for q = 1 this is membership in the inertia group.
* `New.Variety.mapOnTests`: For a map u: X → Y of set-valued functors on rings, its restriction to a
  map of functors on test rings.
* `New.Variety.ellAdicCoeff`: The coefficient `ℤ_ℓ`: a test ring `A` goes to the Witt vectors of the
  ring of locally constant functions `Spec A → 𝔽_ℓ`.

## Relation to the literature

Known result: Smooth proper reduction gives unramified ℓ-adic cohomology, and Frobenius relations
pass to it. Here the base is the valuation ring of a place. Source: Stacks project, Tags 0GKD (SGA4
XVI 2.2) and 03SN (SGA5 XV); Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki
355 (1969).
-/

namespace New.Variety.ellAdicCohom

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.GRHReadable.New.Variety.ellAdicPull _root_.GRHReadable.New.Variety.Comparison

variable {ℓ : ℕ} [ThePrime ℓ]
  {R : CommRingCat} [Algebra R Ω]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {A : ClosurePlace} (hR : ∀ r : R, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom]
  {n p f : ℕ} [Fact p.Prime] (hp : A.valuation p < 1)
  {U : PointFunctor} (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ)

/-- For a functor U on rings with points only in rings where p = 0, the endomorphism sending x
in U(B) to its image under b ↦ b^(p^j). -/
def frobEnd : U ⟶ U where
  app B := ↾fun x ↦ U.map (ofHom (frobPow (hU_char B x) j)) x
  naturality := by
    intros
    ext
    dsimp
    simp_rw [← U.map_comp_apply]
    congr 3
    aesop

/-- The absolute Frobenius acts trivially on ℓ-adic cohomology. Let p = 0 in every ring B in which
U has a point (`hU_char`). Then the endomorphism `New.Variety.ellAdicCohom.frobEnd` of U, which
moves a point x ∈ U(B) along the ring map b ↦ b^(p^j) of B, pulls back to the identity of
ℚ_ℓ ⊗ Hⁿ(U, ℤ_ℓ). -/
lemma ellAdicPull_frobEnd (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ) :
    ellAdicPull n (freeAb.map (mapOnTests (frobEnd hU_char j))) = 1 := by
  ext x
  refine congrArg (1 ⊗ₜ ·) ?_
  -- Frobenius as an endomorphism `η` of the functor `(A, x) ↦ A` on the category of points of `U`
  let η : elementsProj (testIncl ⋙ U) ⟶ elementsProj (testIncl ⋙ U) :=
    { app A := ⟨ofHom (frobPow (hU_char _ A.snd) j)⟩
      naturality _ _ _ := by
        ext
        exact (map_pow ..).symm }
  -- it acts trivially on the coefficients, since it fixes every prime ideal
  have h_coef : Functor.whiskerRight η (ellAdicCoeff (ℓ := ℓ)) ≫ 𝟙 _ = 𝟙 _ := by
    ext A ⟨⟨y⟩⟩
    -- the coefficients at `A` are functions on `Spec A`, moved along `comap` of `η`
    congrm ⟨⟨fun i ↦ ⟨_ ∘ ?_, _⟩⟩⟩
    show PrimeSpectrum.comap (Hom.hom (testIncl.map (η.app A))) = fun q ↦ q
    ext q
    simp [η, q.isPrime.pow_mem_iff_mem, NeZero.pos]
  -- pulling back to the category of points along the tautological point is injective
  refine (hasUniversalPoints_elements.isBijective n).injective ?_
  -- `frobEnd` moves the tautological point as `η` does
  have h_square : 𝟙 (freeAb.obj (onePointFunctor (testIncl ⋙ U).Elements)) ≫
      freeAbMap tautologicalSection ≫ Functor.whiskerRight η (freeAb.obj (testIncl ⋙ U)) =
        freeAbMap tautologicalSection ≫ (restrict (elementsProj (testIncl ⋙ U))
          ellAdicCoeff).functor.whiskerLeft (freeAb.map (mapOnTests (frobEnd hU_char j))) :=
    rfl
  calc
    _ = (Comparison.restrict (elementsProj _) ellAdicCoeff).pull
      (freeAbMap tautologicalSection ≫ Functor.whiskerRight η _) n x :=
      (map_pull_eq_pull_map h_square n x).symm.trans (H.map_id _)
    -- `η` can be moved from the point to the coefficients, where it is trivial
    _ = pull ⟨_, Functor.whiskerRight η ellAdicCoeff ≫ 𝟙 _⟩ (freeAbMap tautologicalSection) n x :=
      (DFunLike.congr_fun (pull_whiskerRight η ..) x).symm
    _ = _ := congrArg (fun c ↦ pull ⟨_, c⟩ (freeAbMap tautologicalSection) n x) h_coef

end New.Variety.ellAdicCohom
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-- Port shim: newer Mathlib's `isIntegral_ratCast_iff` (absent from the old Mathlib). -/
theorem isIntegral_ratCast_iff_port {R K : Type*} [CommRing R] [DivisionRing K] [CharZero K]
    [Algebra R ℚ] [Algebra R K] [IsScalarTower R ℚ K] {q : ℚ} :
    IsIntegral R (q : K) ↔ IsIntegral R q := by
  simpa using isIntegral_algebraMap_iff (R := R) (B := K) (x := q) (algebraMap ℚ K).injective

/-!
# Hecke elements in group rings, marked triples, local terms and neat levels

Hecke operators for a group `G` with a subgroup `K` are realised inside the group ring `k[G]`, so
they act on every representation of `G` without convolution. With this, the file sets up the data
for counting fixed points of Hecke correspondences for a CM field `E` over K₀ = ℚ(√-d₀). A rigidity
result for frames then shows that the objects counted have no automorphisms at deep level: levels
inside a large place are neat.

## Main definitions and results

* `New.Variety.fixedToEigen`: the elements that send `K`-fixed vectors to eigenvectors of a
  subgroup, in every representation.
* `New.Variety.MarkedTriple`, `New.Variety.countTerm`: triples (coset, rational matrix, mark) and
  the term that an orbit of triples contributes; `New.Variety.IsRegularHecke`: only separable
  matrices contribute.
* `New.Variety.IsSafe`, `New.Variety.invHeckeIsogeny`, `New.Variety.heckeSum`: the safe split places
  and the Hecke elements that appear in the congruence relation.
* `New.Variety.localTerm`: the local term of a fixed point, a polynomial whose coefficients are
  built from the roots of the characteristic polynomial.
* `New.Variety.IsSignedFrameFor.similitude_and_root_norm`: an automorphism scales the form, and its
  eigenvalues have equal moduli.
* `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`: if such an automorphism is congruent to
  `1` modulo an ideal of large norm, it is `1`.
* `New.Variety.eventually_isNeat`: hence levels inside a large place are neat.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K; for χ = 1, the K-fixed vectors.
* `New.ofSplitPlace`: For a split place w, the homomorphism sending g in GL_n(E_w) to the unitary
  finite adelic matrix with component g at w and 1 off w, w̄.
* `New.Variety.GU`: The unitary similitudes: the frames of the scalar forms `c • 1`, `c > 0`
  rational. `New.Variety.GUPlus`: those whose inverse has integral entries.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.stdLevel` is its subgroup of integral points, `New.stdSpace E n` the definite space with form
  `1`.
* `New.basicCosetRep U`: for a subspace U of k_wⁿ of dimension r (k_w the residue field at w), a
  chosen g in GL_n(E_w) with g and ϖg⁻¹ integral, det g of valuation r, and U the kernel of the
  reduction of g.
* `New.levelOf w H`: the elements of `New.stdLevel` whose reductions modulo the places `w i` lie in
  `H`; `New.classAut Γ K g`: the stabiliser Γ ∩ gKg⁻¹ of the coset gK.

## Relation to the literature

Known; see `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.TowerExistence` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

section GroupRingOperators

open _root_.MonoidAlgebra _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.QuotientGroup _root_.Representation

namespace New.Variety

variable {G : Type*} (k : Type*) [Group G] [CommRing k] (K : Subgroup G)

/-- The submodule of the group ring k[G] spanned by the basis elements [g] for g in D. -/
def spanOn (D : Set G) : Submodule k k[G] := span k (of k G '' D)

variable {k} {a b : k[G]} {W : Type*} [AddCommGroup W] [Module k W]

lemma asAlgebraHom_eq_sum_support (π : Representation k G W) :
    π.asAlgebraHom a = ∑ g ∈ a.coeff.support, a.coeff g • π g :=
  rfl

end New.Variety

end GroupRingOperators

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

/-!
## Rigidity of frames, neat levels and free action

Rigidity of frames, used to show that the objects counted have no automorphisms at deep level. A
matrix `x` over the finite adeles of the CM field `E` is a frame for the form `β`
(`New.Variety.IsFrameFor`) if `xᴴ β x` is the scalar matrix of a unit of `Ô ℚ`.
`New.Variety.IsSignedFrameFor x ℓ β` adds that `β` is positive definite at the infinite places other
than the base place `v₀`, and `β * ℓ` is so at `v₀`. `New.Variety.ratConj y ℓ` is `ℓ` conjugated by
the image of `y` under `Φ v₀`.
-/

end
end GRHReadable
end


