-- Prove2me | Definitions.hex_e7.hex_63.Def_GRHReadableT070
-- name    : GRHReadableT070
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:22:32.207758+00:00
-- url     : https://prove2.me/theorems/e7632a0f-dc4b-5b0a-a453-e2780de7ac60
-- title:
--   Definitions bundle GRHReadableT070 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 30 declarations of that development: 8 definitions, 1 inductive type or structure, 1 instance and 20 theorems. The definitions and types are `GRHReadable.New.Variety.ActsAsOnFrobeniusFixed`, `GRHReadable.New.Variety.HasCrysComparison`, `GRHReadable.New.Variety.IsPadicPeriodMap`, `GRHReadable.New.Variety.crysComparison`, `GRHReadable.New.Variety.periodTmul`, `GRHReadable.New.Variety.tiltTheory`, `GRHReadable.New.Variety.toGenericPoints`, `GRHReadable.New.Variety.toTwistAlg`, `GRHReadable.New.Variety.toTwistPoints`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.SmoothBaseChange`, `Lib.General.Geometry.PointsOfProperSchemes`, `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.CrystallineFrobenius`, `Lib.PadicComparison.Descent.AlmostDescent`, `Lib.PadicComparison.HodgeTate.PeriodMap`, `Lib.PadicComparison.Primitive.ComparisonTheorem`, `Lib.PadicComparison.Primitive.PeriodCoefficients`, `Lib.PadicComparison.Primitive.Periods`, `Lib.PadicHodge.ArtinSchreierSequence`, `Lib.Shimura.ThetaModuli.ThetaFamilyRigidity`.
--
--   **Imports.** It imports the bundles `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT048`, `GRHReadableT054`, `GRHReadableT055` and `GRHReadableT056` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT085`, `GRHReadableT086` and `GRHReadableT088`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_65.hex_de.Def_GRHReadableT054
import Definitions.hex_79.hex_da.Def_GRHReadableT055
import Definitions.hex_8f.hex_99.Def_GRHReadableT056

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.AlmostDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAdditiveModuleCatAddCommGrpCatModuleCoeff _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCoeffActionPadicTestGenericCoeff _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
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

/-- Every perfect O^♭-algebra b has a map y: b → b' of perfect O^♭-algebras that is onto on points
in tilts of p-adic tests, such that the points of b' in tilts of tests are acyclic for the
coefficients D ↦ D ⊗ N ⊗ 𝔪. The proof takes b' to be the tilt of one test through which all points
of b factor, or the zero ring if b has no point. -/
lemma exists_isPointwiseSurjective_and_isAcyclicAt (b : PerfectAlg OFlat) :
    ∃ (b' : PerfectAlg OFlat) (y : b ⟶ b'),
      IsPointwiseSurjective (perfectTilt.whiskerLeft (reprMap y)) ∧
      IsAcyclicAt perfectTilt (ι _ ⋙ moduleCoeff (almostCoeff N)) b' := by
  by_cases! h_point : ∃ c : PadicTest, Nonempty (b ⟶ perfectTilt.obj c)
  · -- b has a point. By `homTiltIso` the points of b in tilts are those of the ring O_C ⊗ W(b) in
    -- tests; all of them factor through one test c (`HasCoveringPoints.exists_surjective_point`);
    -- b' is its tilt.
    obtain ⟨c₀, ⟨f₀⟩⟩ := h_point
    let e := homTiltIso (b := b.obj)
    obtain ⟨c, y, hy⟩ := HasCoveringPoints.exists_surjective_point _ (e.hom.app c₀ ⟨f₀.hom⟩)
    refine ⟨perfectTilt.obj c, ⟨(e.inv.app c y).down⟩, fun d f ↦ ?_, ?_⟩
    · obtain ⟨g, hg⟩ := (e.symm.app d).toEquiv.surjective.comp (hy d) ⟨f.down.hom⟩
      exact ⟨⟨perfectTilt.map g.down⟩, congr(⟨⟨$((e.inv.naturality_apply ..).symm.trans hg).down⟩⟩)⟩
    · -- tilting is fully faithful, so c represents the points of its tilt
      exact isBijective_of_repr _ (pointMap_id_bijective_of_fullyFaithful (lift ..) _)
        (ConcreteCategory.bijective_of_isIso ((moduleCoeff _).map (𝟙 _)))
  · -- b has no point: b' is the zero ring, and both sides of the comparison vanish
    let zero : PerfectAlg OFlat := ⟨.of OFlat Unit, ⟨by simp⟩⟩
    let y : b ⟶ zero := ⟨CommAlgCat.ofHom default⟩
    have h_zero {A : AbFunctor PadicTest} (u v : freeAb.obj (perfectTilt ⋙ reprBy zero) ⟶ A) :
        u = v :=
      hom_ext fun d f ↦ (h_point d).elim (y ≫ f.down)
    refine ⟨zero, y, fun d f ↦ (h_point d).elim f.down, isBijective_reprBy_iff.mpr ⟨?_, ?_⟩⟩
    · -- the map from the value at the zero ring to the sections is bijective
      refine ⟨?_, fun s ↦ ⟨0, h_zero ..⟩⟩
      apply injective_of_subsingleton (α := ULift (Unit ⊗ _))
    · -- the higher cohomology vanishes, as the identity of `freeAb.obj (perfectTilt ⋙ reprBy zero)`
      -- is zero
      intro m
      exact H.subsingleton_of_id_eq_zero (h_zero ..) ..

end AlmostAcyclic

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.ArtinSchreierSequence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.OC end GRHReadable.New.OC
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OC end GRHReadable.New.Period.OC
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence

`New.Period.OFlat = O^♭` is the tilt of the ring of integers of `ℂ_p`, and `New.Period.CFlat = C^♭`
is its fraction field. We write `New.Period.WittCFlat = W(C^♭)` and `A_inf = W(O^♭)`; the prime is
fixed by `[ThePrime p]`, and `New.Gp p` is the Galois group of `ℚ̄_p` over `ℚ_p`. The ideal
`W(𝔪) = W(𝔪^♭)` of `A_inf` is introduced, and the sets `W(𝔪) + p ^ m W(C^♭)` serve as neighbourhoods
of `0` for which the Galois action on `W(C^♭)` is continuous. For a group Γ (`[GroupOverGp p]`,
elements of type `GroupOverGp.G`) that maps to `Gp p`, and a representation of Γ on a ℤ_p-module T,
the module W(C^♭) ⊗ T with the diagonal action of ℤ × Γ is built, together with base change of
linear and bilinear maps. For T = ℤ_p/p^m(1) this gives an Artin–Schreier sequence: φ − 1 is onto,
and its kernel modulo W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.

## Main definitions and results

* `New.Lift.wittOfMaxIdeal`: the kernel of the reduction `A_inf → W(k)`; by
  `New.Lift.mem_wittOfMaxIdeal` its elements are the Witt vectors none of whose coefficients is a
  unit.
* `New.Lift.WittCFlat.eventually_smul_sub_mem`: for `a`, `d` in `W(C^♭)` and `g` near `1` in
  `New.Gp p`, the element `(g • a - a) * d` lies in `W(𝔪) + p ^ m W(C^♭)`.
* `New.Lift.DiagTensor`: the module W(C^♭) ⊗ T with its diagonal action.
* `New.Lift.smallPart`: the A_inf-submodule W(𝔪^♭)·(1 ⊗ 1) of M = W(C^♭) ⊗ ℤ_p/p^m(1).
* `New.Lift.TateTwist.exists_eq_phi_smul_sub`,
  `New.Lift.TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem` and
  `New.Lift.TateTwist.eq_zero_of_mk_one_mem_smallPart`: φ − 1 is onto M, and its kernel modulo
  W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.
* `New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`: let ρ be a representation with
  ρ(g)y − y divisible by p^m for g near 1, and let L be a linear map from W(C^♭) ⊗ ρ into M. Then
  for each v, L(gv − v) lies in W(𝔪^♭)·(1 ⊗ 1) for g near 1.

Notions from other files:
* `New.Period.toWittResidue`: the ring map `A_inf = W(O^♭) → W(k)`, `k` the residue field of `O^♭`,
  that reduces each Witt coordinate.
* `New.Lift.FrobGroup Γ`: the group `ℤ × Γ`; `FrobGroup.snd` is the projection to `Γ`, `inr g` is
  `(0, g)` and `φ` is `(1, 1)`, which acts as the Frobenius.
* `New.Period.nearOne Γ`: the filter "near `1`" on `Γ`, pulled back from the neighbourhoods of `1`
  in `Gp p`.

## Relation to the literature

Known result: The Artin–Schreier–Witt resolution over the tilt. Only the φ−1 step of Herr's complex
is treated, on Witt vectors of the tilt of C_p modulo p^m, and the Γ-step is not treated. Source: L.
Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.
-/

noncomputable section

/-! ## The ideal W(𝔪^♭) and continuity of the Galois action on W(C^♭) -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.GRHReadable.Ideal _root_.Ideal _root_.RingHom _root_.Algebra _root_.Ideal.Algebra _root_.algebraMap _root_.Valued _root_.IsLocalRing _root_.IsLocalization _root_.MonoidWithZeroHom.ValueGroup₀ _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.GRHReadable.New.Variety _root_.NeZero _root_.Metric _root_.Perfection _root_.GRHReadable.New.OC _root_.GRHReadable.New.Period.OC _root_.nonZeroDivisors

variable {p : ℕ} [ThePrime p]

/-- The Teichmüller lift `[x]` of a non-unit `x` of `O^♭` lies in `W(𝔪^♭)`: its zeroth coordinate is
`x` and the others are `0`. -/
lemma teichmuller_mem_wittOfMaxIdeal {x : OFlat} (hx : ¬IsUnit x) :
    WittVector.teichmuller p x ∈ wittOfMaxIdeal :=
  mem_wittOfMaxIdeal.mpr fun
    | 0 => hx
    | n + 1 => by simp

end New.Lift

/-!
## The module W(C^♭) ⊗ T with its diagonal action

Let ρ be a representation of Γ on a ℤ_p-module T. `New.Lift.DiagTensor` ρ is W(C^♭) ⊗ T over ℤ_p,
with the action of ℤ × Γ (`New.Lift.FrobGroup`) given by m(a ⊗ t) = ma ⊗ ρ(m₂)t, where m₂ is the
image of m in Γ.
-/

/-!
## The Artin–Schreier sequence with coefficients ℤ/p^m(1)

Let M be W(C^♭) ⊗ ℤ_p/p^m(1): the module `New.Lift.DiagTensor` of the representation of Γ on ℤ_p/p^m
through the cyclotomic character `New.Period.χ`. In Lean this is
`Rep.of (charRep (QuotSpan (p ^ m)) χ)`, where `QuotSpan` is ℤ_p modulo the span of p^m and
`charRep` makes Γ act through χ.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.PeriodCoefficients
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.HodgeTatePair.instCategory _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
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

variable {K}

/-- For a period ring pair, `pFlat`, the class of `ξ` modulo `p`, kills `O♭ ⊗ S`. -/
lemma IsPeriodRingPair.pFlat_smul_eq_zero (hK : IsPeriodRingPair p S K) (x : OFlat ⊗[Ainf] S) :
    pFlat • x = 0 := by
  -- `pFlat` acts as `xi`, whose image in `S` is a multiple of `p`; and `p = 0` in `OFlat ⊗ S`.
  have h_dvd : (p : OFlat ⊗[Ainf] S) ∣ algebraMap Ainf (OFlat ⊗[Ainf] S) xi := by
    simpa using map_dvd (includeRight (R := Ainf) (A := OFlat)) hK.dvd_xi
  change xi • x = 0
  simpa [Algebra.smul_def, natCast_eq_zero_of_algebra_oFlat] using h_dvd.mul_right x

end PeriodPairs

/-! ## Passing bijectivity from almost coefficients to period coefficients -/

section PeriodLifting

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.Module _root_.LinearMap _root_.TensorProduct.AlgebraTensorModule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.WittVector _root_.AdicCompletion _root_.Submodule _root_.ModuleCat _root_.GRHReadable.New.Variety.Comparison _root_.AddCommGrpCat

/-- If `p * y` lies in `W(𝔪) = wittOfMaxIdeal`, for `𝔪` the maximal ideal of `O♭`, so does `y`:
`W(𝔪)` is the kernel of the map to the Witt vectors of the residue field, a domain in which
`p ≠ 0`. -/
lemma mem_wittOfMaxIdeal_of_natCast_mul_mem {p : ℕ} [ThePrime p] {y : Ainf}
    (h : (p : Ainf) * y ∈ wittOfMaxIdeal) : y ∈ wittOfMaxIdeal := by
  aesop (add simp [wittOfMaxIdeal, p_nonzero])

/-- There is a linear map `W(𝔪) → 𝔪` that is onto with kernel `p W(𝔪)`: the zeroth coordinate.
Here `𝔪` is the maximal ideal of `O♭` and `W(𝔪) = wittOfMaxIdeal`. -/
lemma exists_isReductionMod_wittOfMaxIdeal {p : ℕ} [ThePrime p] :
    ∃ c : wittOfMaxIdeal →ₗ[Ainf] MaxIdealFlat, IsReductionMod p c := by
  let c : wittOfMaxIdeal →ₗ[Ainf] MaxIdealFlat := (Algebra.linearMap Ainf OFlat).restrict
    (q := (IsLocalRing.maximalIdeal OFlat).restrictScalars Ainf) fun _ hx ↦
      mem_wittOfMaxIdeal.mp hx 0
  obtain ⟨(h_mod : IsReductionMod p (constantCoeff : Ainf →+* OFlat)), -⟩ :=
    isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat OFlat
  refine ⟨c, ?_, ?_⟩
  · -- Onto: `y ∈ 𝔪` is the zeroth coordinate of its Teichmüller lift `[y] ∈ W(𝔪)`.
    exact fun y ↦ ⟨⟨teichmuller p (y : OFlat), teichmuller_mem_wittOfMaxIdeal y.prop⟩, rfl⟩
  -- The kernel: `c x = 0` says that the zeroth coordinate of `x` vanishes, that is, `x ∈ p A_inf`;
  -- and if `p y` lies in `W(𝔪)` then so does `y`.
  rintro ⟨x, hx⟩
  have h_zero_iff : c ⟨x, hx⟩ = 0 ↔ x ∈ Set.range fun y : Ainf ↦ p • y :=
    Subtype.ext_iff.trans (h_mod.right x)
  refine h_zero_iff.trans ?_
  suffices h_iff : (∃ y : Ainf, p * y = x) ↔ ∃ y ∈ wittOfMaxIdeal, p * y = x by
    simpa [Subtype.ext_iff] using h_iff
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, mem_wittOfMaxIdeal_of_natCast_mul_mem hx, rfl⟩
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩

/-- There are `S`-linear maps between `S ⊗ W(𝔪)` and `S`, with `W(𝔪) = wittOfMaxIdeal`, that compose
to `τ` in both orders: `s ⊗ w ↦ w s` and `s ↦ s ⊗ τ`. -/
lemma exists_comp_eq_tau_smul_id {p : ℕ} [ThePrime p] (S : Type*) [CommRing S] [Algebra Ainf S] :
    ∃ (u : S ⊗[Ainf] wittOfMaxIdeal →ₗ[S] S) (v : S →ₗ[S] S ⊗[Ainf] wittOfMaxIdeal),
      v ∘ₗ u = algebraMap Ainf S tau • LinearMap.id ∧
      u ∘ₗ v = algebraMap Ainf S tau • LinearMap.id := by
  refine ⟨liftBaseChange S (wittOfMaxIdeal.subtype.smulRight 1),
    toSpanSingleton S _ (1 ⊗ₜ ⟨tau, toWittResidue_tau⟩), ?_, ?_⟩
  · -- On `1 ⊗ w` both sides are `1 ⊗ w τ`: the scalar `w`, or `τ`, moves through the tensor sign.
    ext w
    have h_comm : (w : Ainf) • (⟨tau, toWittResidue_tau⟩ : wittOfMaxIdeal) = tau • w :=
      Subtype.ext (mul_comm _ _)
    simp [← tmul_smul, h_comm]
  · -- `u (v 1) = u (1 ⊗ τ) = τ`.
    ext
    simp [Algebra.algebraMap_eq_smul_one]

/-- The completed step of `CoeffCompBijective.periodAlg_of_almostCoeff`. Let `ψ`, `ψ'` be functors
to `O♭`-algebras with perfect values on which `pFlat` is regular, compared by `β` along `φ`, and let
`S` be a `p`-torsion-free `A_inf`-algebra; `α : N' ⟶ φ ⋙ N` compares `N` and `N'`, the functors on
`C` and `C'` whose cohomology is taken. If the comparison is bijective for the coefficients
`b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪`, then it is bijective for the coefficients `b ↦ ((S ⊗ W(𝔪)) ⊗ W(b))^`. Here
`𝔪` is the maximal ideal of `O♭`, `W(𝔪) = wittOfMaxIdeal`, and `^` is the `p`-adic completion. -/
lemma CoeffCompBijective.completion_wittOfMaxIdeal_of_almostCoeff {C C' : Type 1}
    [Category C] [Category C'] {p : ℕ} [ThePrime p] {N : AbFunctor C} {N' : AbFunctor C'}
    {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {S : Type} [CommRing S] [Algebra Ainf S]
    (h_reg : IsSMulRegular S p) {ψ : C ⥤ CommAlg OFlat} {ψ' : C' ⥤ CommAlg OFlat}
    {β : φ ⋙ ψ ⟶ ψ'} (hψ : ∀ A : C, IsPerfectTorsionFree (ψ A))
    (hψ' : ∀ A : C', IsPerfectTorsionFree (ψ' A))
    (h_red : CoeffCompBijective β α (almostCoeff (OFlat ⊗[Ainf] S))) :
    CoeffCompBijective β α ((asModules (wittFunctor (k := OFlat)) ⋙
      tensorWith S (S ⊗[Ainf] wittOfMaxIdeal)) ⋙ moduleCompletion S p) := by
  -- Put `P b = (S ⊗ W(𝔪)) ⊗ W(b)`. The zeroth coordinates give a natural map
  -- `red b : P b → b ⊗ (O♭ ⊗ S) ⊗ 𝔪` that kills `p` and is reduction modulo `p` for perfect `b`.
  -- It induces `redCompl` on the completion of `P`, to which the adic step lifts `h_red`.
  obtain ⟨(h_modW : IsReductionMod p (constantCoeff : Ainf →+* OFlat)),
    (h_witt : IsCompleteTorsionFree Ainf), -⟩ :=
      isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat OFlat
  obtain ⟨c, hc⟩ : ∃ c : wittOfMaxIdeal →ₗ[Ainf] MaxIdealFlat, IsReductionMod p c :=
    exists_isReductionMod_wittOfMaxIdeal
  let P : CommAlg OFlat ⥤ ModuleCat S :=
    asModules (wittFunctor (k := OFlat)) ⋙ tensorWith S (S ⊗[Ainf] wittOfMaxIdeal)
  let Q : ModuleCat S ⥤ ModuleCat S := moduleCompletion S p
  -- `red b` takes zeroth coordinates, applies `c`, then rearranges the factors.
  have h_smul : CompatibleSMul Ainf OFlat (OFlat ⊗[Ainf] S) MaxIdealFlat :=
    CompatibleSMul.of_algebraMap_surjective (OFlat ⊗[Ainf] S) MaxIdealFlat h_modW.left
  let rearrange (b : CommAlg OFlat) : S ⊗[Ainf] MaxIdealFlat ⊗[Ainf] b ≃ₗ[Ainf]
      b ⊗[OFlat] (OFlat ⊗[Ainf] S ⊗[OFlat] MaxIdealFlat) :=
    TensorProduct.comm Ainf (S ⊗[Ainf] MaxIdealFlat) b ≪≫ₗ
      LinearEquiv.restrictScalars Ainf
        ((cancelBaseChange Ainf OFlat OFlat b (S ⊗[Ainf] MaxIdealFlat)).symm ≪≫ₗ .lTensor b
          ((assoc Ainf Ainf OFlat OFlat S MaxIdealFlat).symm ≪≫ₗ
            equivOfCompatibleSMul OFlat Ainf OFlat (OFlat ⊗[Ainf] S) MaxIdealFlat))
  let red (b : CommAlg OFlat) : P.obj b →+ (almostCoeff (OFlat ⊗[Ainf] S)).obj b :=
    ((rearrange b).toLinearMap ∘ₗ (c.lTensor S).rTensor b ∘ₗ
      (wittConstCoeff b).lTensor _).toAddMonoidHom
  have h_red_zero (b : CommAlg OFlat) :
      ∀ x ∈ Ideal.span {(p : S)} ^ 1 • (⊤ : Submodule S (P.obj b)), red b x = 0 := by
    -- A multiple of `p` goes to `p` times an element of an `O♭`-module, where `p = 0`.
    intro x hx
    obtain ⟨y, rfl⟩ : ∃ y : P.obj b, p ^ 1 • y = x := nsmulRange.mem_span_pow_smul_top_iff.mp hx
    simp [natCast_eq_zero_of_algebra_oFlat, ← Nat.cast_smul_eq_nsmul OFlat]
  have h_red_nat {b b' : CommAlg OFlat} (f : b ⟶ b') :
      (red b').comp (P.map f).hom.toAddMonoidHom =
        ((almostCoeff (OFlat ⊗[Ainf] S)).map f).hom.toAddMonoidHom.comp (red b) :=
    tmul_ext fun _ _ ↦ rfl
  -- For perfect `b`, `red b` is reduction modulo `p`: so is `wittConstCoeff b`, and `c` becomes
  -- bijective after tensoring with `b`, which `p` kills.
  have h_red_mod (b : CommAlg OFlat) [PerfectRing b p] : IsReductionMod p (red b) := by
    have h_bij : Bijective ((rearrange b).toLinearMap ∘ₗ (c.lTensor S).rTensor b) :=
      (rearrange b).bijective.comp
        ((hc.lTensor _).bijective_rTensor _ (by simp [natCast_eq_zero_of_algebra_oFlat]))
    have h_mod : IsReductionMod p ((wittConstCoeff b).lTensor (S ⊗[Ainf] wittOfMaxIdeal)) :=
      (isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat b).left.lTensor _
    exact ⟨h_bij.surjective.comp h_mod.left,
      fun x ↦ (map_eq_zero_iff _ h_bij.injective).trans (h_mod.right x)⟩
  -- As `red b` kills `p P b`, it induces a natural map on the completion, via `P b / p`.
  let redCompl : (P ⋙ Q) ⋙ forget₂ _ Ab ⟶ almostCoeff (OFlat ⊗[Ainf] S) ⋙ forget₂ _ Ab :=
    { app b := ofHom <| (QuotientAddGroup.lift _ (red b) (h_red_zero b)).comp
        (AdicCompletion.eval _ _ 1).toAddMonoidHom
      naturality _ _ f :=
        ConcreteCategory.coe_ext (map_ext _ fun x ↦ DFunLike.congr_fun (h_red_nat f) (x 1)) }
  have h_fg : (Ideal.span {(p : S)}).FG := fg_span_singleton _
  have h_compl_mod (b : CommAlg OFlat) [PerfectRing b p] :
      IsReductionMod p fun y : (P ⋙ Q).obj b ↦ redCompl.app b y := by
    refine ⟨.of_comp (g := of _ _) (h_red_mod b).left,
      fun y : AdicCompletion (Ideal.span {(p : S)}) (P.obj b) ↦ ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : P.obj b,
        (Ideal.span {(p : S)} ^ 1 • (⊤ : Submodule S (P.obj b))).mkQ x = y.val 1 :=
      mkQ_surjective _ (y.val 1)
    -- `redCompl y = red x`, and `x ∈ p P b` if and only if `y` vanishes modulo `p`.
    have hxy : redCompl.app b y = red b x := congrArg (Quot.lift _ _) hx.symm
    have h_ker : y ∈ (AdicCompletion.eval (Ideal.span {(p : S)}) (P.obj b) 1).ker ↔
        y ∈ nsmulRange p _ := by
      rw [← pow_smul_top_eq_ker_eval h_fg, nsmulRange.mem_span_pow_smul_top_iff, pow_one]
    have h_rep_zero : y.val 1 = 0 ↔ x ∈ nsmulRange p _ := by
      rw [← hx, mkQ_apply, Submodule.Quotient.mk_eq_zero, nsmulRange.mem_span_pow_smul_top_iff,
        pow_one]
    show redCompl.app b y = 0 ↔ ∃ z, p • z = y
    rw [hxy, (h_red_mod b).right x]
    exact h_rep_zero.symm.trans h_ker
  -- So on values with `IsPerfectTorsionFree` the sequence of `p` and `redCompl` is short exact.
  have h_exact {D : Type 1} [Category D] {χ : D ⥤ CommAlg OFlat}
      (hχ : ∀ A : D, IsPerfectTorsionFree (χ.obj A)) :
      ModShortExact (Φ := χ ⋙ P ⋙ Q) (G := moduleCoeff (χ ⋙ almostCoeff (OFlat ⊗[Ainf] S)))
        (p : S) (whiskerRight (χ.whiskerLeft redCompl) uliftFunctor) := by
    refine modShortExact_of_isReductionMod (Φ := χ ⋙ P ⋙ Q) (q := χ.whiskerLeft redCompl) fun A ↦ ?_
    have h_perf : PerfectRing (χ.obj A) p := (hχ A).left
    have h_reg_tensor : IsSMulRegular (S ⊗[Ainf] wittOfMaxIdeal) p :=
      isSMulRegular_tensor_of_flat_mod c h_modW hc
        (h_witt.regular.submodule (wittOfMaxIdeal.restrictScalars ℕ) _) h_reg
    exact ⟨Adic.isSMulRegular_completion (isSMulRegular_tensor_witt h_reg_tensor (hχ A)),
      h_compl_mod _⟩
  -- A comparison of derived complete cohomology groups is bijective if it is so modulo `p`.
  have h_dc {D : Type 1} [Category D] (χ : D ⥤ CommAlg OFlat) (L : AbFunctor D) (n : ℕ) :
      IsDerivedComplete (p : S) (H L (moduleCoeff (χ ⋙ P ⋙ Q)) n) :=
    .cohomology (fun _ ↦ .of_isAdicComplete (isAdicComplete h_fg)) L n
  refine .of_mod (h_exact hψ) (h_exact hψ') ?_ (fun n _ ↦ h_dc ψ N n) (h_dc ψ' N') h_red
  -- The square of `redCompl` and `β` commutes: it is its naturality, read in `ULift`.
  ext A x
  exact congrArg ULift.up (ConcreteCategory.congr_hom (redCompl.naturality (β.app A)) x.down)

/-- After `p`-adic completion and `K ⊗ –`, the functors `b ↦ (S ⊗ W(𝔪)) ⊗ W(b)` and
`b ↦ S ⊗ W(b)` are isomorphic, for a period ring pair `(S, K)`: tensored with `W(b)`, the maps of
`exists_comp_eq_tau_smul_id` compose to `τ`, a unit of `K`. Here `W(𝔪) = wittOfMaxIdeal`, for `𝔪`
the maximal ideal of `O♭`. -/
lemma nonempty_completion_wittOfMaxIdeal_iso {p : ℕ} [ThePrime p] {S K : Type}
    [CommRing S] [Algebra Ainf S] [CommRing K] [Algebra S K] (hK : IsPeriodRingPair p S K) :
    Nonempty ((asModules (wittFunctor (k := OFlat)) ⋙ tensorWith S (S ⊗[Ainf] wittOfMaxIdeal)) ⋙
        moduleCompletion S p ⋙ tensorWith K K ≅
      asModules (wittFunctor (k := OFlat) ⋙ algBaseChange S) ⋙ moduleCompletion S p ⋙
        tensorWith K K) := by
  let P : CommAlg OFlat ⥤ ModuleCat S :=
    asModules (wittFunctor (k := OFlat)) ⋙ tensorWith S (S ⊗[Ainf] wittOfMaxIdeal)
  let Q : ModuleCat S ⥤ ModuleCat S := moduleCompletion S p
  let B : CommAlg OFlat ⥤ CommAlg S := wittFunctor (k := OFlat) ⋙ algBaseChange S
  let G : ModuleCat S ⥤ ModuleCat K := Q ⋙ tensorWith K K
  let τ : S := algebraMap Ainf S tau
  obtain ⟨u₀, v₀, huv₀, hvu₀⟩ := exists_comp_eq_tau_smul_id (p := p) S
  -- Tensoring `u₀`, `v₀` with `W(b)` gives maps `u`, `v` between `P b` and `B b` that compose to
  -- `τ` in both orders.
  let u : P ⟶ asModules B :=
    { app _ := ↟(rTensor _ _ u₀)
      naturality b b' f := hom_ext (tmul_ext fun _ _ ↦ rfl) }
  let v (b : CommAlg OFlat) : (asModules B).obj b ⟶ P.obj b := ↟(rTensor _ _ v₀)
  have huv (b : CommAlg OFlat) : u.app b ≫ v b = τ • 𝟙 (P.obj b) :=
    hom_ext (tmul_ext fun m x ↦ congrArg (fun w ↦ w ⊗ₜ x) (LinearMap.congr_fun huv₀ m))
  have hvu (b : CommAlg OFlat) : v b ≫ u.app b = τ • 𝟙 ((asModules B).obj b) :=
    hom_ext (tmul_ext fun m x ↦ congrArg (fun w ↦ w ⊗ₜ x) (LinearMap.congr_fun hvu₀ m))
  -- `G` sends multiplication by `τ` to a bijection, as `τ` is a unit of `K`.
  have h_tau {X Y : ModuleCat S} (f : X ⟶ Y) (g : Y ⟶ X) (hgf : g ≫ f = τ • 𝟙 Y) :
      Bijective (G.map g ≫ G.map f) := by
    have h_Q : Q.map (τ • 𝟙 Y) = τ • 𝟙 (Q.obj Y) := hom_ext (map_ext'' _ rfl)
    rw [← G.map_comp, hgf, Functor.comp_map, h_Q]
    -- On `K ⊗ Q Y`, `τ • –` is multiplication by the unit `τ` of `K`.
    have h_fun : ⇑(ConcreteCategory.hom ((tensorWith K K).map (τ • 𝟙 (Q.obj Y)))) =
        fun a : K ⊗[S] Q.obj Y ↦ algebraMap S K τ • a := by
      refine funext fun a : K ⊗[S] Q.obj Y ↦ ?_
      -- Both sides are `τ • a`: `simp` unfolds the base change, and the rest is by definition.
      simp [tensorWith, algebraMap_smul]
      rfl
    rw [h_fun]
    exact hK.isUnit_tau.smul_bijective
  exact ⟨isoOfAppBijective (whiskerRight u G) fun b ↦
    ⟨.of_comp (h_tau _ _ (huv b)).injective, .of_comp (h_tau _ _ (hvu b)).surjective⟩⟩

/-- Let `ψ`, `ψ'` be functors to `O♭`-algebras with perfect values on which `pFlat` is regular,
compared by `β` along `φ`, and let `α : N' ⟶ φ ⋙ N`. Let `S` be an `A_inf`-algebra and `K` a flat
`S`-algebra that form a `New.Variety.IsPeriodRingPair`. Suppose that the cohomology of `N` commutes
with flat extension of coefficients. Suppose also that the cohomology of `N'` commutes with `K ⊗ –`
for coefficients that factor through `ψ'`. If the comparison is bijective for the coefficients
`b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪`, `𝔪` the maximal ideal of `O♭`, then it is bijective for the
coefficients `b ↦ K ⊗ (S ⊗ W(b))^`, with `^` the `p`-adic completion. -/
lemma CoeffCompBijective.periodAlg_of_almostCoeff {C C' : Type 1} [Category C] [Category C'] {p : ℕ}
    [ThePrime p] {N : AbFunctor C} {N' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N}
    (hN : HasFlatBaseChange N) {S K : Type} [CommRing S] [Algebra Ainf S] [CommRing K] [Algebra S K]
    [Flat S K] (hK : IsPeriodRingPair p S K) {ψ : C ⥤ CommAlg OFlat} {ψ' : C' ⥤ CommAlg OFlat}
    {β : φ ⋙ ψ ⟶ ψ'}
    (hN' : ∀ G : CommAlg OFlat ⥤ ModuleCat S,
      AllBijective fun n : ℕ ↦ baseChangeMap K K N' (ψ' ⋙ G) n)
    (hψ : ∀ A : C, IsPerfectTorsionFree (ψ A)) (hψ' : ∀ A : C', IsPerfectTorsionFree (ψ' A))
    (h_red : CoeffCompBijective β α (almostCoeff (OFlat ⊗[Ainf] S))) :
    CoeffCompBijective β α (asModules (periodAlg S) ⋙ tensorWith K K) := by
  -- Put `P b = (S ⊗ W(𝔪)) ⊗ W(b)`. Bijectivity lifts from `h_red` to the completion of `P` and
  -- passes to `K ⊗ –` by flatness. After completion and `K ⊗ –`, `P` is isomorphic to
  -- `b ↦ S ⊗ W(b)`, as `τ` is a unit of `K`.
  let P : CommAlg OFlat ⥤ ModuleCat S :=
    asModules (wittFunctor (k := OFlat)) ⋙ tensorWith S (S ⊗[Ainf] wittOfMaxIdeal)
  let B : CommAlg OFlat ⥤ CommAlg S := wittFunctor (k := OFlat) ⋙ algBaseChange S
  let G : ModuleCat S ⥤ ModuleCat K := moduleCompletion S p ⋙ tensorWith K K
  have h_cpl : CoeffCompBijective β α (P ⋙ moduleCompletion S p) :=
    .completion_wittOfMaxIdeal_of_almostCoeff hK.regular hψ hψ' h_red
  obtain ⟨U⟩ : Nonempty (P ⋙ G ≅ asModules B ⋙ G) := nonempty_completion_wittOfMaxIdeal_iso hK
  -- Transport along `U` and along `moduleCompletionIso`, which compares the completions of
  -- modules and of algebras.
  let V : P ⋙ G ≅ B ⋙ asModules (algCompletion S p) ⋙ tensorWith K K :=
    U ≪≫ B.isoWhiskerLeft (isoWhiskerRight (moduleCompletionIso S p) _)
  let γ := isoWhiskerRight V (moduleCoeff (𝟭 (ModuleCat K)))
  refine (isBijective_iff_of_coeff_iso (c := ⟨φ, _⟩) (ψ.whiskerLeft γ.hom) _
    (whiskerLeft_comp_whiskerRight β γ.hom)).mp ?_
  -- By `hN` and `hN'`, `K ⊗ –` carries `h_cpl` to the coefficients `P ⋙ G`.
  exact (IsBijective.baseChangeMap_bijective_iff h_cpl hN).mp (hN' _)

end PeriodLifting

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

section TiltedTheory

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.PrimeSpectrum _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.CategoryTheory.MonoidalCategory _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.RingHom _root_.IsLocalization _root_.CategoryTheory.Functor.IsLocalization _root_.IsLocalization.Away _root_.NeZero _root_.Perfection _root_.LocallyConstant _root_.Submodule _root_.CommAlgCat _root_.ZMod

/-- The theory (`New.Variety.Theory`, for the prime `ℓ = p`) on `p`-adic tests along `R ↦ R[1/p]`
(`New.Variety.genericTestOver`), with coefficients `R ↦ R♭ ⊗_{O♭} M`. It needs `p` invertible in
`Ω`, and every perfect `O♭`-algebra acyclic for these coefficients (`ac`,
`New.Variety.IsAcyclicOnPerfect`). For an ideal `I` of `R[1/p]`, the maps of tests that kill `I` are
those whose tilt factors, uniquely, through the perfect quotient `R♭ ⧸ J`, with
`J = PadicTest.tiltNearZeros c I`. Besides `p` killing the coefficients and Zariski descent (tilting
and `· ⊗ M` keep products), this gives the two other properties of a theory: restriction of
cohomology to these maps is onto, and a section that dies along them vanishes near every maximal
ideal containing `I`. -/
def tiltTheory {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  let J (c : PadicTest) (I : Ideal c.GenericRing) : Ideal (TiltRing c) :=
    c.nearZeros I fun f ↦ ker (tilt.map f).hom
  -- The maps that kill `I` are those whose tilt factors, uniquely, through the perfect algebra
  -- `TiltRing c ⧸ J c I`.
  have h_supp (c : PadicTest) (I : Ideal c.GenericRing) :=
    surjective_and_map_eq_zero_of_quotient_sieve tilt
      (R := killingMaps (ringOf (genericTestOver Ω)) I)
      (CommAlgCat.ofHom (mkₐ OFlat (J c I)))
      (fun {d} f hf ↦ by
        have h_kill : ∀ y ∈ J c I, (tilt.map f).hom y = 0 := fun y ⟨a, ha, hy⟩ ↦
          hy d f (by simp [show mapGeneric f a = 0 from le_comap_of_map_le hf.le ha])
        refine ⟨ofHom (liftₐ _ (tilt.map f).hom h_kill), rfl, fun g hg ↦ ?_⟩
        ext ⟨y⟩
        exact ConcreteCategory.congr_hom hg y)
      (fun f g hg ↦ (map_eq_bot_iff_le_ker _).2 <| c.le_ker_of_tiltNearZeros_le_ker I f fun y hy ↦
        RingHom.mem_ker.mpr <| (ConcreteCategory.congr_hom hg y).symm.trans
          (mk_ker.ge.trans (ker_le_comap (K := ker g.hom) _) hy))
      (@ac (CommAlgCat.of OFlat (c.TiltRing ⧸ J c I)) (c.perfectRing_quotient_tiltNearZeros I))
  { functor := tilt ⋙ moduleCoeff (tensorCoeff M)
    prime_smul_eq_zero c x := ULift.down_injective (show p • x.down = 0 by
      simp [natCast_eq_zero_of_algebra_oFlat, ← Nat.cast_smul_eq_nsmul OFlat])
    -- Zariski descent: tilting and `· ⊗ M` keep the product of two tests. The rings `R[1/p]` do
    -- not depend on the ground field in `hasZariskiDescent_genericOver`, so `ℚ` will do.
    zariski_descent :=
      letI : EmbeddedInQpBar p ℚ := {}
      hasZariskiDescent_genericOver (k := ℚ) (𝟭 PadicTest)
        ⟨exists_isQuotientByElem, fun f g hfg ↦ (bijective_prod_tilt f g hfg).map_prod
          (moduleCoeff (MonoidalCategory.tensorRight M) ⋙ forget AddCommGrpCat)⟩
    -- By `h_supp` it is enough that `R♭ ⊗ M → (R♭ ⧸ J) ⊗ M` is onto.
    restrict_surjective c I :=
      (h_supp c I).1 (ULift.map_surjective.2 (LinearMap.rTensor_surjective M Quot.exists_rep))
    dies_near c I x hx n hn hI := by
      -- By `h_supp`, `x` has image zero in `(R♭ ⧸ J) ⊗ M`.
      obtain ⟨a, ha, h_dies⟩ :=
        c.mem_nearZeros_of_rTensor_eq_zero I M x.down (congrArg ULift.down ((h_supp c I).2 x hx))
      -- `1 - a ∉ n`, since `a ∈ I ≤ n` and `1 ∉ n`.
      exact ⟨(1 - a : c.GenericRing), (n.sub_mem_iff_left (hI ha)).1.mt n.one_notMem, fun d f hf ↦
        congrArg _ (h_dies d f hf)⟩ }

end TiltedTheory

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.PointsOfProperSchemes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperOfHasProjEmbedding _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

/-!
## Separatedness, affine covers and étale atlases for points

The passage from schemes to functors of points: for a scheme `W` over `Spec R` and an `R`-algebra
`k`, `New.Variety.algPointsOf k R W` sends a `k`-algebra `A` to `W(A)`.

* `New.Variety.isOpenSubfunctor_of_landsIn`: the points that land in an open subset form an open
  subfunctor.
-/

section ProperAtlas

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.Over _root_.CategoryTheory.Category _root_.RingHom _root_.CommAlgCat _root_.AlgebraicGeometry.HasRingHomProperty _root_.ULift _root_.CategoryTheory.ULift

namespace New.Variety

variable {k : Type} [CommRing k] {R : CommRingCat} [Algebra R k] {W : Over (Spec R)}

/-- Let `ι` be a functor to `k`-algebras whose values are comparable rings
(`New.Variety.IsComparableRing`). If `W` is proper over `Spec R`, its functor of points is
separated, and one point with values in a `k`-algebra `B` gives, along the maps `B → ι c`, all the
points of `W` with values in each `ι c` (`New.Variety.IsAffinelyCovered`). -/
lemma isAffinelyCovered_algPointsOf {C : Type 1} [Category C] {ι : C ⥤ CommAlg k}
    (h_comparable : ∀ c : C, IsComparableRing (id : ι c → ι c)) (W : Over (Spec R))
    [IsProper W.hom] : IsAffinelyCovered ι (algPointsOf k R W) := by
  -- Take the affine scheme `Spec T` of `exists_locallyOfFiniteType_forall_factors` for the base
  -- change of `W` to `k`: every point with values in a comparable ring factors through `t`.
  let b : Spec (.of k) ⟶ Spec R := specMap (algebraMap R k)
  obtain ⟨T, t, -, h_lift⟩ := exists_locallyOfFiniteType_forall_factors (snd W.hom b)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CommRingCat.of k ⟶ T, Spec.map ρ = t ≫ snd W.hom b := map_surjective _
  let : Algebra k T := ρ.hom.toAlgebra
  -- `t` followed by the first projection is a `T`-point of `W` over `Spec R`.
  have h_w : (t ≫ fst W.hom b) ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap R k) ≫ ρ) := by
    rw [Spec.map_comp, hρ, assoc, assoc, condition]
  let y : PointsIn (R := R) W (.of k T) := ⟨homMk (t ≫ fst W.hom b) h_w⟩
  refine ⟨isSeparatedFunctor_algPointsOf, .of k T, y, fun c (x : PointsIn W (ι c)) ↦ ?_⟩
  -- A point `x` gives a point `x'` of the base change, which factors through `t` along some `u`.
  obtain ⟨x', hx'_fst, hx'_snd⟩ : ∃ x' : Spec (.of (ι c)) ⟶ Limits.pullback W.hom b,
      x' ≫ fst W.hom b = x.down.left ∧ x' ≫ snd W.hom b = specMap (algebraMap k (ι c)) :=
    exists_lift _ _ _ _ (left_comp_hom x)
  obtain ⟨u, hu⟩ : ∃ u : T ⟶ .of (ι c), Spec.map u ≫ t = x' := h_lift _ (h_comparable c) x'
  -- Second projection: `u` is a map of `k`-algebras.
  have h_snd : Spec.map u ≫ Spec.map ρ = specMap (algebraMap k (ι c)) := by
    rw [hρ, reassoc_of% hu, hx'_snd]
  obtain ⟨φ, hφ⟩ := exists_hom_specMap_eq (A := .of k T) u h_snd
  -- First projection: it sends `y` to `x`.
  have h_fst : specMap (φ.hom : T →+* ι c) ≫ t ≫ fst W.hom b = x.down.left := by
    rw [hφ, reassoc_of% hu, hx'_fst]
  exact ⟨⟨φ⟩, PointsIn.eq_of_left_eq (x := y.map φ) h_fst⟩

end New.Variety

end ProperAtlas

/-!
## Homomorphisms from relations total on an fpqc cover

`New.Variety.exists_hom_of_rel` uses that representable functors are sheaves for the fpqc topology.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.SmoothBaseChange
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {C : Type _} [Category C] {ℓ : ℕ} {R : CommRingCat} {A : Type} [CommRing A]
  [Algebra R A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} (D : ComparedTheory g)

/-- Let `A` be a valuation ring of `Ω` (a `ClosurePlace`) with the prime `p` in its maximal ideal.
Then `A` has rank one: for every nonzero `a ∈ A`, the maximal ideal lies in the radical of `(a)`. -/
lemma maximalIdeal_le_radical_span {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) (a : A⁰) : IsLocalRing.maximalIdeal A ≤ radical (span {(a : A)}) := by
  -- `A` comes from `PadicAlgCl p`, whose valuation has rank one: a nonzero `a` divides a power of
  -- any nonunit.
  obtain ⟨j, hj⟩ : ∃ j : Ω →+* PadicAlgCl p, (New.intQpBar p).comap j = A :=
    exists_comap_intQpBar_eq hp
  subst hj
  have h_int : (Valued.v.comap j).Integers ((New.intQpBar p).comap j) :=
    Valuation.integer.integers _
  -- A power of a value below one drops below any positive value. So a nonunit `b` (valuation
  -- below one) has a power `b ^ n` of valuation at most that of `a` (positive): `a ∣ b ^ n`.
  have h_pow_le {r s : NNReal} (hr : 0 < r) (hs : s < 1) : ∃ n : ℕ, s ^ n ≤ r :=
    (exists_pow_lt_of_lt_one hr hs).imp fun _ ↦ le_of_lt
  intro b
  simp +contextual [radical, mem_span_singleton, h_int.dvd_iff_le, isUnit_iff_dvd_one, h_pow_le]

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.ComparisonMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.Envelope end GRHReadable.New.Variety.Envelope
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.TimesBNat end GRHReadable.New.Variety.TimesBNat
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

/-- For a functor P from O_C-algebras to types, `HasCrysComparison P` says that restriction along
`New.Variety.crysThickening` and `New.Variety.testToPdReduction` is bijective in every degree. It
goes from the cohomology of D ↦ P(D/𝔡(D)) on p-torsion-free p-complete A_max-algebras D, with
coefficients B_max ⊗ D, to that of S ↦ P(S) on p-adic tests, with coefficients B_max ⊗ D_S,
D_S = `crysThickening` S. -/
def HasCrysComparison : CommAlg OC ⥤ Type 1 → Prop :=
  (Comparison.restrict crysThickening crysPeriodCoeff).IsBijectiveOn testToPdReduction

end CrystallineEtale

/-!
## Root systems of a unit form a line on p-torsion-free p-complete A_max-algebras

Here 𝔡(D) is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and a unit is taken
in D/𝔡(D).
-/

/-!
## The comparison on a chart étale over a torus

A root system of t is a character of ℚ≥0 with value t at 1.
-/

section CrystallineChart

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddMonoidAlgebra _root_.CommRingCat _root_.RingHom _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.Algebra.TensorProduct _root_.MvPolynomial _root_.Fin _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.TimesBNat _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ULift _root_.CategoryTheory.ULift

variable {p : ℕ} [ThePrime p]

/-- Let P be a closed class of functors from C × Bℕ to abelian groups (`IsClosedClass`: P holds
for zero objects, and along a short exact sequence whose first term is in P, the middle term is in
P exactly when the last one is). If P holds for the free abelian group functor of Y × ℕ (Y
restricted to C, times ℕ with its shift), then it holds for that of Y: the short exact sequence
`TimesBNat.shortExact_induced` resolves ℤ[Y] by two copies of ℤ[Y × ℕ]. -/
lemma IsClosedClass.of_prod_nat {C : Type 1} [Category C] {P : (TimesBNat C ⥤ Ab) → Prop}
    (hP : IsClosedClass P) {Y : TimesBNat C ⥤ Type 1}
    (h : P (freeAb (MonoidalCategory.tensorObj (TimesBNat.fst C ⋙ incl C ⋙ Y) natWithShift))) :
    P (freeAb Y) := by
  obtain ⟨-, h_two_of_three⟩ := hP
  obtain ⟨w, h_exact⟩ := shortExact_induced Y
  exact (h_two_of_three _ h_exact h).mp h

end CrystallineChart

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

variable [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax]
  (i : pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙
    pdReduction r)

/-- The comparison (a functor from p-adic tests with a map of coefficient functors) along the
functor sending a p-adic test c to D = completed A_max ⊗ W(c^♭), viewed over S, from coefficients D
to B_max ⊗ D by x ↦ 1 ⊗ x. -/
abbrev crysComparison :
    Comparison (moduleCoeff (asModules (ι fun (A : CommAlg S) ↦ IsCompleteTorsionFree A)))
      (moduleCoeff (asModules (crysThickening ⋙
        ι fun (A : CommAlg Amax) ↦ IsCompleteTorsionFree A) ⋙ tensorWith Bmax Bmax)) :=
  Comparison.of (F := moduleCoeff (asModules (ι _))) (crysThickening ⋙ CrysTest.restrictScalars S :)
    (tensorWith.mk Bmax (1 : Bmax) (asModules (crysThickening ⋙ ι _)))

end CrystallineClasses

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.ComparisonTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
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

/-- For a scheme Y over R, the map Y(S) → Y(S[1/p]), natural in the p-adic test S; `he` says that
R → Ω → ℂ_p agrees with R → O_C → ℂ_p. -/
noncomputable def toGenericPoints [Algebra R OC]
    (he : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r) (Y : Over (Spec R)) :
    testPoints Y ⟶ genericTestOver Ω ⋙ ObjectProperty.ι _ ⋙ algPointsOf Ω R Y :=
  whiskerRight (H := genericAlg ⋙ restrictAlg Ω (ℂ_[p]) ⋙ restrictAlg R Ω)
    { app c :=
        CommAlg.homOfRingHom (algebraMap c.ProdRing c.GenericRing) fun r ↦
          (he r ▸ c.genericStructureMap_coe ((algebraMap R OC) r)).symm
      naturality := by
        intros
        ext
        exact (mapGeneric_algebraMap ..).symm }
    (algPointsOf R R Y)

set_option backward.isDefEq.respectTransparency false

end New.Variety

/-! ## Finite generation of p-adic cohomology and continuity of the Galois action -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.Periods
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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
omit [Module.Flat S K] in
/-- `primitivePeriodMap K θ` sends `a ⊗ x` to `θ (a ⊗ 1 ⊗ x')`, where `x'` is the image of `x`
under the map of Witt vectors induced by `locConstToTilt`, and `1 ⊗ x'` is taken in the completion
(`wittToPeriodAlg`). -/
lemma primitivePeriodMap_app_tmul (c : PadicTest) (a : K)
    (x : (wittLocConst p).obj (genericTest.obj c)) :
    (primitivePeriodMap K θ).app c (a ⊗ₜ x) =
      θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
        (WittVector.map (locConstToTilt.app c).hom.toRingHom x)) := by
  refine congrArg (fun y ↦ θ.hom.app c (a ⊗ₜ y)) ((adicMap_algebraMap ..).trans (congrArg _ ?_))
  exact congrArg₂ (tmul _) (mul_one 1) (ext fun _ ↦ one_smul OFlat _)

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.PeriodMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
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
# The period map for ℓ-adic cohomology on p-adic tests, and Hodge–Tate weights

This file compares the geometric cohomology `New.Variety.ellAdicCohom R Ω n` of an `R`-scheme `Y`
(`Ω` an `R`-algebra on which a group `Γ` acts by ring maps fixing the image of `R`), written
`V^n(Y)`, with the cohomology of the points of `Y` in `p`-adic tests. A vector has weight `h`
(`New.HasHodgeTateWeight`) if Galois acts on it by the `(-h)`-th power of the cyclotomic character.

## Main definitions and results

* `New.Variety.toTwistAlg`: the identity of a `p`-adic test as an `R`-algebra map to its Galois
  twist.
* `New.Variety.exists_period_map`: the period map is natural, Galois equivariant, and bijective for
  proper charted `Y`. It is the pull-back along the comparison of
  `New.Variety.exists_primitive_period_comparison`.
* `New.Variety.exists_hasHodgeTateWeight`: the value of the Hodge–Tate map on a Hodge class comes
  from a vector of weight `h`, naturally in maps to `Y`.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test c: a non-empty family of cells, whose product is the ring
  `c.ProdRing`, with a ring map from O_C, the integers of ℂ_p, to that product.
* `New.Variety.PadicTest.twist`: For g in G_p, the endofunctor of p-adic tests that keeps the ring
  and precomposes its structure map O_C → c.ProdRing with the action of g.

## Relation to the literature

Known result: The primitive comparison theorem and the period isomorphism. Here coefficients are
constant, schemes are proper and charted (`New.Variety.IsCharted`), cohomology is taken on test
rings, and the maximal ideal is put into the coefficients. The result is deduced from the duality
comparison on products of projective lines, without almost finiteness. Source: P. Scholze, p-adic
Hodge theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method,
B. Zavyalov, Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and
Appl. 1.3.4; Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. The target here
is cohomology on test rings, which is not identified with étale cohomology. Only the natural
multiplicative map into the part of weight h is built, from the torsor of lifts modulo the square of
the kernel of Fontaine's map, and bijectivity is not proved. Source: Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; the construction follows Bhatt, The
Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.
-/

/-!
## The period map on p-adic tests

The period map compares the geometric `p`-adic cohomology `New.Variety.ellAdicCohom R Ω n` of an
`R`-scheme `Y`, extended to a period ring `K`, with the cohomology of the points of `Y` in `p`-adic
tests (`New.Variety.PadicTest`, `New.Variety.testPoints`) with coefficients `Ψ`. Here `θ` identifies
`Ψ c` with `K ⊗_S (S ⊗_{A_inf} W(c^♭))^`, the hat denoting `p`-adic completion, for an
`A_inf`-algebra `S`.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.AlgebraicGeometry _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.TensorProduct.AlgebraTensorModule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.PadicTest _root_.ModuleCat.Algebra _root_.Module

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n : ℕ)
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))

/-- The identity of a test is a map of `R`-algebras to its twist by `j g`. Here
`algFunctor ⋙ restrictAlg R OC` sends a test `c` to the ring `c.ProdRing`, made an `R`-algebra
through `R → O_C`. -/
noncomputable def toTwistAlg (g : Γ) :
    algFunctor ⋙ restrictAlg R OC ⟶ PadicTest.twist (j g) ⋙ algFunctor ⋙ restrictAlg R OC where
  -- `g` fixes the image of `R` in `Ω`, so `j g` fixes its image in `OC`.
  app c := CommAlg.homOfRingHom (RingHom.id ((algFunctor ⋙ restrictAlg R OC).obj c)) fun z ↦
    congrArg c.structureMap (Subtype.ext (by simp [← he, hj]))

/-- A point of `Y` in a test is a point of `Y` in the twist of the test by `j g`. -/
noncomputable def toTwistPoints (g : Γ) (Y : Over (Spec R)) :
    testPoints.obj Y ⟶ PadicTest.twist (j g) ⋙ testPoints.obj Y :=
  whiskerRight (toTwistAlg he hj g) (algPointsOf R R Y)

/-- `ℚ_p` is a localization of `ℤ_p`, so the two scalar actions on `K ⊗ M` agree. -/
instance instCompatibleSMulPadicIntPadicCarrier_solutions (M : ModuleCat ℚ_[p]) : CompatibleSMul ℤ_[p] ℚ_[p] K M :=
  IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors _) ..

section

variable {K n}

/-- The element `θ (a ⊗ 1 ⊗ w)` of `Ψ c`, for `a` in `K` and a Witt vector `w` over the tilt of
the test `c`. -/
noncomputable abbrev periodTmul (c : PadicTest) (a : K) (w : WittVector p c.TiltRing) : Ψ.obj c :=
  θ.hom.app c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w))

/-- The map of coefficients `β`, from the twist of `Ψ` by `g` to `Ψ`, acts as `σ` on the elements
`θ (a ⊗ 1 ⊗ w)`, where `w` is a Witt vector whose coordinates are fixed by Frobenius.
`moduleCoeff Ψ` is `Ψ` with values lifted by `ULift`, and `⟨_⟩` wraps an element of `Ψ c`. -/
def ActsAsOnFrobeniusFixed (g : Gp p) (β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (σ : K → K) : Prop :=
  ∀ (c : PadicTest) (a : K) (w : WittVector p c.TiltRing), (∀ i : ℕ, w.coeff i ^ p = w.coeff i) →
    β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w⟩ = ⟨periodTmul θ c (σ a) w⟩

/-- A `p`-adic period map: `K`-linear maps `J Y` from `K ⊗ V^n(Y)` to `H^n` of the points of `Y`
in tests, with coefficients `Ψ`, that are natural, Galois equivariant and bijective on proper
charted `Y`. Here `V^n(Y)` is the geometric `p`-adic cohomology `ellAdicCohom R Ω n` of `Y`. -/
structure IsPadicPeriodMap
    (J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n) : Prop where
  /-- `J` commutes with the pull-back along `f : W ⟶ Y`. -/
  natural (W Y : Over (Spec R)) (f : W ⟶ Y) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J W ((((ellAdicCohom R Ω n).map f.op).hom.restrictScalars ℤ_[p]).baseChange K x) =
      H.map (moduleCoeff Ψ) (freeAb.map (testPoints.map f)) n (J Y x)
  /-- `J` carries `σ ⊗ g` to the pull-back along `β` and the twist by `j g`, if `β` acts as `σ`. -/
  equivariant (Y : Over (Spec R)) (g : Γ) (σ : K →ₗ[ℤ_[p]] K)
    (β : PadicTest.twist (j g) ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (hβ : ActsAsOnFrobeniusFixed θ (j g) β σ) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J Y (TensorProduct.map σ
        ((ellAdicCohom.galoisAction R Ω Γ Y n g).restrictScalars ℤ_[p]) x) =
      (Comparison.of (PadicTest.twist (j g)) β).pull (freeAbMap (toTwistPoints he hj g Y)) n
        (J Y x)
  /-- `J Y` is bijective if `Y` is proper and charted over `Ω`. -/
  bijective (Y : Over (Spec R)) [IsCharted Y Ω] [IsProper Y.hom] : Bijective (J Y)

end

end New.Variety

/-! ## Hodge–Tate weights of values of the Hodge–Tate map -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.CrystallineFrobenius
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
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

section DenseRelation

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.CommRingCat _root_.GRHReadable.Finset _root_.Finset _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.AlgebraicGeometry.Spec _root_.ULift _root_.CategoryTheory.ULift _root_.Fact _root_.Pi _root_.CategoryTheory.Pi _root_.Finset.Pi

/-- Let `φ` map `T` to a valuation ring, and let `x` be neither zero nor a unit. If the product of
`n` ideals `𝔮 l` lies in `α` and `x ^ (n + 1)` divides `φ α`, then `x` divides `φ (𝔮 l)` for
some `l`. -/
lemma New.Variety.exists_factor_forall_dvd {T V J : Type*} [CommRing T] [CommRing V] [IsDomain V]
    [ValuationRing V] [Fintype J] (φ : T →+* V) {α : Ideal T} {𝔮 : J → Ideal T}
    (h𝔮 : ∏ l : J, 𝔮 l ≤ α) {x : V} (hx_ne : x ≠ 0) (hx_nonunit : ¬IsUnit x)
    (hα : ∀ r ∈ α, x ^ (Fintype.card J + 1) ∣ φ r) :
    ∃ l : J, ∀ r ∈ 𝔮 l, x ∣ φ r := by
  -- Otherwise pick `r l ∈ 𝔮 l` with `φ (r l)` not divisible by `x`, hence dividing `x`. Then
  -- `x ^ (card J + 1)` divides `φ (∏ l, r l)`, which divides `x ^ card J`.
  by_contra! h_none : ∀ l : J, ∃ r ∈ 𝔮 l, ¬x ∣ φ r
  choose r hr_mem hr_ndvd using h_none
  have h_prod_dvd : φ (∏ l, r l) ∣ x ^ Fintype.card J := by
    rw [map_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun l _ ↦
      (ValuationRing.dvd_total ..).resolve_left (hr_ndvd l)
  have pow_succ_dvd : x ^ (Fintype.card J + 1) ∣ x ^ Fintype.card J :=
    (hα _ (h𝔮 (prod_mem_prod fun l _ ↦ hr_mem l))).trans h_prod_dvd
  exact Nat.not_succ_le_self _ ((pow_dvd_pow_iff hx_ne hx_nonunit).mp pow_succ_dvd)

/-- In a noetherian ring `T`, every ideal `α` contains a product of finitely many primes, each
containing `α`. -/
lemma New.Variety.exists_primes_over_prod_le {T : Type} [CommRing T] [IsNoetherianRing T]
    (α : Ideal T) :
    ∃ (J : Type) (_ : Fintype J) (𝔮 : J → Ideal T),
      (∀ l : J, (𝔮 l).IsPrime) ∧ (∀ l : J, α ≤ 𝔮 l) ∧ ∏ l : J, 𝔮 l ≤ α := by
  classical
  -- Pull back primes of `T ⧸ α` whose product is zero.
  obtain ⟨Z, hZ⟩ : ∃ Z : Multiset (PrimeSpectrum (T ⧸ α)), (Multiset.map PrimeSpectrum.asIdeal
    Z).prod ≤ ⊥ := PrimeSpectrum.exists_primeSpectrum_prod_le (T ⧸ α) ⊥
  refine ⟨Z, inferInstance, fun l ↦ l.fst.asIdeal.comap (Ideal.Quotient.mk α),
    fun l ↦ inferInstance, fun l ↦ mk_ker.ge.trans (ker_le_comap _), ?_⟩
  rw [← Z.map_univ, ← prod_eq_multiset_prod] at hZ
  refine le_trans (le_comap_of_map_le ?_) ((comap_mono hZ).trans mk_ker.le)
  exact (map_prod (mapHom _) ..).trans_le (prod_le_prod' fun _ _ ↦ map_comap_le)

/-- Let `Y` be proper over `Spec R`, and let `u i : W ⟶ Y` be maps over `Spec R` with integers `n i`
and exponents `a i`. Assume `CongruenceRelation n 𝔴 p a u`: at every field-valued point of `W` of
characteristic `p` killing `𝔴`, the points `u i` twisted by `Frob^(a i)` satisfy `∑ n i • [·] = 0`.
Then the same holds over `T ⧸ 𝔭`: for any point `t : Spec T ⟶ W.left` and prime `𝔭` of `T` that
contains the image of `𝔴` under `R → T` and has `p = 0` in `T ⧸ 𝔭`, the morphisms
`Spec (T ⧸ 𝔭) ⟶ Y.left` given by `u i ∘ t`, precomposed with the quotient `T → T ⧸ 𝔭` followed by
`frobPow` with exponent `a i` (the map `x ↦ x ^ p ^ a i`), satisfy `Cancels n`, that is,
`∑ n i • [·] = 0` in the free abelian group on such morphisms. -/
lemma New.Variety.cancels_quotient_of_congruenceRelation {p : ℕ} [ThePrime p] {R : CommRingCat.{0}}
    {W Y : Over (Spec R)} {I : Type*} [Fintype I] {n : I → ℤ} {a : I → ℕ} {u : I → (W ⟶ Y)}
    [IsProper Y.hom] {𝔴 : Ideal R} (h_cong : CongruenceRelation n 𝔴 p a u) {T : CommRingCat.{0}}
    (t : Spec T ⟶ W.left) (𝔭 : Ideal T) [𝔭.IsPrime] (h𝔴 : 𝔴.map (Spec.preimage (t ≫ W.hom)).hom ≤ 𝔭)
    (hp : (p : T ⧸ 𝔭) = 0) :
    Cancels n fun i : I ↦
      Spec.map (ofHom ((frobPow hp (a i)).comp (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u i).left := by
  -- The relation holds in the fraction field `K` of `T ⧸ 𝔭`.
  let K : Type := 𝔭.ResidueField
  have h_charP : CharP K p :=
    (CharP.charP_iff_prime_eq_zero out).mpr (natCast_eq_zero_of_algebra hp _)
  -- The point of `W` in `K` kills the image of `𝔴`, so the relation holds there.
  have h_kills (r : R) (hr : r ∈ 𝔴) :
      (Spec.preimage ((Spec.map (ofHom (algebraMap T K)) ≫ t) ≫ W.hom)).hom r = 0 := by
    simpa [K] using le_comap_of_map_le h𝔴 hr
  have h_cancels_residue : Cancels n fun i : I ↦ Spec.map (ofHom (iterateFrobenius K p (a i))) ≫
      (Spec.map (ofHom (algebraMap T K)) ≫ t) ≫ (u i).left := h_cong K _ h_kills
  -- Points of the separated `Y` in `T ⧸ 𝔭` that agree in `K` are equal.
  have h_residue_injective : ∀ a : T ⧸ 𝔭, algebraMap (T ⧸ 𝔭) 𝔭.ResidueField a = 0 → a = 0 :=
    (injective_iff_map_eq_zero _).mp 𝔭.injective_algebraMap_quotient_residueField
  refine h_cancels_residue.mono fun i i' heq ↦ up_injective ?_
  refine (isProperOver_pointsToBase Y.hom).ext_of_jointly_injective
    ![ofHom (algebraMap (T ⧸ 𝔭) K)] (fun c hc ↦ h_residue_injective c (hc 0)) fun _ ↦ ?_
  apply up_inj.mpr
  -- Frobenius commutes with the map to `K`, on both sides of `heq`.
  have frob_comm (l : I) :
      Spec.map (ofHom (algebraMap (T ⧸ 𝔭) K)) ≫
          Spec.map (ofHom ((frobPow hp (a l)).comp (Ideal.Quotient.mk 𝔭))) =
        Spec.map (ofHom (iterateFrobenius K p (a l))) ≫ Spec.map (ofHom (algebraMap T K)) := by
    rw [← map_comp, ← map_comp]
    congr 1 with _
    simp [K, iterateFrobenius_def]
  -- `-ofHom_comp` keeps the two `Spec.map` factors apart, so that `frob_comm` applies.
  simpa [reassoc_of% frob_comm, -ofHom_comp] using heq

/-- Let `Y` be proper and let the relation `CongruenceRelation` hold. Let `t : Spec T ⟶ W` be a
point and `𝔮` a prime of `T` that contains `p` and the image of `𝔴`. Let a point `x` of `W` in `S`
factor as `Spec β ≫ t`, and let `ρ : S → D`, with `p = 0` in `D`, kill `β 𝔮`. Then the relation
holds (`New.Variety.Cancels`) at the points `Frob^{a_i} ∘ ρ` of `u_i(x)`. -/
lemma New.Variety.cancels_frobPow_comp_of_spec_map_comp_eq {p : ℕ} [ThePrime p]
    {R : CommRingCat.{0}} {W Y : Over (Spec R)} {I : Type*} [Fintype I] {n : I → ℤ} {a : I → ℕ}
    {u : I → (W ⟶ Y)} [IsProper Y.hom] {𝔴 : Ideal R} (h_cong : CongruenceRelation n 𝔴 p a u)
    {T S : CommRingCat.{0}} (t : Spec T ⟶ W.left) (𝔮 : Ideal T) [𝔮.IsPrime]
    (h𝔴 : 𝔴.map (Spec.preimage (t ≫ W.hom)).hom ≤ 𝔮) (hp𝔮 : (p : T ⧸ 𝔮) = 0) (β : T ⟶ S)
    {x : Spec S ⟶ W.left} (hβ : Spec.map β ≫ t = x) {D : Type} [CommRing D] (hpD : (p : D) = 0)
    (ρ : S →+* D) (h_ρβ_eq_zero : ∀ r ∈ 𝔮, ρ.comp β.hom r = 0) :
    Cancels n fun i : I ↦ Spec.map (ofHom ((frobPow hpD (a i)).comp ρ)) ≫ x ≫ (u i).left := by
  -- Both sides below are `Spec` of `r ↦ ρ (β r) ^ (p ^ a i)`, followed by `t ≫ (u i).left`.
  have h_point (i : I) :
      Spec.map (ofHom ((frobPow hpD (a i)).comp ρ)) ≫ x ≫ (u i).left =
        Spec.map (ofHom (Ideal.Quotient.lift 𝔮 (ρ.comp β.hom) h_ρβ_eq_zero)) ≫
          Spec.map (ofHom ((frobPow hp𝔮 (a i)).comp (Ideal.Quotient.mk 𝔮))) ≫ t ≫ (u i).left := by
    have h_ring_eq : β ≫ ofHom ((frobPow hpD (a i)).comp ρ) =
        ofHom ((frobPow hp𝔮 (a i)).comp (Ideal.Quotient.mk 𝔮)) ≫
          ofHom (Ideal.Quotient.lift 𝔮 (ρ.comp β.hom) h_ρβ_eq_zero) := by
      ext r
      -- Both ring maps send `r` to `ρ (β r) ^ p ^ a i`.
      aesop
    rw [← hβ]
    simp only [Category.assoc, ← Spec.map_comp_assoc, h_ring_eq]
  simp_rw [h_point]
  exact (cancels_quotient_of_congruenceRelation h_cong t 𝔮 h𝔴 hp𝔮).mono fun _ _ ↦
    (Spec.map (ofHom (Ideal.Quotient.lift 𝔮 (ρ.comp β.hom) h_ρβ_eq_zero)) ≫= ·)

/-- Let R be a noetherian ring with a map to O_C, W and Y proper over R, `u i : W ⟶ Y` maps with
integer weights `n i`, and p ∈ 𝔴. Suppose `∑ n i [u i(x) ∘ F^{a i}] = 0` as a formal sum of points
whenever x is a point of W over a field of characteristic p that kills 𝔴, with F the p-th power map
(`New.Variety.CongruenceRelation`). Then there is an M for which the following holds, for every z in
O_C such that (a) p divides a power of z and (b) z^{M+1} divides the image of every element of 𝔴.
For every point x of W in a p-adic test (a product of cells `c.Cell i`, which are valuation rings in
which p ≠ 0, with a map from O_C = `OC`, the valuation ring of ℂ_p) and every maximal ideal m of its
ring, there is b ∉ m with the following property. For every ring D in which p = 0 and every ring map
ρ to D that inverts b and kills the image of z, `∑ n i [u i ∘ x ∘ Spec(F^{a i} ∘ ρ)] = 0`
(`New.Variety.Cancels`). -/
lemma New.Variety.exists_cancels_frobPow_locally {p : ℕ} [ThePrime p] {R : Type} [CommRing R]
    [Algebra R OC] {W Y : Over (Spec ⟨R⟩)} {I : Type*} [Fintype I] (n : I → ℤ) (a : I → ℕ)
    (u : I → (W ⟶ Y)) [IsNoetherianRing R] [IsProper Y.hom] [IsProper W.hom] (𝔴 : Ideal R)
    (hp : ↑p ∈ 𝔴) (h_cong : CongruenceRelation n 𝔴 p a u) :
    ∃ M : ℕ, ∀ (z : OC) (j : ℕ), (p : OC) ∣ z ^ j →
      (∀ r ∈ 𝔴, z ^ (M + 1) ∣ algebraMap R OC r) →
      ∀ (c : PadicTest) (x : (testPoints.obj W).obj c)
        (m : Ideal ((PadicTest.algFunctor ⋙ restrictAlg (of R) OC).obj c)), IsMaximal m → ∃ b ∉ m,
        ∀ (D : Type) [CommRing D] (hpD : (p : D) = 0)
          (ρ : (PadicTest.algFunctor ⋙ restrictAlg (of R) OC).obj c →+* D),
          IsUnit (ρ b) → ρ (c.structureMap z) = 0 →
        Cancels n fun i : I ↦
          Spec.map (ofHom ((frobPow hpD (a i)).comp ρ)) ≫ x.down.left ≫ (u i).left := by
  classical
  -- All points of `W` in tests lift to one `t : Spec T ⟶ W` with `T` noetherian. The ideal
  -- `α = 𝔴 T` contains a product of primes `𝔮 l ⊇ α`. A point `β` of `T` in a test sends, on each
  -- factor, some `𝔮 l` into `(z)`; partition the factors by this `l`: where `z` dies, `β` factors
  -- through `T ⧸ 𝔮 l`.
  obtain ⟨T, t, h_finiteType, lift_pt⟩ := exists_locallyOfFiniteType_forall_factors W.hom
  have h_noetherian : IsNoetherianRing T :=
    isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian (t ≫ W.hom))
  let α : Ideal T := 𝔴.map (preimage (t ≫ W.hom)).hom
  obtain ⟨J, h_fintype, 𝔮, h_prime, le_𝔮, prod_le⟩ := exists_primes_over_prod_le α
  refine ⟨Fintype.card J, fun z j hj hz c x m _ ↦ ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β, map β ≫ t = x.down.left := lift_pt _ c.isTest.isComparableRing _
  -- `β` is a map of `R`-algebras, as `x` is a point over `R`: both ring maps from `R` below give
  -- the structure map of the test to `Spec R`.
  have h_over : (Spec.map β ≫ t) ≫ W.hom =
      (Opposite.unop ((specAlg (of R) (of R)).obj
        ((PadicTest.algFunctor ⋙ restrictAlg (of R) OC).obj c))).hom := (hβ =≫ W.hom).trans x.down.w
  have h_spec_preimage : Spec.map (preimage (t ≫ W.hom) ≫ β) = (Spec.map β ≫ t) ≫ W.hom := by simp
  have β_comm (r : R) : β ((preimage (t ≫ W.hom)).hom r) = c.structureMap (algebraMap R _ r) :=
    ConcreteCategory.congr_hom (map_injective (h_spec_preimage.trans h_over)) r
  have exists_prime (i : c.Index) : ∃ l, ∀ r ∈ 𝔮 l, c.structureMap z i ∣ β r i := by
    let σ : OC →+* c.Cell i := (evalRingHom _ i).comp c.structureMap
    let φ : T →+* c.Cell i := (evalRingHom _ i).comp β.hom
    refine exists_factor_forall_dvd φ prod_le (fun hz0 ↦ ?_) (fun hz1 ↦ ?_) fun r hr ↦ ?_
    · -- A power of `z` divides `p ≠ 0`.
      simpa [σ, hz0, IsCell.p_ne_zero] using map_dvd σ (hz _ hp)
    · -- The non-unit `p` divides a power of `z`.
      have h_p_dvd : (p : c.Cell i) ∣ σ z ^ j := by simpa using map_dvd σ hj
      exact mt (isUnit_of_dvd_unit h_p_dvd) out (hz1.pow j)
    · -- It suffices to treat the generators of `α`, which come from `𝔴`.
      have α_le : α ≤ comap φ (span {σ z ^ (Fintype.card J + 1)}) := by
        refine map_le_of_le_comap fun r hr ↦ mem_span_singleton.mpr ?_
        rw [← map_pow]
        exact (map_dvd σ (hz r hr)).trans (congrFun (β_comm r) i).symm.dvd
      exact mem_span_singleton.mp (α_le hr)
  choose τ hτ using exists_prime
  -- The idempotents `ε l` of the factors with `τ i = l` add up to `1`, so one is outside `m`.
  let ε (l : J) : c.ProdRing := fun i ↦ if τ i = l then 1 else 0
  have sum_ε : ∑ l, ε l = 1 := funext fun i ↦ by simp [ε]
  obtain ⟨l, hl⟩ : ∃ l, ε l ∉ m := by
    by_contra! h_all_mem
    have h_sum_mem : ∑ l, ε l ∈ m := sum_mem fun l _ ↦ h_all_mem l
    rw [sum_ε] at h_sum_mem
    exact m.one_notMem h_sum_mem
  refine ⟨ε l, hl, fun D _ hpD ρ hunit hρ ↦ ?_⟩
  have hp𝔮 : (p : T ⧸ 𝔮 l) = 0 := by simpa using eq_zero_iff_mem.mpr (le_𝔮 l (mem_map_of_mem _ hp))
  -- `z` divides `ε l` times the image of `𝔮 l`; as `ρ (ε l)` is a unit and `ρ` kills `z`, it
  -- kills that image.
  have h_ρβ_eq_zero (r : T) (hr : r ∈ 𝔮 l) : ρ.comp β.hom r = 0 := by
    let b : c.ProdRing := β r
    have dvd_ε_mul : c.structureMap z ∣ ε l * b := by
      refine pi_dvd_iff.mpr fun i ↦ ?_
      rw [Pi.mul_apply]
      by_cases hi : τ i = l
      · simpa [ε, hi, b] using hτ i r (by rwa [hi])
      · simp [ε, hi]
    have dvd_ρ : ρ (c.structureMap z) ∣ ρ b :=
      hunit.dvd_mul_left.mp ((map_dvd ρ dvd_ε_mul).trans (map_mul ..).dvd)
    rwa [hρ, zero_dvd_iff] at dvd_ρ
  -- Pull the relation over `T ⧸ 𝔮 l` back along `T ⧸ 𝔮 l → D`.
  exact cancels_frobPow_comp_of_spec_map_comp_eq h_cong t (𝔮 l) (le_𝔮 l) hp𝔮 β hβ hpD ρ h_ρβ_eq_zero

end DenseRelation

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

/-- A domain in which `z ^ q = z` for every `z`, for some `q > 1`, is finite: every element is a
root of the nonzero polynomial `X ^ q - X`. -/
lemma finite_of_forall_pow_eq {k : Type*} [CommRing k] [IsDomain k] {q : ℕ} (hq : 1 < q)
    (h_pow_eq : ∀ z : k, z ^ q = z) :
    Finite k := by
  -- Otherwise the monic polynomial `X ^ q - X` would be zero.
  refine .of_not_infinite fun _ ↦ ?_
  have h_ne : (.X ^ q - .X : Polynomial k) ≠ 0 :=
    (Polynomial.monic_X_pow_sub (by simpa using hq)).ne_zero
  exact h_ne (Polynomial.funext fun z ↦ by simp [h_pow_eq z])

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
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

variable {E : Type} [Field E] [CMBase E] (D : PEL E)

variable {D} {S S' Z : Scheme} (b : S' ⟶ S) {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
  {X : ThetaFamily D Z τ} {R : Type} {K : Type} [CommRing R]

/-! ### Objects and their data -/

variable (x : ThetaObject X S) (y : ThetaObject X (Spec ⟨R⟩))

namespace ThetaObject

/-- The line bundle of an object is a linear system whose coordinates separate points over `S`. -/
lemma isProjEmbedding : x.lineBundle.IsProjEmbedding x.groupScheme.hom :=
  X.embeds.of_isPullback x.isGroupBaseChange.isPullback

/-! ### Pull-backs of objects -/

/-! ### Objects over a ring: full structures and logarithms on infinitesimal points -/

end ThetaObject

end New

/-! ## Rigid objects; the theta structure of an object over a local ring -/

/-!
## Consequences of rigidity: the polarisation kernel and compatible maps

Two consequences of rigidity for objects of a family `New.ThetaFamily` of abelian schemes embedded
by theta coordinates, over a local noetherian ring.

For a class `c`, `c.atPoint y` is `y^* c`.
-/

end
end GRHReadable
end


