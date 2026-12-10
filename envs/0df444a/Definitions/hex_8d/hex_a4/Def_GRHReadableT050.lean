-- Prove2me | Definitions.hex_8d.hex_a4.Def_GRHReadableT050
-- name    : GRHReadableT050
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:19:46.709225+00:00
-- url     : https://prove2.me/theorems/8da449b1-4437-52d4-976c-f77d308a6836
-- title:
--   Definitions bundle GRHReadableT050 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 100 declarations of that development: 27 definitions, 4 inductive types or structures, 1 instance and 68 theorems. The definitions and types are `GRHReadable.New.DiscreteSeries.besselValueRep`, `GRHReadable.New.Fischer.perpInDegree`, `GRHReadable.New.Fischer.polyDegreeLE`, `GRHReadable.New.Floors.FloorPairs`, `GRHReadable.New.Floors.HyperbolicBasis`, `GRHReadable.New.Floors.HyperbolicBasis.floorBasis`, `GRHReadable.New.Floors.HyperbolicBasis.floorQuadricMeasure`, `GRHReadable.New.Floors.Place.weylLaw`, `GRHReadable.New.Floors.PlaceData`, `GRHReadable.New.Floors.PlaceData.FreeIndex`, `GRHReadable.New.Floors.PlaceData.IsCommonBound`, `GRHReadable.New.Floors.PlaceData.IsShortFrom`, `GRHReadable.New.Floors.PlaceData.blockRank`, `GRHReadable.New.Floors.PlaceData.commonVectors`, `GRHReadable.New.Floors.PlaceData.floorMeasure`, `GRHReadable.New.Floors.PlaceData.freeIndex`, `GRHReadable.New.Floors.PlaceData.orthonormalPart`, `GRHReadable.New.Floors.PlaceData.productDifferences`, `GRHReadable.New.Floors.PlaceData.quotientMeasureFrom`, `GRHReadable.New.Floors.PlaceData.volumeExponent`, `GRHReadable.New.Floors.descConv`, `GRHReadable.New.GlModule.IsCoeffMap`, `GRHReadable.New.GlModule.adTwist`, `GRHReadable.New.GlModule.casimir`, `GRHReadable.New.GlModule.casimirK`, `GRHReadable.New.GlModule.word`, `GRHReadable.New.HCParam.casimirKValue`, `GRHReadable.New.IsDerivedAction`, `GRHReadable.New.IsUnitaryCasimirGe`, `GRHReadable.New.holMinors`, `GRHReadable.New.holMinorsPi`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Unitary.CongruenceLevels`, `Lib.DiscreteSeries.Bessel.Basic`, `Lib.DiscreteSeries.Bruhat.FloorMeasures`, `Lib.DiscreteSeries.CuspKernel`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs`, `Lib.DiscreteSeries.Theta.FockDualPair`, `Lib.General.LinearAlgebra.MatricesNearIdentity`, `Lib.General.NumberTheory.LatticeCovolumes`, `Lib.LocalGL.Shintani.LiftingGreenCharacters`, `Lib.Weil.Fock.Basic`, `Lib.Weil.Fock.OscillatorPair`, `Lib.Weil.Fock.PolynomialVectors`, `New.Spanning.Bessel.Basic`, `New.Spanning.Frames.Levels`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT034`, `GRHReadableT035` and `GRHReadableT036` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT064`, `GRHReadableT065`, `GRHReadableT066` and `GRHReadableT067`; the proofs of `GRHReadable.New.DescendsTo.card_mul_classInner`, `GRHReadable.New.exists_isChar_descendsTo_labelChar`, `GRHReadable.New.exists_rankInner_labelChar_eq_finMean`, `GRHReadable.New.hasFixedField_iff_ne_one`, `GRHReadable.New.lift_detChar` and `GRHReadable.New.shintani_lift_labelChar`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_98.hex_7a.Def_GRHReadableT034
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_8a.hex_df.Def_GRHReadableT036

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.CongruenceLevels
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal levels and levels defined by reductions in the finite adelic unitary group

Let G_f = `New.Gf` be the finite adelic unitary group of the CM field E. Let Ô = `New.Ô` be the
integral finite adeles of E. Let K₀ = `New.stdLevel` be the elements of G_f lying in GL_n(Ô). This
file studies open subgroups (levels) of K₀ of two kinds. The first is the principal level of a
nonzero integer a of E. It consists of the g in K₀ with all entries of g - 1 in aÔ. The second is
the level `New.levelOf w H` of the elements whose reductions at a family of places w_i lie in a
subgroup H. If the places are finitely many, distinct, and none is conjugate to any w_j, then
reduction is onto the product. For a character χ of H, the vectors on which this level acts through
reduction and χ carry an action of the groups that normalise H and fix χ.

## Main definitions and results

* `New.exists_congruenceGL_subset`: every neighbourhood of `1` in `GL n` of the finite adeles
  contains a principal congruence subgroup of integer level. Here `New.Ô` is the ring of integral
  finite adeles, and `New.congruenceGL I id` is the group of matrices in `GL n` of it that are `1`
  modulo `I`.
* `New.principalLevel`, `New.isOpen_principalLevel`: the principal level of an integer a, open for
  a ≠ 0.
* `New.levelOf`: the k in K₀ whose reductions at a family of places w_i lie in a subgroup H of ∏
  GL_n(k_{w_i}); it is open for a finite family (`New.isOpen_levelOf`).
* `New.exists_reduceFamily_eq`, `New.relIndex_levelOf`: if the w_i are finitely many, distinct, and
  none is conjugate to a w_j, reduction is onto the product and the level has index [∏ GL_n : H].
* `New.relIndex_principalLevel_le`: the index of the principal level of `a ≠ 0` is at most
  `N(a) ^ (n ^ 2)`, where `N(a)` is the norm of `a`.
* `New.levelRep`: a group that normalises `H` and fixes `χ` acts on the vectors on which the level
  `New.levelOf w H` acts through reduction and `χ`.

Notions from other files:
* `New.Gf.atPlace`, `New.stdLevel.reduceAt`: The component at w of an element of G_f, and the
  reduction modulo w of an element of K₀. Elements of `trivialOn n P` have component 1 at each place
  in P.
* `New.ResField`: The residue field of the completion E_w of E at the finite place w.
* `New.levelSpace`: The vectors v with π(k)v = χ(k)v for all k in the level.

## Relation to the literature

Known result: Congruence subgroups and level structures of adelic groups. Here levels are preimages
of subgroups of the reductions at a family of places, or principal levels of a global modulus, in
the unitary group of the identity form. Source: V. Platonov, A. Rapinchuk, Algebraic groups and
number theory, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.
-/

noncomputable section

/-! ## Principal congruence subgroups in adelic GL_n -/

namespace New

/-!
## Reduction at places, principal levels and levels defined by reductions

`star w` is the complex conjugate place; `New.ofSplitPlace` puts a matrix of GL_n(E_w) into G_f at a
place w ≠ `star w`, with component 1 away from w and `star w`.
-/

/-! ### Levels cut out by reductions at a family of places -/

section LevelsAtPlaces

open _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] {a : 𝓞 E}
  [IsCMField E]
variable {w : ι → FinPlace E} {H : Subgroup (∀ i : ι, GL n (ResField (w i)))}

lemma inf_trivialOn_le_levelOf : stdLevel E n ⊓ trivialOn n (Set.range w) ≤ levelOf w H :=
  -- An element of the left side has component `1` at each `w i`, so it reduces to `1 ∈ H`.
  fun _ ⟨hg, h_trivial⟩ ↦ mem_levelOf.2 ⟨hg, H.ker_le_comap _ <| funext fun i ↦
    reduceAt_eq_one_of_atPlace (by simp_all [trivialOn])⟩

end LevelsAtPlaces

/-!
## Index bounds for principal levels and auxiliary facts on Ô and integers

* `New.relIndex_principalLevel_le`: the principal level of `a ≠ 0` has index at most
  `N(a) ^ (n ^ 2)` in K₀.
* `New.bijective_quot_Ô`, `New.card_Ô_quot_span`: `𝓞 / J ≃ Ô / I` when the ideal `I` of `Ô`
  contracts to `J` and `J` contains a nonzero integer. For `a ≠ 0`, `Ô / a Ô` has `N(a)` elements.
* Further lemmas on characters of nonarchimedean groups, on divisibility by an integer in `Ô` and
  on products of distinct places.
-/

/-!
## Action on vectors of a level through lifts

* `New.liftResidue`: a chosen lift of an element of the product, supported at the `w i` and their
  conjugates.
* `New.apply_liftResidue_eq`: on vectors of level `levelOf w H` and character `χ` composed with
  reduction, all lifts act alike.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorMeasures
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heisenberg elements, measures of the floors, hyperbolic bases and Plancherel at a place

Algebra and measure theory on the unitary group `G` of the form `New.Shape.Form.splitGram T`, first
over a ring with involution and a `τ` of trace one, then over a place `A` (`New.Floors.Place`),
along its floors. The basis is `e_a`, a middle block, `e*_a` (`a < ϱ`). `V_l` is spanned by the
basis vectors of floor at least `l`: for `l ≤ ϱ`, the middle block and the pairs with `l ≤ a`. `h`
is the form. The frame `f_0, …, f_ϱ` (`New.Shape.besselFrame`) is `e_0, …, e_(ϱ-1)` followed by
the last vector `z` of the middle block.

In `New.Floors.FloorGroups`, the groups `floorGroup`, `unipotentBelow`, `floorUnipotent` and
`partialUnitriangularGroup` are `G_l = U(V_l)`, `N_(<l)`, `N_l = G_l ∩ N_(<l+1)` and `Q_l`. The
group `Q_l` consists of the elements unitriangular on the first `l` frame vectors, for `l ≤ ϱ + 1`.

`∗ₘ` is convolution of measures, so `μ ∗ₘ dirac s` is the right translate of `μ` by `s`.

* `New.Floors.TraceOne.heisenbergElem`, `New.Floors.FloorGroups.exists_eq_heisenbergElem_of_mem`:
  `N_a` is a Heisenberg group, given by Eichler maps.
* `New.Floors.FloorGroups.bijOn_mulVec_eStar`: `u ↦ u e*_a` maps `N_a` bijectively onto the
  isotropic vectors `y` of `V_a` with `h(e_a, y) = 1`.
* `New.Floors.FloorGroups.existsUnique_prod_of_mem_besselU`: an element of `N_(<ϱ)` is a product in
  `N_0 ⋯ N_(ϱ-1)` with unique factors.
* `New.Floors.Place.heisenbergMeasure`, `New.Floors.ascConv`: invariant measures on `N_l` and, by
  convolution, on `N_(<j)`.
* `New.Floors.HyperbolicBasis`, `New.Floors.HyperbolicBasis.floorQuadricMeasure`: hyperbolic bases
  of `V_ϱ` and `V_b`, and measures on quadrics in `V_b`, which disintegrate the Haar measure
  (`New.Floors.HyperbolicBasis.isDisintegration_floorVolume`).
* `New.Floors.Place.plancherel_inequality`: Plancherel's inequality on `A ^ ι`.

Notions from other files:
* `New.SplitIndex`: The index set made of ϱ indices, a middle set μ, and ϱ further indices, as a
  disjoint union.
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Floors.FloorGroups.floorOf`: The floor of a basis index: `a` for `e_a` and `e*_a`, `ϱ` for
  `z`, `ϱ + 1` for the other middle indices.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Sum _root_.GRHReadable.Function _root_.Function _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.Filter _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.U _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

namespace FloorGroups

variable [TraceOne A] {T : 𝔰.Form A} (a : Fin 𝔰.ϱ)
  {g s : T.G} [H : IsHermitianUnit T.splitGram]
  (p q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A)

/-! ### The Heisenberg groups of the floors and the Bessel subgroup -/

attribute [local simp ↓] _root_.GRHReadable.New.Floors.FloorGroups.heisenbergElem_mulVec
/-- Let `A` have a trace-one element τ (τ + τ̄ = 1) and let `T.splitGram` be hermitian and
invertible. For a < ϱ, a vector v on the basis indices of floor at least a + 1 and a skew-adjoint β,
the Heisenberg element ν(v, β) of floor a lies in N_a = G_a ∩ N_(<a+1). Here ν(v, β) is the Eichler
transformation e*_a ↦ e*_a + v + (β − τh(v,v))e_a, and G_a is the group of isometries fixing every
basis vector of floor below a. -/
lemma heisenbergElem_mem_floorUnipotent : heisenbergElem (T := T) a p ∈ floorUnipotent a := by
  -- The matrix differs from `1` only in row `e_a` and in column `e*_a`, and the entries of `v`
  -- vanish on the floors at most `a`: compare the entries with those of `1`.
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · simp [mem_floorGroup, heisenbergElem, eichlerMap, vecMulVec, Pi.single_apply,
      inclMatrix_val_mulVec, sub_eq_zero, -mulVec_mulVec]
    grind [star_zero]
  · simp [mem_unipotentBelow, heisenbergElem, eichlerMap, vecMulVec, Pi.single_apply,
      inclMatrix_val_mulVec, BesselIndex.level, sub_eq_zero, -mulVec_mulVec]
    grind [star_zero]

variable {a p q}

/-- An isotropic vector w that vanishes on the floors below a and has coordinate 1 at e*_a is
ν(v, β)e*_a for some Heisenberg element ν(v, β) of floor a. -/
lemma exists_heisenbergElem_mulVec_eq {w : 𝔰.BesselIndex → A}
    (h_lower : ∀ j : 𝔰.BesselIndex, floorOf j < a → w j = 0) (h_top : w (eStar a) = 1)
    (h_isotropic : star w ⬝ᵥ T.splitGram *ᵥ w = 0) :
    ∃ p : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A,
      w = (heisenbergElem (T := T) a p).val.val *ᵥ Pi.single (eStar a) 1 := by
  obtain ⟨v, d, rfl⟩ : ∃ (v : {j // a + 1 ≤ floorOf j} → A) (d : A), w = Pi.single (eStar a) 1 +
      inclMatrix A (fun j : {j // a + 1 ≤ floorOf j} ↦ j.1) *ᵥ v + d • Pi.single (inl a) 1 := by
    refine ⟨fun j ↦ w j, w (inl a), ?_⟩
    simp [funext_iff, Pi.single_apply, inclMatrix_val_mulVec] at h_lower ⊢
    grind
  -- isotropy determines `d + star d`, and the skew parameter supplies the rest of `d`
  have h_trace : d + star d = -(star (inclMatrix A (↑) *ᵥ v) ⬝ᵥ T.splitGram *ᵥ
      inclMatrix A (↑) *ᵥ v) := by
    simp [mulVec_add, mulVec_smul, inclMatrix_val_mulVec, -mulVec_mulVec] at h_isotropic
    grind
  use ⟨v, skewPart (star element * d)⟩
  have h_coef : star element * d - element * star d - element * star (inclMatrix A (↑) *ᵥ v) ⬝ᵥ
    T.splitGram *ᵥ
      inclMatrix A (↑) *ᵥ v = d := by
    grind
  simp [inclMatrix_val_mulVec, h_coef, -mulVec_mulVec]

/-- Let g lie in G_a and let i be the index of e_a or e*_a. If c times column i of g has coordinate
1 at e*_a, then it equals ν(v, β)e*_a for some Heisenberg element ν(v, β) of floor a. -/
lemma exists_col_eq_heisenbergElem (i : 𝔰.BesselIndex) (c : A) (h : g ∈ floorGroup a)
    (h_floor : floorOf i = a) (h_entry : g.val (eStar a) i * c = 1) :
    ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A,
      g *ᵥ Pi.single i c = (heisenbergElem (T := T) a p).val.val *ᵥ Pi.single (eStar a) 1 := by
  set w : 𝔰.BesselIndex → A := g.val.val *ᵥ Pi.single i c
  -- `w` vanishes on the floors below `a`, has the entry `1` at `e*_a`, and is isotropic
  have lower (j : 𝔰.BesselIndex) (hj : floorOf j < a) : w j = 0 := by
    simp [w, apply_eq_one_apply_of_mem_floorGroup h j i (by grind),
      one_apply_ne (show j ≠ i by grind)]
  have top : w (eStar a) = 1 := by simpa [w, mul_comm] using h_entry
  have isotropic : star w ⬝ᵥ T.splitGram *ᵥ w = 0 := by
    have h_zero : star (Pi.single i c) ⬝ᵥ T.splitGram *ᵥ Pi.single i c = 0 := by
      simp [h_floor]
      grind [oppositeIndex_involutive_and_floorOf_level]
    exact (form_mulVec_mulVec g _ _).trans h_zero
  exact exists_heisenbergElem_mulVec_eq lower top isotropic

omit [TraceOne A] [IsHermitianUnit T.splitGram] in
/-- If g⁻¹s lies in Q_{a+1} ∩ G_a and ge*_a = se*_a, then g⁻¹s lies in G_{a+1}. -/
lemma inv_mul_mem_floorGroup_succ (h : g⁻¹ * s ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a)
    (h_eq : g.val.val *ᵥ Pi.single (eStar a) 1 = s.val.val *ᵥ Pi.single (eStar a) 1) :
    g⁻¹ * s ∈ floorGroup (a + 1) := by
  have h_fix : (g⁻¹ * s).val.val *ᵥ Pi.single (eStar a) 1 = Pi.single (eStar a) 1 := by
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← h_eq]
    simp [mulVec_mulVec, -mulVec_single]
  refine mem_floorGroup.2 fun i j hj ↦ ?_
  by_cases h_star : j = eStar a
  · rw [h_star]
    simpa [Pi.single_apply, one_apply] using congrFun h_fix i
  · -- the other columns of floor at most `a` are those of the identity matrix by `h`
    grind [level_le_or_exists_eq_eStar, mem_inf, Fin.ext_iff]

/-- For a < ϱ and g in Q_{a+1} ∩ G_a, there is a Heisenberg element ν(v, β) of floor a such that
g⁻¹ν(v, β) lies in G_{a+1}. -/
lemma exists_heisenbergElem_mem_floorGroup
    (h : g ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a) :
    ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A,
      g⁻¹ * heisenbergElem a p ∈ floorGroup (a + 1) := by
  -- `g e*_a` has the entry `1` at `e*_a`, so it is the image of `e*_a` under some
  -- `heisenbergElem a p`
  have entry : g.val (eStar a) (eStar a) * 1 = 1 := by
    grind [partialUnitriangularGroup_apply_eStar h.1, one_apply_eq]
  obtain ⟨p, hp⟩ : ∃ p : ({ i // a + 1 ≤ floorOf i } → A) × skewAdjoint A,
      g.val.val *ᵥ Pi.single (eStar a) 1 =
        (heisenbergElem (T := T) a p).val.val *ᵥ Pi.single (eStar a) 1 :=
    exists_col_eq_heisenbergElem (eStar a) 1 h.2 rfl entry
  obtain ⟨h_floor, h_unip⟩ := heisenbergElem_mem_floorUnipotent (T := T) a p
  have h_mem : g⁻¹ * heisenbergElem a p ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a :=
    mul_mem (inv_mem h) ⟨unipotentBelow_le_partialUnitriangularGroup h_unip, h_floor⟩
  exact ⟨p, inv_mul_mem_floorGroup_succ h_mem hp⟩

/-- An element of `Q_(l+1) ∩ G_l` is a product of an element of `G_(l+1)` and one of `N_l`. -/
lemma exists_floorGroup_mul_floorUnipotent
    (h : s ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup l) :
    ∃ g ∈ floorGroup (l + 1), ∃ ν ∈ floorUnipotent l, s = g * ν := by
  by_cases hl : l < 𝔰.ϱ
  · obtain ⟨p, hp⟩ := exists_heisenbergElem_mem_floorGroup (a := ⟨l, hl⟩) (inv_mem h)
    refine ⟨s⁻¹⁻¹ * heisenbergElem ⟨l, hl⟩ p, hp, (heisenbergElem ⟨l, hl⟩ p)⁻¹, ?_, by simp⟩
    exact inv_mem (heisenbergElem_mem_floorUnipotent ⟨l, hl⟩ p)
  · -- floor `l` has no hyperbolic pair, and `s` itself lies in `floorGroup (l + 1)`
    exact ⟨s, by grind [mem_inf], 1, one_mem _, by simp⟩

/-- Every element s of Q_j (unitriangular on the first j frame vectors) is a product s = γν with γ
in G_j (fixing the basis vectors of floor below j) and ν in N_(<j) (`unipotentBelow j`). -/
lemma exists_floorGroup_mul_unipotentBelow {j : ℕ} (hs : s ∈ partialUnitriangularGroup j) :
    ∃ γ ∈ floorGroup j, ∃ ν ∈ unipotentBelow j, s = γ * ν := by
  induction j with
  | zero => exact ⟨s, by simp, 1, one_mem _, (mul_one s).symm⟩
  | succ j ih =>
    obtain ⟨γ, hγ, ν, hν, rfl⟩ := ih (by grind)
    have hν_succ : ν ∈ unipotentBelow (j + 1) := unipotentBelow_le_succ hν
    have hγ_unitri : γ ∈ partialUnitriangularGroup (j + 1) :=
      (mul_mem_cancel_right (unipotentBelow_le_partialUnitriangularGroup hν)).1 hs
    obtain ⟨g, hg, n, hn, rfl⟩ := exists_floorGroup_mul_floorUnipotent ⟨hγ_unitri, hγ⟩
    exact ⟨g, hg, n * ν, mul_mem hn.2 hν_succ, mul_assoc g n ν⟩

/-- Let `A` have a trace-one element and let the Gram matrix `T.splitGram` of the whole space be
hermitian and invertible. Then an isometry s lies in the Bessel subgroup `besselS`, the subgroup
generated by `besselU` and `besselH`, if and only if s = uh. Here u lies in `besselU`, the
isometries that are block upper unitriangular for the levels with identity middle block, and h lies
in `besselH`, the isometries fixing every basis vector of floor at most ϱ (the `e_a`, the `e*_a` and
`z`). -/
lemma _root_.GRHReadable.New.mem_besselS : s ∈ besselS ↔ ∃ u ∈ besselU, ∃ h ∈ besselH, s = u * h := by
  constructor
  · -- `s = h * ν = (h * ν * h⁻¹) * h`, and `h` normalises `unipotentBelow`
    intro hs
    obtain ⟨h, hh, ν, hν, rfl⟩ := exists_floorGroup_mul_unipotentBelow hs
    exact ⟨h * ν * h⁻¹, unipotentBelow_le_besselU (conj_mem_unipotentBelow hh hν), h, hh, by simp⟩
  · rintro ⟨u, hu, h, hh, rfl⟩
    exact mul_mem (mem_partialUnitriangularGroup_of_mem_besselU hu)
      (mem_partialUnitriangularGroup_of_mem_floorGroup hh)

/-- The Heisenberg element ν(v, β) of floor a acts on the frame by a matrix that differs from `1`
only in row a, by the products −h(v, f_c) with the frame vectors. -/
lemma frameMatrix_heisenbergElem :
    frameMatrix (heisenbergElem (T := T) a p) =
      1 - vecMulVec (Pi.single a.castSucc 1) fun c : Fin (𝔰.ϱ + 1) ↦
        star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ Pi.single (𝔰.besselFrame c) 1 := by
  refine Matrix.ext fun b c ↦ ?_
  have h_dual : (Pi.single (𝔰.besselFrame c) 1 : 𝔰.BesselIndex → A) (eStar a) = 0 := by
    cases c using Fin.lastCases <;> simp
  have h_col : frameMatrix (heisenbergElem (T := T) a p) b c =
      ((heisenbergElem (T := T) a p).val.val *ᵥ Pi.single (𝔰.besselFrame c) 1)
        (𝔰.besselFrame b) := by
    simp [frameMatrix, -heisenbergElem_mulVec]
  rw [h_col, heisenbergElem_mulVec, h_dual, ← besselFrame_castSucc]
  simp [vecMulVec_apply, Pi.single_apply, one_apply, besselFrame_injective.eq_iff, sub_eq_add_neg,
    -besselFrame_castSucc]

end FloorGroups

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### The Haar measure of `V_l` -/

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

/-- A basis of the middle space `V_ϱ`, which has Gram matrix `T` and rank `𝔰.k + 1`: a first
hyperbolic pair, `m` more pairs and an orthonormal part indexed by `ι`. So there are
`card ι + 2 * m + 2` basis vectors, and the field `card_eq` equates the two counts. As the modulus
of `det T` is 1, the change of coordinates preserves volume
(`New.Floors.HyperbolicBasis.measurePreserving_mulVec`). -/
structure HyperbolicBasis where
  /-- The matrix whose columns are the basis vectors. -/
  basisMatrix : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A
  /-- The Gram matrix of the basis for `T`: m + 1 hyperbolic planes and an orthonormal part. -/
  gram_eq : basisMatrixᴴ * T * basisMatrix = planeSumGram (hyperbolicGram (Fin m) 1)
  /-- The number of basis vectors is the rank of V_ϱ. -/
  card_eq : 𝔰.k + 1 = card ι + 2 * m + 2
  /-- The modulus of the determinant of `T` is 1. -/
  modulus_det : P.modulus T.det = 1

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

/-- The image of the measure md(c)^{d_l} dc on A under c ↦ w_l(c)⁻¹, where w_l(c) is the Weyl
element of floor l and d_l = `𝔰.k` + 1 + 2(ϱ − (l + 1)), the subtraction being truncated. -/
abbrev Place.weylLaw (l : ℕ) : Measure T.G :=
  (volume.withDensity fun c ↦ modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1)))).map fun c ↦
    (floorWeyl l c)⁻¹

/-- The indices of the hyperbolic pairs of `V_b` after the first: the `m` other pairs of `V_ϱ`, and
the pairs `e_a`, `e*_a` with `b ≤ a`. -/
abbrev FloorPairs (m : ℕ) : Type := Fin m ⊕ {i : Fin 𝔰.ϱ // b.val ≤ i}

/-- The basis of `V_b` made of the basis `F` of `V_ϱ` and the pairs `e_a`, `e*_a` with `b ≤ a`, as
the columns of a matrix. It is the block matrix of `F.basisMatrix` and the identity on these pairs,
with its rows placed among the basis indices and its columns reordered. The columns are listed in
`New.Floors.HyperbolicBasis.col_floorBasis`, and the Gram matrix is computed in
`New.Floors.HyperbolicBasis.gram_floorBasis`. -/
def HyperbolicBasis.floorBasis :
    Matrix 𝔰.BesselIndex (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) A :=
  let S : Type := {i : Fin 𝔰.ϱ // b.val ≤ i}
  -- the basis indices of `V_b`: the middle block, then the `e_a` and the `e*_a` with `b ≤ a`
  let incl : 𝔰.MiddleIndex ⊕ S ⊕ S → 𝔰.BesselIndex := inr ∘ inl ⊕ᵥ Sum.map (↑) (inr ∘ (↑))
  -- the new order: the first pair of `F.basisMatrix`; the first vectors of the other pairs; the
  -- orthonormal part; the second vectors of the other pairs
  let order : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → (Fin 2 ⊕ SplitIndex m ι) ⊕ S ⊕ S :=
    inl ∘ inl ⊕ᵥ
      (Sum.map (inr ∘ inl) inl ⊕ᵥ (inl ∘ inr ∘ inr ∘ inl ⊕ᵥ Sum.map (inr ∘ inr ∘ inr) inr))
  inclMatrix A incl * F.basisMatrix.fromBlocks 0 0 (diagonal (n := S ⊕ S) 1) * inclMatrix A order

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

/-- For measures σ_l on the unitary group, the convolution σ_{a+i−1} ∗ ⋯ ∗ σ_a in descending order
of i consecutive terms; the Dirac measure at 1 if i = 0. -/
def descConv : ℕ → ℕ → Measure T.G
  | _, 0 => dirac 1
  | a, i + 1 => descConv (a + 1) i ∗ₘ σ a

variable {σ}

/-- The measure on a quadric in V_b: the image of `New.Floors.Place.quadricMeasure` with parameter β
under the basis `F.floorBasis b`. By default, β is obtained from h(f_b, f_b) by `skewUnitMul`. -/
abbrev HyperbolicBasis.floorQuadricMeasure [_H : IsHermitianUnit T.splitGram]
    (β : skewAdjoint A := skewUnitMul (T.splitGram (𝔰.besselFrame b) (𝔰.besselFrame b))
      (IsHermitian.apply IsHermitianUnit.conjTranspose_eq (𝔰.besselFrame b) (𝔰.besselFrame b))) :
    Measure (𝔰.BesselIndex → A) :=
  (quadricMeasure (hyperbolicGram (FloorPairs b m) 1) β).map (F.floorBasis b *ᵥ ·)

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The real unitary group G₁, unipotent coordinates and Bessel functions

The form `(𝔰.middleGram N).splitGram` on the space Y₀ of column vectors indexed by `𝔰.BesselIndex`
is the sum of ϱ hyperbolic planes, the identity form on X₀ = A^κ and a line of norm −N. Its
archimedean version is the complex form `New.Shape.J₁`, whose space has basis `e_a`, `x_i`, `z`,
`e*_a` with `h(z, z) = -1` for the hermitian form `h`, and frame `e_0, …, e_{ϱ-1}, z`. The file
embeds the unitary group of X₀ in U(Y₀) and in `G₁`. It gives explicit elements of the unipotent
groups 𝖴⁰ = `New.Shape.Form.besselU0` and 𝖴 = `New.Shape.Form.besselU`, and measures on them. It
then defines Bessel functions on `G₁`.

## Main definitions and results

* `New.exists_besselU_mul_toBesselH`: for N a unit, a coefficient ring with an element of trace one
  and an invertible hermitian form, every element of `besselS` is a product `u h` with `u` in
  `besselU` and `h` in the image of `New.toBesselH`.
* `New.Shape.G₁`, `New.Shape.J₁`: the group and its form.
* `New.RealPlace.unipotentOf`, `New.RealPlace.mem_besselU0_iff_unipotentOf`: a parametrization of
  the unipotent group `New.Shape.Form.besselU0` that fixes the frame.
* `New.RealPlace.embedH`: the unitary group of the `x_i` inside `G₁`.
* `New.Shape.besselHaar₀`, `New.Shape.besselHaar`: measures on 𝖴⁰ and 𝖴, pushed forward from
  Lebesgue measure on the parameters and, for 𝖴, from its product with the measure on 𝖴⁰.
* `New.IsBesselFunction`: bounded measurable functions that transform by a character under the
  unipotent group `New.Shape.Form.besselU` and by `rep` under `U(κ)`.

Notions from other files:
* `New.Shape.Form.splitGram T`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T. Identity blocks pair the first and last ϱ indices, T is the middle block, and all other
  entries are zero.
* `New.inclMatrix`: for a map u : m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.frameMatrix`: the square submatrix on the rows and columns of the frame.
* `New.Shape.Form.besselS`: the Bessel subgroup, generated by the unipotent group 𝖴 =
  `New.Shape.Form.besselU` and the fixer H = `New.Shape.Form.besselH` of the basis vectors that
  are not indexed by κ.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`
and `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

/-!
## The embedding of U(X₀) in U(Y₀) and its image H

The form `(𝔰.middleGram N).splitGram` on Y₀ is ϱ hyperbolic planes plus the identity form on
X₀ = A^κ plus a line of norm −N. H is the group `New.Shape.Form.besselH` of isometries that fix the
basis vectors not indexed by κ.

* `New.toBesselH`: the extension of a unitary κ × κ matrix by the identity.
-/

namespace New

variable {A : Type _} [CommRing A] [StarRing A] {𝔰 : Shape} {N : A}

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups

attribute [local simp] _root_.GRHReadable.New.toBesselH
/-- Let `(𝔰.middleGram N).G` be the unitary group of the form made of ϱ hyperbolic planes, the
identity form on X₀ = A^κ and a line of norm −N. If N is a unit, every element of
H = `New.Shape.Form.besselH`, the fixer of the basis vectors outside X₀, is the extension
`New.toBesselH` of a unitary κ × κ matrix by the identity. -/
lemma exists_eq_toBesselH {h : (𝔰.middleGram N).G} (hh : h ∈ besselH) (hN : IsUnit N) :
    ∃ u : U (1 : Matrix 𝔰.κ 𝔰.κ A), h = toBesselH 𝔰 N u := by
  -- `h` differs from the identity only in the columns `𝔰.indexX₀ a`, at the rows `𝔰.indexX₀ b` and
  -- the row of the extra basis vector `z`. It preserves the form, so these columns are orthogonal
  -- to `z` (of norm `-N`, a unit) and orthonormal.
  let m : Matrix 𝔰.κ 𝔰.κ A := h.val.val.submatrix 𝔰.indexX₀ 𝔰.indexX₀
  have h_form : h.val.valᴴ * (𝔰.middleGram N).splitGram * h.val.val =
      (𝔰.middleGram N).splitGram := mem_U.1 h.property
  have h_row (a : 𝔰.κ) : h.val.val 𝔰.z (𝔰.indexX₀ a) = 0 := hN.mul_right_eq_zero.1 <| by
    simpa [apply_eq_one_apply_of_mem_floorGroup hh, middleGram, splitGram, Matrix.mul_apply,
      Matrix.one_apply]
      using congr_fun₂ h_form 𝔰.z (𝔰.indexX₀ a)
  have h_unitary : mᴴ * 1 * m = 1 := by
    ext a b
    simpa [m, apply_eq_one_apply_of_mem_floorGroup hh, h_row, middleGram, splitGram,
      Matrix.mul_apply, Matrix.one_apply]
      using congr_fun₂ h_form (𝔰.indexX₀ a) (𝔰.indexX₀ b)
  use U.of (by simp) m h_unitary
  ext : 2
  simp [m, apply_eq_one_apply_of_mem_floorGroup hh, h_row, ← ext_iff, Matrix.one_apply]

/-- Assume that A has a chosen element of trace one, that the form `(𝔰.middleGram N).splitGram` (ϱ
hyperbolic planes, the identity form on X₀ = A^κ and a line of norm −N) is hermitian and invertible,
and that N is a unit. In its unitary group, the Bessel subgroup `besselS` is generated by the
unipotent group `besselU` and by the fixer of the basis vectors outside X₀. Every element of it is
a product `u * New.toBesselH 𝔰 N g`, with `u` in `besselU` and `g` a unitary κ × κ matrix, which
`New.toBesselH` extends by the identity. -/
lemma exists_besselU_mul_toBesselH [TraceOne A] [IsHermitianUnit (𝔰.middleGram N).splitGram]
    {s : (𝔰.middleGram N).G} (hs : s ∈ besselS) (hN : IsUnit N) :
    ∃ u ∈ besselU, ∃ g : U (1 : Matrix 𝔰.κ 𝔰.κ A), s = u * toBesselH 𝔰 N g := by
  obtain ⟨u, hu, h, hh, rfl⟩ := mem_besselS.1 hs
  obtain ⟨g, rfl⟩ := exists_eq_toBesselH hh hN
  exact ⟨u, hu, g, rfl⟩

/-- Assume that A has a chosen element of trace one, and that N is a unit. Let `𝔰.middleGram N` be
the diagonal matrix with entries 1 on κ and −N at the extra point, and assume its split form
`(𝔰.middleGram N).splitGram` is hermitian and invertible; this split form is the Gram matrix of ϱ
hyperbolic planes plus that middle block. For `a < ϱ` and a row `r` that vanishes at the columns
`c ≤ a`, some `u` in the Bessel unipotent group `besselU` has `frameMatrix u` equal to the identity
matrix plus `r` in row `a`; here `besselU` consists of the isometries of the split form that are
block upper unitriangular for the Bessel levels, and `frameMatrix u` is the submatrix of `u` on the
frame (e_0, …, e_{ϱ-1}, z). -/
lemma exists_mem_besselU_frameMatrix_eq_one_add_row {A : Type} [CommRing A] [StarRing A]
    [TraceOne A] {N : A} [IsHermitianUnit (𝔰.middleGram N).splitGram] (hN : IsUnit N) (a : Fin 𝔰.ϱ)
    (r : Fin (𝔰.ϱ + 1) → A) (hr_zero : ∀ c : Fin (𝔰.ϱ + 1), c ≤ a.castSucc → r c = 0) :
    ∃ u ∈ (𝔰.middleGram N).besselU,
      frameMatrix u = 1 + vecMulVec (Pi.single a.castSucc 1) r := by
  -- The Heisenberg element of floor `a` with vector `v` acts on the frame `f` by `1` minus the row
  -- `h(v, f_c)` in row `a`. Take `v` equal to `-r̄_c` at `e*_c` and to `r̄_ϱ / N̄` at `z`, since
  -- `h(e*_c, e_c) = 1` and `h(z, z) = -N`.
  let v : 𝔰.BesselIndex → A
    | Sum.inr (Sum.inr c) => -star (r c.castSucc)
    | Sum.inr (Sum.inl (Sum.inr _)) => star (r (Fin.last 𝔰.ϱ) * ↑hN.unit⁻¹)
    | _ => 0
  -- `v` vanishes on the floors at most `a`, so it is a vector of the floors at least `a + 1`.
  have hv_floor (i : 𝔰.BesselIndex) (hi : ¬ (a : ℕ) + 1 ≤ floorOf i) : v i = 0 := by
    rcases i with c | (k | ⟨⟩) | c <;> simp [floorOf, v] at hi ⊢
    have hc : c ≤ a := Fin.le_def.2 (by omega)
    simp [hr_zero _ (Fin.castSucc_le_castSucc_iff.2 hc)]
  have h_incl : inclMatrix A (Subtype.val : {i : 𝔰.BesselIndex // (a : ℕ) + 1 ≤ floorOf i} →
      𝔰.BesselIndex) *ᵥ (fun i ↦ v i.val) = v := by
    grind [inclMatrix_val_mulVec]
  -- The column of the form at `z` is `-N` at `z`.
  have h_col : (𝔰.middleGram N).splitGram.col 𝔰.z = Pi.single 𝔰.z (-N) := by
    ext i
    rcases i with b | (k | ⟨⟩) | b <;> simp [splitGram, middleGram, Floors.hyperbolicGram]
  have h_row (c : Fin (𝔰.ϱ + 1)) :
      star v ⬝ᵥ (𝔰.middleGram N).splitGram *ᵥ Pi.single (𝔰.besselFrame c) 1 = -r c := by
    induction c using Fin.lastCases with
    | last => simp [besselFrame_top, h_col, v, mul_assoc]
    | cast c => simp [besselFrame_castSucc, splitGram_col (Sum.inl c), v]
  refine ⟨TraceOne.heisenbergElem a (fun i ↦ v i.val, 0),
    unipotentBelow_le_besselU (heisenbergElem_mem_floorUnipotent a (fun i ↦ v i.val, 0)).2, ?_⟩
  rw [frameMatrix_heisenbergElem, ← sub_neg_eq_add, ← vecMulVec_neg]
  congr! with c
  simpa [h_incl] using h_row c

/-- Make three assumptions. First, `A` is a commutative ring with involution and a chosen `τ` with
`τ + τ̄ = 1`. Second, the form `(𝔰.middleGram N).splitGram` is hermitian and invertible; this form
consists of ϱ hyperbolic planes, the identity form on X₀ = A^κ and a line of norm −N. Third, `N` is
a unit. Then every upper unitriangular matrix `M` of size ϱ + 1 equals `frameMatrix u` for some `u`
in `besselU`. Here `besselU` is the group of isometries of this form that are block upper
unitriangular for the levels `New.BesselIndex.level`, so their middle diagonal block is the
identity. `frameMatrix u` is the square submatrix of `u` on the rows and columns of the frame
(e_0, …, e_{ϱ-1}, z). -/
lemma exists_mem_besselU_frameMatrix_eq {A : Type} [CommRing A] [StarRing A] [TraceOne A]
    {N : A} [IsHermitianUnit (𝔰.middleGram N).splitGram] (hN : IsUnit N)
    {M : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A}
    (hM_unitri : ∀ a b : Fin (𝔰.ϱ + 1), b ≤ a →
      M a b = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A) a b) :
    ∃ u ∈ (𝔰.middleGram N).besselU, frameMatrix u = M := by
  -- Let `truncated k` be `M` with its rows of index below `k` replaced by those of `1`. Going from
  -- `k + 1` down to `k` multiplies on the right by a matrix that differs from `1` in row `k` only.
  let truncated (k : ℕ) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A :=
    of fun i c ↦ if k ≤ (i : ℕ) then M i c else (1 : Matrix _ _ A) i c
  have h_split (a : Fin 𝔰.ϱ) : truncated a = truncated (a + 1) *
      (1 + vecMulVec (Pi.single a.castSucc 1) (M a.castSucc - Pi.single a.castSucc 1)) := by
    have h_col : (truncated (a + 1)).col a.castSucc = Pi.single a.castSucc 1 := by
      funext i
      grind [col_apply, of_apply, Matrix.one_apply, Fin.le_def, Fin.val_castSucc]
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_single_one, h_col]
    ext i c
    grind [Matrix.add_apply, of_apply, vecMulVec_apply, Matrix.one_apply, Pi.sub_apply]
  have h_all (k : ℕ) (hk : k ≤ 𝔰.ϱ) :
      ∃ u ∈ (𝔰.middleGram N).besselU, frameMatrix u = truncated k := by
    induction hk using Nat.decreasingInduction with
    | self =>
      -- The last row of `M` is that of `1`, so `truncated ϱ = 1`.
      have h_top : truncated 𝔰.ϱ = 1 := by
        ext i c
        grind [of_apply, Fin.le_def]
      exact ⟨1, one_mem _, by
        simp [h_top, frameMatrix, ← ext_iff, one_apply, besselFrame_injective.eq_iff]⟩
    | of_succ k hk ih =>
      obtain ⟨u, hu, hu_frame⟩ := ih
      let a : Fin 𝔰.ϱ := ⟨k, hk⟩
      obtain ⟨x, hx, hx_frame⟩ := exists_mem_besselU_frameMatrix_eq_one_add_row hN a
        (M a.castSucc - Pi.single a.castSucc 1) fun c hc ↦ by
          simp [hM_unitri _ c hc, one_apply, Pi.single_apply, eq_comm]
      exact ⟨u * x, mul_mem hu hx, by rw [frameMatrix_mul hx, hu_frame, hx_frame, ← h_split a]⟩
  simpa [truncated, ← Matrix.ext_iff] using h_all 0 (Nat.zero_le _)

end New

/-!
## The real group G₁, frame and column matrices, free-entry coordinates

Definitions for the archimedean group `New.Shape.G₁`, the unitary group of the complex form
`New.Shape.J₁`. Its basis is `e_a`, `x_i`, `z`, `e*_a`, indexed by `New.Shape.BesselIndex`, also
written `SplitIndex 𝔰.ϱ 𝔰.MiddleIndex` or `Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ`, as `inl a`,
`inr (inl (inl i))`, `inr (inl (inr ()))`, `inr (inr a)`. The frame `New.Shape.besselFrame` is
`(f_0, …, f_ϱ) = (e_0, …, e_{ϱ-1}, z)`.
-/

section RealFrame

open _root_.GRHReadable.Matrix _root_.Matrix

 namespace New

namespace RealPlace

/-! ### Upper unitriangular matrices, and properties of `J₁` -/

end RealPlace

end New

end RealFrame

/-!
## Explicit elements of 𝖴⁰, H and 𝖴 in G₁

Explicit matrices for subgroups of the unitary group `New.Shape.G₁` of the form `New.Shape.J₁`, with
basis `e_a`, `x_i`, `z`, `e*_a`.

* `New.RealPlace.liftUnitriangular`: an element of `New.Shape.Form.besselU` with a given
  unitriangular block on the frame.
-/

section UnipotentCoords

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape} {l m n o : Type} [Fintype n] [DecidableEq n]
  {e : m → n} {e' : l → n} {M : Matrix m o ℂ}

/-! ### Matrices of basis columns -/

variable [Fintype m]

/-! ### The explicit elements -/

/-- Left multiplication by `embedH h`, the unitary matrix that acts by h on the span of the `x_i`
and fixes the other basis vectors, preserves the L² operator norm. -/
lemma norm_embedH_mul {u : 𝔰.G₁} (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    ‖(embedH h * u).val.val‖ = ‖u.val.val‖ := by
  refine norm_mem_unitary_mul (U := (embedH h).val.val) _ ?_
  simp [unitary, star, ← U.inv_val_eq_conjTranspose, val_toBesselH_apply_coe,
    fromBlocks_conjTranspose, fromBlocks_multiply]

/-! ### Membership in the subgroups -/

end New.RealPlace

end UnipotentCoords

/-!
## Bessel functions on G₁ and right convolution

* `New.convolve`: the convolution of a vector-valued function with a complex function on a group.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

variable {𝔰 : Shape} {I : Type*} [Fintype I] [DecidableEq I]
  (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)

/-- The unitary matrix representation `rep` of `U(κ)`, acting by continuous linear operators on
Euclidean space. -/
noncomputable def DiscreteSeries.besselValueRep :
    U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitary (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :=
  (Unitary.map (StarMulEquiv.ofClass (toEuclideanCLM (𝕜 := ℂ))).toStarMonoidHom).toMonoidHom.comp
    rep

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.CuspKernel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kernels kill bounded radical-invariant functions; dilations along isotropic subspaces

The file proves that, under hypotheses stated below, integration against an idempotent kernel kills
bounded continuous functions that are left invariant under a radical, namely the elements `r` with
`(r, 1) ∈ D` for a subgroup `D` of `G × ℂˣ`
(`New.DiscreteSeries.integral_idempotentKernel_mul_eq_zero`). It also proves that, for unitary
groups, dilations along an isotropic subspace meet every conjugate of a neighbourhood of `1`
(`New.DiscreteSeries.exists_conj_mem_dilationGroup`). The second result is used for the hypothesis
`hD_near` of the first.

The imported notions used in the statements are:
* `IsIdempotentKernel e`: `e` is continuous, integrable and self-adjoint, `e 1 ≠ 0`, and the
  convolution `e * δ_x * e` is `(e x⁻¹ / e 1) • e`;
* `U J`: the group of invertible matrices `g` with `gᴴ * J * g = J`;
* `dilationGroup A`: the pairs `(g, c)` with `g ∈ U J` and `c` a unit, such that `g * A = c • A`
  and `wᴴ * J * g * v = wᴴ * J * v` whenever the columns of `v` and `w` are `J`-orthogonal to
  those of `A`.

## Relation to the literature

Known result: coefficients of integrable discrete series are cusp forms. The vanishing of constant
terms is proved for any continuous self-adjoint integrable minimal idempotent `e` with `‖e‖ * ℓ`
integrable, tested on bounded continuous functions invariant under the radical, under the
hypotheses on `H`, `ℓ` and `D` stated below. Source: R. Godement, C. R. Acad. Sci. Paris 225
(1947) 521-523, 657-659; N. Wallach, Real Reductive Groups I (1988), ch. 7; the closest to the proof
here are B. Barnes, Proc. Edinburgh Math. Soc. 23 (1980), and A. Valette, Math. Ann. 294 (1992)
277-287.
-/

/-!
## A kernel kills bounded functions left invariant under a radical

`New.DiscreteSeries.integral_idempotentKernel_mul_eq_zero` is the abstract form of the vanishing of
constant terms that makes forms cuspidal. In the application `D` consists of dilations along an
isotropic subspace paired with their scale factors, and `H` is a logarithmic height.
-/

section KernelVanishing

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.BoundedContinuousFunction _root_.MeasureTheory.BoundedContinuousFunction

namespace New.DiscreteSeries

/-- An element `X` of a normed algebra that anticommutes with an element `U` within `1 / 2` of
`1` is zero. -/
lemma eq_zero_of_anticommute {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {U X : A}
    (hU : ‖1 - U‖ ≤ 1 / 2) (h_anti : U * X = -(X * U)) : X = 0 := by
  have h_two : (2 : ℂ) • X = (1 - U) * X + X * (1 - U) := by
    simp [mul_sub, h_anti, two_smul, sub_mul]
  have h_le : ‖(2 : ℂ) • X‖ ≤ 1 / 2 * ‖X‖ + ‖X‖ * (1 / 2) := by
    grw [h_two, norm_add_le, norm_mul_le, norm_mul_le, hU]
  rw [norm_smul, norm_ofNat] at h_le
  exact norm_le_zero_iff.mp (by linarith)

/-- The product of an integrable function `k` with a translate of a bounded continuous function
`φ` is integrable. -/
lemma integrable_mul_translate {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G] {k : G → ℂ} (hk : Integrable k)
    (φ : G →ᵇ ℂ) (y : G) : Integrable fun g : G ↦ k g * φ (y * g) :=
  hk.mul_bdd (c := ‖φ‖) (by fun_prop) (by simp [norm_coe_le_norm])

/-- The integral of an integrable function `k` against a translate of a bounded continuous
function `φ` is at most the `L¹` norm of `k` times the supremum norm of `φ`. -/
lemma norm_integral_mul_translate_le {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    {k : G → ℂ} (hk : Integrable k) (φ : G →ᵇ ℂ) (y : G) :
    ‖∫ g : G, k g * φ (y * g)‖ ≤ ‖hk.toL1‖ * ‖φ‖ := by
  rw [L1.norm_of_fun_eq_integral_norm, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.norm.mul_const ‖φ‖) (.of_forall fun g ↦ ?_)
  simp [norm_coe_le_norm, mul_le_mul_of_nonneg_left]

/-- The integrals of an integrable function `e` against the translates of `φ` by `y` and by `y * b`
differ by at most the `L¹` distance of `e` and its translate by `b`, times the norm of `φ`. -/
lemma norm_integral_mul_translate_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsMulLeftInvariant] {e : G → ℂ} (he : Integrable e) (φ : G →ᵇ ℂ) (y b : G) :
    ‖(∫ g : G, e g * φ (y * g)) - ∫ g : G, e g * φ (y * b * g)‖ ≤
      ‖(he.sub (he.comp_mul_left b⁻¹)).toL1‖ * ‖φ‖ := by
  have h_subst : ∫ g : G, e g * φ (y * b * g) = ∫ g : G, e (b⁻¹ * g) * φ (y * g) := by
    simpa [mul_assoc] using integral_mul_left_eq_self (fun g : G ↦ e (b⁻¹ * g) * φ (y * g)) b
  rw [h_subst, ← integral_sub (integrable_mul_translate he φ y)
    (integrable_mul_translate (he.comp_mul_left b⁻¹) φ y)]
  simpa [sub_mul] using norm_integral_mul_translate_le (he.sub (he.comp_mul_left b⁻¹)) φ y

/-- If `H (y * g)` differs from `H y` by at most `ℓ g`, then the integral of `e` against
`φ (y * g)` times the variation of the phase `circleMap 0 1 (H * θ)`, that is `exp (i H θ)`, is at
most `|θ|` times the integral of `‖e‖ * ℓ` times the norm of `φ`. -/
lemma norm_integral_mul_phase_sub_le {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    {e : G → ℂ} {H ℓ : G → ℝ} (hℓ : Integrable fun g : G ↦ ‖e g‖ * ℓ g)
    (hH_lip : ∀ y g : G, |H (y * g) - H y| ≤ ℓ g) (θ : ℝ) (φ : G →ᵇ ℂ) (y : G) :
    ‖∫ g : G, e g * ((circleMap 0 1 (H (y * g) * θ) - circleMap 0 1 (H y * θ)) * φ (y * g))‖ ≤
      |θ| * (∫ g : G, ‖e g‖ * ℓ g) * ‖φ‖ := by
  rw [← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hℓ.const_mul |θ|).mul_const ‖φ‖) (.of_forall fun g ↦ ?_)
  have h_phase : ‖circleMap 0 1 (H (y * g) * θ) - circleMap 0 1 (H y * θ)‖ ≤ |θ| * ℓ g := by
    grw [(lipschitzWith_circleMap 0 1).norm_sub_le, ← hH_lip y g]
    simp [mul_comm _ θ, ← mul_sub]
  grw [norm_mul, norm_mul, φ.norm_coe_le_norm, h_phase]
  exact le_of_eq (by ring)

/-- Integrating the right translates of `φ` against an integrable function `e` is a bounded
operator on the bounded continuous functions. -/
lemma exists_kernel_operator {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G] {e : G → ℂ} (he : Integrable e) :
    ∃ T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ, ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g) := by
  have h_cont (φ : G →ᵇ ℂ) : Continuous fun y : G ↦ ∫ g : G, e g * φ (y * g) :=
    continuous_of_dominated (by fun_prop) (by simp [norm_coe_le_norm, mul_le_mul_of_nonneg_left])
      (he.norm.mul_const ‖φ‖) (.of_forall (by fun_prop))
  let T : (G →ᵇ ℂ) →ₗ[ℂ] G →ᵇ ℂ :=
    { toFun φ := ofNormedAddCommGroup _ (h_cont φ) _ (norm_integral_mul_translate_le he φ)
      map_add' := by simp [integrable_mul_translate he, integral_add, mul_add, DFunLike.ext_iff]
      map_smul' := by simp [mul_left_comm, integral_const_mul, DFunLike.ext_iff] }
  have hT (φ : G →ᵇ ℂ) : ‖T φ‖ ≤ ‖he.toL1‖ * ‖φ‖ :=
    norm_le_of_nonempty.mpr (norm_integral_mul_translate_le he φ)
  exact ⟨T.mkContinuous ‖he.toL1‖ hT, fun _ _ ↦ rfl⟩

/-- Integration against a minimal idempotent kernel `e` (continuous, integrable, self-adjoint, with
`e * δ_x * e` a multiple of `e`) is an idempotent operator. -/
lemma kernel_operator_idempotent {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsHaarMeasure] {e : G → ℂ} (h_ker : IsIdempotentKernel e)
    {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ}
    (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g)) (φ : G →ᵇ ℂ) :
    T (T φ) = T φ := by
  ext y
  have h_bounded : IsBoundedMeasurable fun g : G ↦ φ (y * g) :=
    .of_continuous ⟨‖φ‖, fun g ↦ φ.norm_coe_le_norm (y * g)⟩
  -- The associativity of convolution, applied to `e * e * φ`.
  calc T (T φ) y
    _ = ∫ x : G, e x * ∫ g : G, e g * φ (y * (x * g)) := by simp only [hT, mul_assoc]
    _ = ∫ g : G, (∫ x : G, e x * e (x⁻¹ * g)) * φ (y * g) :=
      integral_smul_integral_eq_integral_conv_smul id h_ker.integrable h_ker.integrable h_bounded
    _ = T φ y := by simp only [h_ker.convolution_self, hT]

/-- Left translation by `a`, where `(a, z) ∈ D`, preserves the space `V` of the functions fixed by
the kernel operator `T` and left invariant under the elements `r` with `(r, 1) ∈ D`. -/
lemma exists_left_translation_operator {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasureSpace G] {e : G → ℂ} {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ}
    (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g))
    {D : Subgroup (G × ℂˣ)} {V : Submodule ℂ (G →ᵇ ℂ)}
    (hV : ∀ φ : G →ᵇ ℂ, φ ∈ V ↔ T φ = φ ∧ ∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g)
    {a : G} {z : ℂˣ} (ha : (a, z) ∈ D) :
    ∃ U : V →L[ℂ] V, ∀ (φ : V) (y : G), (U φ).1 y = φ.1 (a * y) := by
  refine ⟨(compContinuousCLM _ _ (.mulLeft a)).restrict fun φ hφ ↦ ?_, fun _ _ ↦ rfl⟩
  obtain ⟨h_fix, h_inv⟩ := (hV φ).1 hφ
  refine (hV _).2 ⟨ext fun y ↦ ?_, fun r hr g ↦ ?_⟩
  · simpa [hT, mul_assoc] using DFunLike.congr_fun h_fix (a * y)
  · have h_conj : (a * r * a⁻¹, 1) ∈ D := by simpa using mul_mem (mul_mem ha hr) (inv_mem ha)
    simpa [mul_assoc] using h_inv (a * r * a⁻¹) h_conj (a * g)

/-- Let `D` be a subgroup of `G × ℂˣ` and `V` the space of functions fixed by the kernel operator
`T` and invariant under the radical, the `r` with `(r, 1) ∈ D`. If `(a, z) ∈ D` and for every `y`
some `b y` with `(y * b y * y⁻¹, z) ∈ D` translates `e` by less than `1 / 2` in `L¹`, then the
translation `U` of `V` by `a` is within `1 / 2` of the identity. -/
lemma norm_one_sub_left_translation_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsMulLeftInvariant] {e : G → ℂ}
    (he : Integrable e) {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ}
    (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g))
    {D : Subgroup (G × ℂˣ)} {V : Submodule ℂ (G →ᵇ ℂ)}
    (hV : ∀ φ : G →ᵇ ℂ, φ ∈ V ↔ T φ = φ ∧ ∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g)
    {a : G} {z : ℂˣ} (ha : (a, z) ∈ D) {b : G → G} (hb : ∀ y : G, (y * b y * y⁻¹, z) ∈ D)
    (hb_dist : ∀ y : G, ‖(he.sub (he.comp_mul_left (b y)⁻¹)).toL1‖ < 1 / 2)
    {U : V →L[ℂ] V} (hU : ∀ (φ : V) (y : G), (U φ).1 y = φ.1 (a * y)) : ‖1 - U‖ ≤ 1 / 2 := by
  refine (1 - U).opNorm_le_bound one_half_pos.le fun ⟨φ, hφ⟩ ↦ norm_le_of_nonempty.2 fun y ↦ ?_
  obtain ⟨h_fix, h_inv⟩ := (hV φ).1 hφ
  have h_rad : (y * b y * y⁻¹ * a⁻¹, 1) ∈ D := by simpa using mul_mem (hb y) (inv_mem ha)
  calc ‖((1 - U) ⟨φ, hφ⟩).1 y‖
    _ = ‖T φ y - T φ (y * b y)‖ := by
      -- `φ (a * y) = φ (y * b y)`, as `φ` is invariant under `y * b y * y⁻¹ * a⁻¹`.
      simp [hU, h_fix, ← h_inv _ h_rad (a * y), mul_assoc]
    _ ≤ 1 / 2 * ‖φ‖ := by grw [hT, hT, norm_integral_mul_translate_sub_le he φ y (b y), hb_dist y]

/-- Let `T φ y = ∫ g, e g * φ (y * g)` and `χ = exp (i H θ)`, where `|H (y * g) - H y| ≤ ℓ g` and
`|θ| * ∫ g, ‖e g‖ * ℓ g < 1`. If `T` fixes `φ` and kills `χ * φ`, then `φ = 0`. -/
lemma eq_zero_of_map_phase_mul_eq_zero {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    {e : G → ℂ} {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ}
    (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g)) {H ℓ : G → ℝ}
    (hℓ : Integrable fun g : G ↦ ‖e g‖ * ℓ g) (hH_lip : ∀ y g : G, |H (y * g) - H y| ≤ ℓ g) {θ : ℝ}
    (hθ : |θ| * ∫ g : G, ‖e g‖ * ℓ g < 1) {χ φ : G →ᵇ ℂ}
    (hχ : ∀ g : G, χ g = circleMap 0 1 (H g * θ)) (h_fix : T φ = φ) (h_zero : T (χ * φ) = 0) :
    φ = 0 := by
  have h_norm : ‖φ‖ ≤ |θ| * (∫ g : G, ‖e g‖ * ℓ g) * ‖φ‖ := norm_le_of_nonempty.2 fun y ↦
    calc ‖φ y‖
      _ = ‖T (χ * φ - χ y • φ) y‖ := by simp [h_zero, h_fix, hχ]
      _ = ‖∫ g : G, e g * ((χ (y * g) - χ y) * φ (y * g))‖ := by simp [hT, sub_mul, -map_sub]
      _ ≤ |θ| * (∫ g : G, ‖e g‖ * ℓ g) * ‖φ‖ := by
        simpa [hχ] using norm_integral_mul_phase_sub_le hℓ hH_lip θ φ y
  by_contra hφ
  exact (mul_lt_of_lt_one_left (norm_pos_iff.2 hφ) hθ).not_ge h_norm

/-- Let `G` be a second countable topological group with a left-invariant Borel measure. Let `e` be
integrable and `T` the operator on bounded continuous functions with `T φ y = ∫ e g * φ (y * g)`,
and let `D` be a subgroup of `G × ℂˣ`. Let `V` be the functions fixed by `T` and invariant under
left translation by every `r` with `(r, 1) ∈ D`, where `T` maps such invariant functions into `V`.
Let `H` be continuous with `|H (y * g) - H y| ≤ ℓ g`, where `‖e‖ * ℓ` is integrable, and with
`H (r * g) = H g - log ‖c‖` for `(r, c) ∈ D`. If `log ‖z‖ ≠ 0`, `(a, z) ∈ D`, and for every `y` the
element `b y` has `(y * b y * y⁻¹, z) ∈ D` and `‖e - e ((b y)⁻¹ * ·)‖` in `L¹` is less than `1 / 2`,
then `V = 0`. -/
lemma eq_zero_of_mem_fixed_invariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsMulLeftInvariant] {e : G → ℂ}
    (he : Integrable e) {H ℓ : G → ℝ} (hℓ : Integrable fun g : G ↦ ‖e g‖ * ℓ g) (hH : Continuous H)
    (hH_lip : ∀ y g : G, |H (y * g) - H y| ≤ ℓ g) {D : Subgroup (G × ℂˣ)}
    (hD_shift : ∀ w ∈ D, ∀ g : G, H (w.1 * g) = -Real.log ‖(w.2 : ℂ)‖ + H g)
    {T : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ} (hT : ∀ (φ : G →ᵇ ℂ) (y : G), T φ y = ∫ g : G, e g * φ (y * g))
    {V : Submodule ℂ (G →ᵇ ℂ)}
    (hV : ∀ φ : G →ᵇ ℂ, φ ∈ V ↔ T φ = φ ∧ ∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g)
    (hTV : ∀ φ : G →ᵇ ℂ, (∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g) → T φ ∈ V)
    {a : G} {z : ℂˣ} (ha : (a, z) ∈ D) (hτ : Real.log ‖(z : ℂ)‖ ≠ 0) {b : G → G}
    (hb : ∀ y : G, (y * b y * y⁻¹, z) ∈ D)
    (hb_dist : ∀ y : G, ‖(he.sub (he.comp_mul_left (b y)⁻¹)).toL1‖ < 1 / 2) (ψ : V) : ψ = 0 := by
  -- A translation `U` close to `1` anticommutes with a power of a twisted form `S` of `T`, so `S`
  -- is nilpotent. It is also injective, so `V = 0`.
  set τ : ℝ := Real.log ‖(z : ℂ)‖
  -- `n` is so large that the phase `χ` below varies little against `e`.
  let c : ℝ := |Real.pi| / |τ| * ∫ g : G, ‖e g‖ * ℓ g
  obtain ⟨n, hn_pos, hn⟩ : ∃ n : ℕ, 0 < n ∧ c < n := by simpa using exists_nat_gt (0 ⊔ c)
  -- `U` is left translation by `a`.
  obtain ⟨U, hU⟩ := exists_left_translation_operator hT hV ha
  -- `S φ = T (χ * φ)` for the phase `χ = exp (-i π H / (τ n))`, invariant under the radical.
  let θ : ℝ := Real.pi / -τ / n
  let χ : G →ᵇ ℂ :=
    ofNormedAddCommGroup (fun g : G ↦ circleMap 0 1 (H g * θ)) (by fun_prop) 1 (by simp)
  obtain ⟨S, hS⟩ : ∃ S : V →L[ℂ] V, ∀ φ : V, (S φ).1 = T (χ * φ.1) := by
    refine ⟨(T * .mul ℂ (G →ᵇ ℂ) χ).restrict fun φ hφ ↦ hTV _ fun r hr g ↦ ?_, fun _ ↦ rfl⟩
    obtain ⟨-, h_inv⟩ := (hV φ).1 hφ
    simp [χ, hD_shift _ hr, h_inv r hr]
  -- Translation by `a` multiplies `χ` by `exp (i π / n)`, so `U` anticommutes with `S ^ n`.
  have hχ_shift (g : G) : χ (a * g) = exp (1 / n * Real.pi * I) * χ g := by
    have h_angle : H (a * g) * θ = H g * θ + 1 / n * Real.pi := by
      simp [θ, hD_shift (a, z) ha, τ, field]
    simp only [χ, coe_ofNormedAddCommGroup, circleMap, h_angle]
    simp [exp_add, mul_comm, mul_add]
  have h_semi : SemiconjBy U S (exp (1 / n * Real.pi * I) • S) := by
    ext
    simp [hU, hS, hT, ← integral_const_mul, hχ_shift, mul_left_comm, mul_assoc]
  have h_anti : U * S ^ n = -(S ^ n * U) := by
    have h_exp : exp (1 / n * Real.pi * I) ^ n = -1 := by
      simp [← exp_nat_mul, hn_pos.ne', field, mul_assoc]
    rw [(h_semi.pow_right n).eq, smul_pow, h_exp, neg_one_smul, neg_mul]
  have h_nil : S ^ n = 0 :=
    eq_zero_of_anticommute (norm_one_sub_left_translation_le he hT hV ha hb hb_dist hU) h_anti
  have h_inj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).2 fun ⟨φ, hφ⟩ hSφ ↦ Subtype.ext ?_
    have h_zero : T (χ * φ) = 0 := by simpa [hSφ] using (hS ⟨φ, hφ⟩).symm
    have hθ : |θ| * (∫ g : G, ‖e g‖ * ℓ g) = c / n := by simp [θ, c, abs_div, field]
    exact eq_zero_of_map_phase_mul_eq_zero hT hℓ hH_lip (by rwa [hθ, div_lt_one (by positivity)])
      (fun _ ↦ rfl) ((hV φ).1 hφ).1 h_zero
  exact h_inj.iterate n (by simpa using show (S ^ n) ψ = 0 by simp [h_nil])

/-- Vanishing of constant terms. Let `G` be a second countable locally compact group with left Haar
measure and let `e` be a minimal idempotent kernel (continuous, integrable, self-adjoint, with
`e * δ_x * e` a multiple of `e`) with `‖e‖ * ℓ` integrable, where `H` is a continuous function with
`|H (x * g) - H x| ≤ ℓ g`. Let `D` be a subgroup of `G × ℂˣ` such that `H (r * g) = H g - log ‖c‖`
for `(r, c) ∈ D`. Suppose that every neighbourhood `W` of `1` has a `c` with `log ‖c‖ ≠ 0` such that
for every `x` some `b ∈ W` has `(x * b * x⁻¹, c) ∈ D`. Then `∫ e g * f (x * g) = 0` for every
bounded continuous `f` with `f (r * g) = f g` whenever `(r, 1) ∈ D`.

This is meant as a step toward Harish-Chandra's theorem that `K`-finite discrete series coefficients
are cusp forms; that theorem itself is not stated here. It applies to every minimal idempotent
kernel `e` with the hypotheses on `H`, `ℓ` and `D`, and shows that `e` integrates to zero against
bounded continuous invariant functions. -/
theorem integral_idempotentKernel_mul_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsHaarMeasure] {e : G → ℂ} (H ℓ : G → ℝ) (D : Subgroup (G × ℂˣ))
    (h_ker : IsIdempotentKernel e) (hℓ : Integrable fun g : G ↦ ‖e g‖ * ℓ g) (hH : Continuous H)
    (hH_lip : ∀ x g : G, |H (x * g) - H x| ≤ ℓ g)
    (hD_shift : ∀ z ∈ D, ∀ g : G, H (z.1 * g) = -Real.log ‖(z.2 : ℂ)‖ + H g)
    (hD_near : ∀ W ∈ nhds (1 : G), ∃ c : ℂˣ,
      Real.log ‖(c : ℂ)‖ ≠ 0 ∧ ∀ x : G, ∃ b ∈ W, (x * b * x⁻¹, c) ∈ D)
    (f : G →ᵇ ℂ) (hf : ∀ r : G, (r, 1) ∈ D → ∀ g : G, f (r * g) = f g) (x : G) :
    ∫ g : G, e g * f (x * g) = 0 := by
  -- Let `T φ y = ∫ g, e g * φ (y * g)` and let `V` be the space of `φ` fixed by `T` and invariant
  -- under the radical, the `r` with `(r, 1) ∈ D`. Then `V = 0`, and `T f ∈ V`.
  have he : Integrable e := h_ker.integrable
  obtain ⟨T, hT⟩ := exists_kernel_operator he
  let V : Submodule ℂ (G →ᵇ ℂ) :=
    T.eqLocus 1 ⊓ ⨅ (r) (_ : (r, 1) ∈ D), (compContinuousCLM _ _ (.mulLeft r)).eqLocus 1
  have hV (φ : G →ᵇ ℂ) : φ ∈ V ↔ T φ = φ ∧ ∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g := by
    simp [V, DFunLike.ext_iff]
  have hTV (φ : G →ᵇ ℂ) (hφ : ∀ r : G, (r, 1) ∈ D → ∀ g : G, φ (r * g) = φ g) : T φ ∈ V :=
    (hV _).2 ⟨kernel_operator_idempotent h_ker hT φ, fun r hr g ↦ by simp [hT, hφ r hr, mul_assoc]⟩
  have h_move : ContinuousAt (fun g : G ↦ DomMulAct.mk g⁻¹ • he.toL1) 1 := by fun_prop
  -- Choose a factor `z` with `log ‖z‖ ≠ 0`, and for each `y` an element `b y` with
  -- `(y * b y * y⁻¹, z) ∈ D` that moves `e` by less than `1 / 2` in `L¹`.
  obtain ⟨z, hz_log, h_conj⟩ := hD_near _ (h_move (Metric.ball_mem_nhds _ one_half_pos))
  choose b hb_move hb using h_conj
  have hb_dist (y : G) : ‖(he.sub (he.comp_mul_left (b y)⁻¹)).toL1‖ < 1 / 2 := by
    -- The action on `L¹` is translation by definition, hence `using!`.
    simpa [dist_eq_norm'] using! hb_move y
  have h_V_zero : ∀ ψ : V, ψ = 0 :=
    eq_zero_of_mem_fixed_invariant he hℓ hH hH_lip hD_shift hT hV hTV (hb 1) hz_log hb hb_dist
  have h_Tf : T f = 0 := congrArg Subtype.val (h_V_zero ⟨T f, hTV f hf⟩)
  simpa [← hT] using DFunLike.congr_fun h_Tf x

end New.DiscreteSeries

end KernelVanishing

/-! ## Dilations along an isotropic subspace meeting conjugates of balls about 1 -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.GlModule.IsCompactPrimitive _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series

This file collects the definitions behind the discrete series of `G = New.USign ε`. A Harish-Chandra
parameter `λ` is stored as the integer vector `l = 2λ`, and the root `e_i - e_j` is positive when
`l j < l i`. The file proves elementary identities for `ρ`, `λ + ρ` and `Λ = λ + ρ - 2ρ_c`, and for
the gap condition. It then sets up Borel matrices, weights and holomorphic functions of weight `u`
for the holomorphic discrete series.

## Main definitions and results

* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: `λ` is regular, each `λ i` lies in
  `(n - 1) / 2 + ℤ`, and entries of `λ` with opposite signs `ε` are far apart, at least by the gap.
* `New.paramAddRho`, `New.HCParam.lowestKType`, `New.HCParam.casimirValue`, `New.weylDimensionPoly`:
  `λ + ρ`, `λ + ρ - 2ρ_c`, `|λ|² - |ρ|²` and the product of the positive roots at `λ` divided by
  `∏_{i < n} i!`.
* `New.weightMinors`, `New.HCParam.flenstedJensen`, `New.HCParam.dsCoeff`: a product of principal
  minors (`New.principalMinor`), Flensted-Jensen's integral of such products over `K`, and the
  function `c_λ` that it defines.
* `New.HCParam.formalDegree`, `New.HCParam.dsKernel`: `deg_λ = (∫ |c_λ|²)⁻¹` for the measure
  `New.haarU`, and `e_λ = deg_λ * conj c_λ`.
* `New.IsPosFirstOrder`, `New.IsKDominant`, `New.HasHolGap`: the indices of sign `1` come first; a
  weight does not increase within a block; a weight jumps up by at least `γ` from the first block to
  the second.
* `New.IsHolOfWeight`: a function on a product of copies of the group extends analytically to the
  products `h * b`, `b` invertible triangular, transforming under `b` by the character of weight
  `u`; an optional second sign vector restricts `h` and `b` to block diagonal matrices.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U(J)` of the diagonal matrix
  `J = New.signMatrix ε` with entries `ε i`.
* `New.principalMinor`: the determinant of the square submatrix on the indices with a given
  property.
* `New.haarU`: a measure on `U(J)` obtained from Lebesgue measure by a Cayley chart; a Haar measure
  for a hermitian involution `J`.

## Relation to the literature

The definitions are part of three known results, each treated in another file:
* Flensted-Jensen's function as the coefficient of the lowest K-type of a discrete series, in
  `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`;
* the lowest K-type and the Casimir value determine a discrete series coefficient, in
  `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`;
* the highest coefficient of a holomorphic discrete series and its reproducing property, in
  `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`.
-/

noncomputable section

/-!
## Harish-Chandra parameters, discrete series coefficients, formal degrees

* `New.maxCompactU`, `New.haarK`: the subgroup `K = G ∩ U(n)` and its Haar measure of mass one.
-/

section DiscreteSeriesDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.Int _root_.Finset.Int _root_.ComplexConjugate _root_.Matrix.Norms.Operator

namespace New

/-! ### The Lie algebra and the exponential map -/

/-! ### Parameters and weights -/

/-! ### The compact subgroup -/

/-! ### Block diagonal parts, parameters and discrete series coefficients -/

export HCParam (kTypeNormSq HasGap lowestKType flenstedJensen dsCoeff formalDegree dsKernel)

end New

end DiscreteSeriesDefs

/-!
## Arithmetic of ρ, λ + ρ, Λ and the gap condition

Elementary facts about `ρ`, and, for a Harish-Chandra parameter `l = 2λ` with signs `ε i = ±1`
(`New.HCParam.HasGap`: distinct entries `≡ n - 1` mod 2, and `|l i - l j| ≥ 2h` whenever
`ε i ≠ ε j`), about `λ + ρ` and `Λ = New.HCParam.lowestKType l`.
-/

section RhoArithmetic

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h h' : ℕ}

/-- If l = 2λ is a parameter of gap h for the signs ε (distinct entries congruent to n − 1 mod 2,
those at indices with different signs at least 2h apart), then `l.compactForm`, the same vector
for the constant signs +1 (that is, for the compact group U(n)), is a parameter of gap h as
well. -/
theorem HCParam.HasGap.signs_one (hg : l.HasGap h) : l.compactForm.HasGap h :=
  { hg with gap := by simp }

end New

end RhoArithmetic

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator

variable {n Φ : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (o w : n → ℤ) (b : Matrix n n ℂ)
  [Fintype Φ] (u : Φ → n → ℤ)

/-- For signs ε, weight w and matrix b, the quotient m_{w+c}(b)/m_c(b) of products of
principal minors m = `New.weightMinors`, where c_i = 2∑|w_j| if ε_i = +1 and c_i = 0 otherwise. -/
def holMinors : ℂ :=
  letI c (i : n) := if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  weightMinors (fun i ↦ w i + c i) b / weightMinors c b

/-- For weights u_τ and a tuple h in U(diag ε)^Φ, the product over τ of the quotients of minors
`New.holMinors` of weight u_τ at h_τ. -/
def holMinorsPi (h : Φ → USign ε) : ℂ := ∏ τ : Φ, holMinors ε (u τ) (h τ)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# gl_n-modules, unitary representations of U(J) and a Casimir bound on K-highest vectors

This file treats representations of the unitary group `New.U J` (the matrices g with gᴴJg = J) and
modules over `gl n` (`New.GlModule`), where `E_ab` acts by `New.GlModule.E`. Signs `ε : n → ℤˣ` fix
the compact subgroup `K`. They split `gl n` into 𝔨, spanned by the `E_ab` with `ε_a = ε_b`, and 𝔭,
spanned by the others. An integer vector `l` (a `New.HCParam ε`, read as 2λ) orders the indices, and
`E_ab` raises when `l_b < l_a`. For a symmetric relation r on the indices, `New.twoRho l r` is the
sum of the roots e_a − e_b with r(a, b) that are positive for this order. `New.GlModule.casimirK` is
the sum of `E_ab E_ba` over the pairs with `ε_a = ε_b`. For the constant sign it is the full Casimir
operator of `gl n`. κ_λ = |λ|² − |ρ|² is `New.HCParam.casimirValue l`, where ρ in this formula is
the half sum of the positive roots.

## Main definitions and results

* `New.GlModule`: a module over the Lie algebra of complex matrices; `New.GlModule.E` is the action
  of an elementary matrix, `New.GlModule.casimir` and `New.GlModule.casimirK` are Casimir operators.
* `New.IsUnitaryRep`: a representation on a normed space that is strongly continuous, of polynomial
  growth, and preserves a positive definite hermitian form.
* `New.IsDerivedAction`, `New.GlModule.IsCoeffMap`: the module is the derivative of a
  representation, or of a family of linear maps indexed by the group, along `New.expU` (the matrix
  exponential).
* `New.IsUnitaryCasimirGe`: the inner product is invariant, ⟨E_ab v, w⟩ = ε_a ε_b ⟨v, E_ba w⟩, and
  the full Casimir operator is bounded below by κ_λ.
* `New.HCParam.IsKHighest.casimirK_eq_smul`: if `l.HasGap g`, the Casimir operator of 𝔨 acts on a
  K-highest vector by `New.HCParam.casimirKValue`.
* `New.HCParam.IsKHighest.sum_card_sq_add_mul_nonneg`: if `l.HasGap g`, the inner product is
  invariant and the full Casimir operator is bounded below by κ_λ, a nonzero K-highest vector of
  weight Λ + ν gives Σ_a (n² + ν_a(ν_a + l_a)) ≥ 0, that is, |ν|² + 2⟨ν, λ⟩ ≥ −n³.

## Relation to the literature

Lowest K-type and Casimir value are known to determine a discrete series coefficient, via analytic
vectors. See `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`.
-/

noncomputable section

/-!
## Modules over gl_n and unitary representations of unitary groups

* `New.HCParam.IsKHighest`, `New.HCParam.rootCone`: `K`-highest vectors and the cone of positive
  roots.
-/

section RepresentationDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Matrix.Norms.L2Operator

namespace New

variable {n : Type} [Fintype.{0} n] [DecidableEq n]
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
variable {J : Matrix n n ℂ} (A : ℕ) (π : U J →* X →L[ℂ] X)
variable {ε : n → ℤˣ} (l : HCParam ε) (ι : M →ₗ[ℂ] X) (ρ : GlModule n M)

/-- The gl_n-module ρ on M is the derivative of π along ι: d/dt π(exp tY)ιv at t = 0 equals
ι(ρ(Y)v) for Y in Lie U(J), v in M. -/
def IsDerivedAction : Prop :=
  ∀ (Y : unitaryLie J) (v : M), HasDerivAt (fun t : ℝ ↦ π (expU (t • Y)) (ι v)) (ι (ρ Y v)) 0

/-- The maps c(g) : M → X form a coefficient map for ρ: for Y in Lie U(J), the derivative of
t ↦ c(g exp tY)v is c(g exp tY)(ρ(Y)v). -/
def GlModule.IsCoeffMap (c : U J → M →ₗ[ℂ] X) : Prop :=
  ∀ (g : U J) (Y : unitaryLie J) (v : M) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ c (g * expU (s • Y)) v) (c (g * expU (t • Y)) (ρ Y v)) t

/-- For a relation r on indices, the endomorphism Σ E_ab E_ba of a gl_n-module, summed over the
pairs (a,b) with r(a,b). -/
def GlModule.casimir (r : n → n → Prop) [DecidableRel r] : End ℂ M :=
  ∑ a : n, ∑ b : n with r a b, ρ.E a b * ρ.E b a

variable (ε) in
/-- The Casimir operator of K: the endomorphism Σ E_ab E_ba of a gl_n-module, summed over the
index pairs with ε_a = ε_b. -/
abbrev GlModule.casimirK : End ℂ M := ρ.casimir fun a b ↦ ε a = ε b

end New

end RepresentationDefs

/-!
## Invariant inner products, twists and the filtration M_s

* `New.HCParam.casimirKValue`: the number |ν + ρ_c|² − |ρ_c|², with 2ρ_c given by `New.twoRho`.
-/

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {M H : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (ρ : GlModule n M) {ε : n → ℤˣ} (l ν : HCParam (n := n) ε) (x : M)

/-- The inner product of the gl_n-module H is invariant under 𝔲(diag ε), and the full Casimir
operator Ω = `ρ.casimirK 1` is bounded below by κ_λ = `l.casimirValue`, which is
|λ|² − |ρ|². -/
structure IsUnitaryCasimirGe (ρ : GlModule n H) : Prop where
  /-- Invariance: ⟨E_ab v, w⟩ = ε_a ε_b ⟨v, E_ba w⟩, so E_ab has the adjoint ε_a ε_b E_ba. -/
  inner_E_left (a b : n) (v w : H) :
    inner ℂ (ρ.E a b v) w = (ε a * ε b).val * inner ℂ v (ρ.E b a w)
  /-- The Casimir bound: κ_λ‖y‖² ≤ Re⟨y, Ωy⟩. -/
  casimirValue_mul_le (y : H) : l.casimirValue * ‖y‖ ^ 2 ≤ (inner ℂ y (ρ.casimirK 1 y)).re

/-- The integer |ν+ρ_c|² − |ρ_c|², where ρ_c is the half sum of the compact roots (ε_a = ε_b)
that are positive for the order of l. -/
def HCParam.casimirKValue : ℤ := ∑ a : n, ν a * (ν a + twoRho l (ε · = ε ·) a)

namespace GlModule

/-- The twist of a gl_n-module by an invertible matrix g: X acts as gXg⁻¹ does in the original
module. -/
def adTwist (g : GL n ℂ) : GlModule n M :=
  mk (ρ.ρ ∘ₗ LinearMap.mulLeftRight ℂ (g, ↑g⁻¹)) (by simp [← map_bracket, mul_assoc, map_sub])

/-- For a list of index pairs (a₁,b₁),…,(a_s,b_s), the endomorphism E_{a₁b₁}⋯E_{a_s b_s} of M,
the product taken in list order. -/
def word (w : List (n × n)) : Module.End ℂ M := (List.map ρ.E.uncurry w).prod

end GlModule

end New

/-!
## Commutation relations and Casimir operators on the filtration

* `New.GlModule.casimirK_one_adTwist`: the full Casimir operator is unchanged by the twist
  `New.GlModule.adTwist`.
-/

namespace New.GlModule

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.SetLike _root_.Module _root_.Matrix.Module

variable {n : Type} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {ρ : GlModule n M} {x y : M} {s : ℕ} {a b : n} {c : ℂ}

theorem apply_eq_sum (X : Matrix n n ℂ) : ρ X = ∑ a : n, ∑ b : n, X a b • ρ.E a b := by
  simp [← map_smul, ← map_sum, ← matrix_eq_sum_single]

omit [DecidableEq n] in
theorem apply_apply_eq_swap_add_bracket (X Y : Matrix n n ℂ) :
    ρ X (ρ Y x) = ρ Y (ρ X x) + ρ (X * Y - Y * X) x := by
  simp [map_bracket]

/-- The Casimir operator of gl_n is unchanged by twisting the module with an invertible matrix. -/
theorem casimirK_one_adTwist (g : GL n ℂ) : (ρ.adTwist g).casimirK 1 = ρ.casimirK 1 := by
  -- Expand each twisted `E a b` in the matrix units; the sums over `a` and `b` then contract
  -- entries of `g` against entries of `g⁻¹` to Kronecker deltas.
  have h_conj (a b : n) :
      (ρ.adTwist g).E a b = ∑ c : n, ∑ d : n, (g.val c a * g⁻¹.val b d) • ρ.E c d := by
    simp [adTwist, E, ρ.apply_eq_sum (_ * _), mul_apply, single, ite_and]
  have h_delta (c d e f : n) : ∑ a : n, ∑ b : n, g.val c a * g⁻¹.val b d * (g.val e b * g⁻¹.val a f)
      = (g.val * g⁻¹.val) c f * (g.val * g⁻¹.val) e d := by
    simp only [mul_apply, sum_mul_sum]
    ac_rfl
  calc (ρ.adTwist g).casimirK 1
    _ = ∑ a : n, ∑ b : n, ∑ c : n, ∑ e : n, ∑ d : n, ∑ f : n,
        (g.val c a * g⁻¹.val b d * (g.val e b * g⁻¹.val a f)) • (ρ.E c d * ρ.E e f) := by
      simp only [casimir, h_conj, sum_mul_sum, smul_mul_smul_comm, Pi.one_apply, filter_true]
    _ = ∑ c : n, ∑ e : n, ∑ d : n, ∑ f : n,
        ((g.val * g⁻¹.val) c f * (g.val * g⁻¹.val) e d) • (ρ.E c d * ρ.E e f) := by
      -- Move the sums over `a` and `b` inside the other four.
      iterate 4 refine sum_comm_cycle.trans (sum_congr rfl fun _ _ ↦ ?_)
      simp only [← sum_smul, h_delta]
    _ = ρ.casimirK 1 := by simp [casimir, one_apply]

/-! ### The filtration generated by a vector -/

end New.GlModule

/-!
## Casimir values on K-highest vectors and the bound for weights Λ + ν

The Casimir operators evaluated on K-highest vectors (`New.HCParam.IsKHighest`: E_aa x = ν_a x, and
E_ab x = 0 when ε_a = ε_b and l_b < l_a).
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.InnerProductSpace _root_.GRHReadable.New.GlModule

variable {n : Type} [Fintype n] [DecidableEq n]
  {H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {ν : n → ℤ} {g : ℕ} {l : HCParam ε} {ρ : GlModule n H} {σ : GlModule n M}

/-- For a gl_n-module σ, a symmetric relation r on the indices and an integer vector l with distinct
entries, the Casimir sum `σ.casimir r` = Σ_{r(a,b)} E_ab E_ba equals Σ_{r(a,a)} E_aa² + Σ_a (2ρ_r)_a
E_aa + 2 Σ_{r(a,b), l_a < l_b} E_ab E_ba. Here 2ρ_r = `twoRho l r` has a-th entry #{b : r(a,b),
l_b < l_a} − #{b : r(a,b), l_a < l_b}. -/
theorem GlModule.casimir_eq_diag_add_twoRho_add (σ : GlModule n M) {l : n → ℤ} (hl : l.Injective)
    (r : n → n → Prop) [DecidableRel r] (hr : Std.Symm r) :
    σ.casimir r =
      ∑ a : n with r a a, σ.E a a * σ.E a a + ∑ a : n, (twoRho l r a : ℂ) • σ.E a a +
        2 * σ.casimir fun a b : n ↦ r a b ∧ l a < l b := by
  -- Split the pairs into `a = b`, `l b < l a` and `l a < l b`. For `l b < l a` commute the two
  -- factors: the products give the third part again, and the commutators add up to 2ρ_r.
  have h_split : σ.casimir r =
      ∑ a : n with r a a, σ.E a a * σ.E a a + σ.casimir (fun a b : n ↦ r a b ∧ l b < l a) +
        σ.casimir fun a b : n ↦ r a b ∧ l a < l b := by
    have h_diag :
        ∑ a : n with r a a, σ.E a a * σ.E a a = σ.casimir fun a b ↦ r a b ∧ l a = l b := by
      simp [casimir, sum_filter, hl.eq_iff, and_comm (a := r _ _), ite_and]
    simp only [h_diag, casimir, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by grind
  have h_comm (a b : n) : σ.E a b * σ.E b a - σ.E b a * σ.E a b = σ.E a a - σ.E b b := by
    simp [← σ.map_bracket]
  have h_swap (f : n → n → Module.End ℂ M) : ∑ a : n, ∑ b : n with r a b ∧ l b < l a, f b a =
      ∑ a : n, ∑ b : n with r a b ∧ l a < l b, f a b :=
    sum_comm' fun a b ↦ by simp [comm_of r]
  have h_commuted : σ.casimir (fun a b : n ↦ r a b ∧ l b < l a) -
      σ.casimir (fun a b : n ↦ r a b ∧ l a < l b) = ∑ a : n, (twoRho l r a : ℂ) • σ.E a a :=
    calc _ = ∑ a : n, ∑ b : n with r a b ∧ l b < l a, (σ.E a a - σ.E b b) := by
          rw [casimir, casimir, ← h_swap fun a b ↦ σ.E a b * σ.E b a]
          simp only [← sum_sub_distrib, h_comm]
      _ = ∑ a : n, (twoRho l r a : ℂ) • σ.E a a := by
          simp only [sum_sub_distrib, h_swap fun a _ ↦ σ.E a a]
          simp [twoRho, sub_smul, Nat.cast_smul_eq_nsmul]
  rw [h_split, ← h_commuted, two_mul]
  abel

/-- If ρ satisfies `New.IsUnitaryCasimirGe` (only the invariance of the inner product is used),
⟨x, `ρ.casimir r` x⟩ is the sum of ε_a ε_b ‖E_ba x‖² over the pairs with r(a, b). -/
theorem IsUnitaryCasimirGe.inner_casimir {x : H} (h_unitary : IsUnitaryCasimirGe l ρ)
    (r : n → n → Prop) [DecidableRel r] : ⟪x, ρ.casimir r x⟫_ℂ =
      ∑ a : n, ∑ b : n with r a b, ((ε a * ε b).val * ‖ρ.E b a x‖ ^ 2 : ℝ) := by
  simp [casimir, ← inner_conj_symm x, sum_inner, h_unitary.inner_E_left]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Fock model of the Weil representation of U(ε) at a real place

For signs ε : ι → {±1}, this file builds the Fock model of the Weil representation of the unitary
group U(ε) = `New.USign` ε. The polynomial vectors v_P(x) = P(ζ(x)) exp(−|x|²/2), where ζ =
`New.Fock.holomorphicCoord` ε conjugates the positive coordinates, lie in the Fock space. Products
along splittings of the coordinates and over real places are compatible with polynomial vectors.

## Main definitions and results

* `New.Fock.realMultiplier`, `New.Fock.norm_realMultiplier_le`: the multiplier of the Weil
  representation, the conjugate of the negative minor, is bounded by ‖u‖^{|ι|}.
* `New.Fock.realAction`: the unitary group `U(ε)` acts on the datum in the sense of
  `New.Heisenberg.MultiplierAction`, with multiplier `New.Fock.realMultiplier` (the conjugate
  determinant of the negative block) and cocycle `1`.
* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the space, the Weil representation of U(ε), the Heisenberg action, the
  vacuum, the inner product.
* `New.Fock.polyVector`: the vector v_P(x) = P(ζ(x)) exp(−|x|²/2) of a polynomial P. It lies in the
  Fock space because derivatives of the Heisenberg action on the vacuum produce all polynomials.
* `New.Fock.polyVector_injective`: P ↦ v_P is injective.
* `New.Fock.piTensor`: the product of a family indexed by `T` (the real places), a vector on
  `T × ι`; it is compatible with polynomials and inner products.
* `New.Fock.blockU`, `New.Fock.realWeil_piTensor`: block diagonal unitary matrices act factor by
  factor.

Notions from other files:
* `New.Heisenberg`: A continuous function β on W × W, W a topological abelian group, with values of
  modulus one, multiplicative in each variable, and β(x,x) = 1.
* `New.Fock.normalizedVolume`: Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`.
* `New.principalMinor`: the determinant of the block of a square matrix on the indices that
  satisfy a condition.
* `New.Heisenberg.IsVacuum.modelSubmodule`: The complex subspace of integrable functions v on W
  satisfying the reproducing identity v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y) for every x, where β is the
  bicharacter, e the vacuum and μ the measure.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

/-!
## The real Heisenberg datum and creation and annihilation operators

* `New.Fock.realHeisenberg`, `New.Fock.realVac`: the bicharacter β(x,y) = exp(i Im y*εx) on ℂ^ι and
  the Gaussian exp(−|x|²/2).
* `New.Fock.posProj`, `New.Fock.holomorphicCoord`: the projection on the coordinates of sign +1, and
  the map that conjugates these coordinates.
* `New.Fock.raiseOp`, `New.Fock.lowerOp`, `New.Fock.glOp`: the operators A_a, B_b on polynomials
  (one multiplies by the variable, the other differentiates, according to the sign) and A_a B_b.
-/

/-!
## Positive and negative projections and the real multiplier

Matrix facts for the unitary group U(ε) = `New.USign` ε of the diagonal matrix of signs ε.
P₊ = `New.Fock.posProj` ε is the projection on the positive coordinates, and P₋ = 1 − P₊ the
projection on the negative coordinates.

* `New.Fock.signMatrix_eq_posProj_sub`: the matrix of signs is P₊ − P₋.
* `New.Fock.principalMinor_sign_eq_det`: the minor on the negative indices is det(P₊ + P₋u).
* `New.Fock.norm_realMultiplier_le`: the multiplier, the conjugate of that minor, is at most
  ‖u‖^{|ι|}.
-/

/-!
## The Gaussian vacuum

* `New.Fock.beta_mul_realVac`: the translated Gaussian is the reproducing kernel `exp (ζ(y)* ζ(x))`
  times two Gaussians, where `ζ = New.Fock.holomorphicCoord ε` conjugates the positive coordinates.
* `New.Fock.integral_exp_holomorphicCoord`: the reproducing formula for exponentials, a Gaussian
  integral.
* `New.Fock.isVacuum_realVac`: the Gaussian is a vacuum, by these two formulas.
-/

namespace New.Fock

/-!
## Unitary action on the real Heisenberg datum and sums of data

* `New.Fock.realCoordSum`: a splitting of the index set splits the datum and the Gaussian.
* `New.Fock.realAction`: the unitary group U(ε) acts on the datum, with multiplier
  `New.Fock.realMultiplier` and trivial cocycle; the cocycle identity is
  `New.Fock.realMultiplier_mul_integral_eq_one`, a Gaussian integral on ℂ^ι × ℂ^ι.
-/

/-!
## Fock space and polynomial vectors

* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the Fock space, the Weil representation of U(ε) and the Heisenberg action
  on it, the vacuum, the inner product.
* `New.Fock.polyVector`, `New.Fock.polyVector_injective`: the vector v_P of a polynomial P, and
  P ↦ v_P is injective.
* `New.Fock.hasDerivAt_realHeisenbergOp`: the derivative of t ↦ `New.Fock.realHeisenbergOp`(tv)v_P
  at 0 is v_Q, where Q is `New.Fock.heisenbergDeriv` ε v P.
-/

section FockSpace

open _root_.Complex _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int

/-! ### The Fock space and its operators -/

/-! ### Differentiating the Heisenberg action -/

/-! ### The polynomial vectors -/

end FockSpace

/-!
## Tensor products over coordinate splittings and real places

* `New.Fock.realBoxProd`: the product of two vectors along a splitting `ι₁ ⊕ ι₂ ≃ ι` of the
  coordinates; on polynomial vectors it multiplies the polynomials
  (`New.Fock.realBoxProd_polyVector`).
* `New.Fock.piTensor`: the product of a family of Fock vectors indexed by a finite type `T`, a
  vector on `T × ι`; `New.Fock.blockU` and `New.Fock.realWeil_piTensor`: block diagonal unitary
  matrices act on such products factor by factor.
-/

section FockTensor

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.GRHReadable.Function _root_.Function _root_.Fintype

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε}
  {ι₁ ι₂ T : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype T]
  [DecidableEq T] {ε₁ ε₂} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (u : T → USign ε)
  (v : T → fockSpace ε)

attribute [local simp] _root_.GRHReadable.New.Fock.pi_normalizedVolume
/-- The Weil representation of the block diagonal matrix `New.Fock.blockU` u acts on a product
`New.Fock.piTensor` v factor by factor: each v_τ is sent to `New.Fock.realWeil` (u_τ) v_τ. -/
lemma realWeil_piTensor :
    realWeil (blockU u) (piTensor v) = piTensor fun τ : T ↦ realWeil (u τ) (v τ) := by
  ext x
  -- Both sides are a multiplier times an integral over `T × ι → ℂ` (on the right by Fubini and
  -- `pi_normalizedVolume`).
  simp [realAction, weilRep, realMultiplier, integrated_apply_eq_integral, realVac, dotProduct,
    sum_prod_type, prod_mul_distrib, ← integral_fintype_prod_eq_prod, ← exp_sum, ← sum_div,
    integral_map_equiv]
  -- The block matrix acts on each block separately; with the curried coordinates written out,
  -- the integrands agree.
  simp [mulVec, blockDiagonal, realHeisenberg, diagonal, signMatrix, dotProduct, sum_prod_type,
    ← exp_sum, ← sum_div, MeasurableEquiv.curry_apply_eq]

end FockTensor

end New.Fock

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockDualPair
attribute [-instance] _root_.GRHReadable.New.Average.finite_largeWeightSubmodule _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fock space oscillator actions, joint harmonics and Fischer decomposition

This file treats polynomials in the variables of `T : New.FockDualPair`, indexed by rows `r : R` and
columns `c : C`. It defines the oscillator action `New.FockDualPair.oscRows` of `gl R` on the rows.
It also defines matched parameters and joint harmonics for the theta correspondence of
`U(ε) × U(ε')`, and proves that these notions are symmetric under `New.FockDualPair.swap`. A
Fischer-type analysis of orthogonal complements in bounded degree gives criteria for the Laplacians
to vanish.

## Main definitions and results

* `New.FockDualPair`, `New.FockDualPair.swap`: the data of the dual pair, and the data with
  `globalSign` negated and rows and columns exchanged.
* `New.FockDualPair.oscRows`: the action of `gl R` on the rows. The action of `gl C` on the columns
  is `oscRows` of `swap`, and its matrix units are given by `New.FockDualPair.swap_oscRows_E`.
* `New.FockDualPair.IsMatchedPair`, `New.IsMatch`: when the parameters `l = 2λ` and `l' = 2λ'`
  correspond.
* `New.FockDualPair.IsTermwiseHarmonic`, `New.IsJointHarmonic`: termwise harmonic polynomials, and
  joint harmonics that are highest for the lowest `K`-types `l.lowestKType` and `l'.lowestKType`.
  The signs `ε` and `ε'` are carried by the types of `l` and `l'`.
* `New.Fischer.fockLaplacian_eq_zero`, `New.Fischer.isLaplaceHarmonic_of_isKHighest`: criteria for
  the Laplacians `New.FockDualPair.fockLaplacian` to vanish.

Notions from other files:
* `New.HCParam.HasGap`: `l.HasGap h` says that the entries of `l = 2λ` are distinct and congruent to
  `n − 1` mod 2, where `n` is their number, and `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`. The second condition alone is `New.GlModule.IsCompactPrimitive`.
* `New.HCParam.lowestKType`: for a parameter `l = 2λ`, the integer vector `λ + ρ − 2ρ_c`, which is
  the highest weight of the lowest `K`-type.
* `New.fockPairing`: the bilinear form `⟨P, Q⟩ = P(∂)Q(0)` on polynomials, for which monomials are
  orthogonal and `⟨x^d, x^d⟩ = d!`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Theta.LocalCorrespondence` for sources.
-/

noncomputable section

namespace New

/-!
## Oscillator actions, matched parameters and joint harmonics

`New.Fock.glOp η a b` is `raiseOp η a * lowerOp η b`, and `New.Fock.raiseOp η a` and
`New.Fock.lowerOp η a` are `X a` and `∂ a` if `η a = 1`, and `-∂ a` and `X a` otherwise.
-/

/-!
## Swap symmetry, Laplacians and Fischer decomposition in Fock space

On polynomials `⟪P, Q⟫` is the Fischer inner product `fockPairing (conj P) Q`, for which `X i` is
adjoint to `∂_i`. For it, `New.Fischer.perpInDegree j G` is the orthogonal complement of `G` in
degree at most `j`.

* `New.Fischer.oscRows_E_eq_polarisation_sub`: the compact matrix units, expressed by polarisations
  and the vacuum weight `New.FockDualPair.vacuumWeight`.
-/

section FischerDecomposition

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.GRHReadable.New.Fock _root_.Submodule _root_.Int _root_.Finset.Int _root_.Complex _root_.ComplexOrder _root_.Pi _root_.Finset.Pi

section

variable {R C : Type} {ι : Type _} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {T : FockDualPair (R := R) (C := C) ε ε' ι}

variable [DecidableEq R] [DecidableEq C]

namespace Fischer

/-! ### Degree filtration and vanishing of the Laplacians -/

/-- For an integer `j`, the space of complex polynomials of total degree at most `j` in variables
indexed by `ι`. -/
def polyDegreeLE (j : ℤ) : Submodule ℂ (MvPolynomial ι ℂ) :=
  restrictSupport ℂ {d : ι →₀ ℕ | d.degree ≤ j}

variable [Fintype ι] in
instance instFiniteComplexSubtypeMvPolynomialMemSubmodulePolyDegreeLE {j : ℤ} : Module.Finite ℂ (polyDegreeLE (ι := ι) j) :=
  finiteDimensional_of_le (S₂ := restrictTotalDegree ι ℂ j.toNat)
    (restrictSupport_mono ℂ fun _ ↦ toNat_le_toNat)

/-- Multiplication by a variable raises the bound on the degree by one. -/
theorem X_mul_mem_polyDegreeLE {c : ι} {k m : ℤ} {Q : MvPolynomial ι ℂ} (hQ : Q ∈ polyDegreeLE k)
    (h_le : k + 1 ≤ m) : X c * Q ∈ polyDegreeLE m := by
  simp_all [polyDegreeLE, mem_restrictSupport_iff, Set.subset_def]
  grind [Finsupp.degree_single]

/-- A partial derivative lowers the bound on the degree by one. -/
theorem pderiv_mem_polyDegreeLE {c : ι} {k m : ℤ} {Q : MvPolynomial ι ℂ} (hQ : Q ∈ polyDegreeLE k)
    (h_le : k - 1 ≤ m) : _root_.MvPolynomial.pderiv c Q ∈ polyDegreeLE m := by
  simp_all [polyDegreeLE, mem_restrictSupport_iff, Set.subset_def, coeff_pderiv]
  grind [Finsupp.degree_single]

/-- If `P` has degree at most `j`, then `glOp η a b P` has degree at most every `i` with
`j + η a ≤ i + η b`. -/
theorem glOp_mem_polyDegreeLE {a : ι} {η : ι → ℤˣ} {i j : ℤ} {b : ι} {P : MvPolynomial ι ℂ}
    (hP : P ∈ polyDegreeLE j) (h_deg : j + η a ≤ i + η b) : glOp η a b P ∈ polyDegreeLE i := by
  -- `raiseOp η c` changes the degree by `η c` and `lowerOp η c` by `-η c`.
  have h_lower : lowerOp η b P ∈ polyDegreeLE (j - η b) := by
    obtain hb | hb := units_eq_one_or (η b) <;>
      simp [lowerOp, hb, pderiv_mem_polyDegreeLE hP, X_mul_mem_polyDegreeLE hP]
  obtain ha | ha := units_eq_one_or (η a) <;> simp only [ha, Units.val_one, Units.val_neg] at h_deg
  · simpa [glOp, raiseOp, ha] using X_mul_mem_polyDegreeLE (c := a) (m := i) h_lower (by lia)
  · simpa [glOp, raiseOp, ha] using pderiv_mem_polyDegreeLE (c := a) (m := i) h_lower (by lia)

/-- The polynomials of degree at most `j` that are orthogonal, for the Fischer inner product, to
all elements of `G` of degree at most `j`. -/
abbrev perpInDegree (j : ℤ) (G : Submodule ℂ (MvPolynomial ι ℂ)) : Submodule ℂ (MvPolynomial ι ℂ) :=
  (polyDegreeLE (ι := ι) j ⊓ G)ᗮ ⊓ polyDegreeLE j

/-- A polynomial of degree at most `j` that lies in `N` and is orthogonal to the elements of `N` of
degree at most `j` is zero. -/
theorem eq_zero_of_mem_perpInDegree {N : Submodule ℂ (MvPolynomial ι ℂ)} {j : ℤ}
    {P : MvPolynomial ι ℂ} (hP : P ∈ perpInDegree j N) (hN : P ∈ N) : P = 0 := by
  exact inner_self_eq_zero.1 (hP.1 P ⟨hP.2, hN⟩)

end Fischer

end

end FischerDecomposition

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatricesNearIdentity
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matrices near the identity: Jacobi's formula and norm estimates

This file collects known facts on complex matrices near the identity.
It proves Jacobi's formula for the derivative of the determinant at the identity and
`det (exp M) = exp (tr M)`.
Estimates in the Hilbert–Schmidt norm, which is the norm of all matrices in this file, control the
inverse and the logarithm of `1 + X` and the exponential of `X`.
The logarithm of an element of `USign ε` near `1` lies in the Lie algebra.
A matrix at distance less than `1` from the identity is accretive.

## Main definitions and results

* `New.hasDerivAt_det_of_eq_one`: along a differentiable curve of complex matrices through the
  identity, the derivative of the determinant there is the trace of the velocity.
* `New.DiscreteSeries.logOneAdd` and `exp_logOneAdd`: the logarithm of `1 + X` for `‖X‖ ≤ 1 / 2`.

Notions from other files:
* `signMatrix ε` is the diagonal matrix with entries `ε i = ±1`, and `USign ε` is its unitary group.
* `unitaryLie J` is the space of matrices `X` with `Xᴴ * J + J * X = 0`.
* `entryMask r X` keeps the entries `(i, j)` of `X` with `r i j` and replaces the others by `0`.
* A matrix `A` is accretive (`A.IsAccretive`) if `A + Aᴴ` is positive definite.
-/

noncomputable section

/-! ## Jacobi's formula for the derivative of the determinant -/

/-- Jacobi's formula at the identity: if `γ s = 1` and `γ` has derivative `Y` at `s`, then
`det ∘ γ` has derivative `Y.trace` at `s`. -/
lemma New.hasDerivAt_det_of_eq_one {n : Type*} [Fintype n] [DecidableEq n] {γ : ℝ → Matrix n n ℂ}
    {Y : Matrix n n ℂ} {s : ℝ} (hγ_one : γ s = 1) (hγ_deriv : HasDerivAt γ Y s) :
    HasDerivAt (fun t : ℝ ↦ (γ t).det) Y.trace s := by
  -- The determinant is a continuous multilinear function `D` of the rows.
  let D : ContinuousMultilinearMap ℝ (fun _ : n ↦ n → ℂ) ℂ :=
    ⟨(Matrix.detRowAlternating (n := n) (R := ℂ)).toMultilinearMap.restrictScalars ℝ,
      continuous_id.matrix_det⟩
  refine ((D.hasFDerivAt _).comp_hasDerivAt s hγ_deriv).congr_deriv ?_
  -- Its derivative at `1` replaces one row of `1` at a time by that row of `Y`; this gives `Y i i`.
  calc D.linearDeriv (γ s) Y = ∑ i, ((γ s).updateRow i (Y i)).det := sum_apply ..
    _ = Y.trace := by simp [hγ_one, ← Matrix.cramer_transpose_apply, Matrix.trace]

/-!
## Matrices near the identity in the Hilbert–Schmidt norm

The main results are the bound `‖tr (X Y)‖ ≤ ‖X‖ ‖Y‖`, invariance under unitary left factors, the
inverse of `1 + X` for small `X`, the formula `det (exp M) = exp (tr M)`, and the logarithm of
`1 + X`, written as the integral of `(1 + s X)⁻¹ X` over `[0, 1]`. The logarithm of an element of
`USign ε` near `1` lies in the Lie algebra, and a matrix at distance less than `1` from the identity
is accretive.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.LatticeCovolumes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasurableEquiv end GRHReadable.MeasurableEquiv
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattice indices, primitive matrices, Jacobi's identity and covolumes of fundamental domains

The first part is lattice algebra over an adelic pair `R ⊆ A` (`New.IsAdelic`; among its conditions,
`R` is open and compact in `A`), modelled on `New.Ô` inside the finite adeles. The file proves
results on indices and determinants under integral base change. For a CM field `E`, it then gives
tools for computing, coordinate by coordinate, the covolume of an arithmetic subgroup of a unipotent
group.

## Main definitions and results

* `New.genIndex_det_conj_of_isIntMatrix`: the size of a determinant does not change under an
  integral base change with integral inverse.
* `New.exists_isPrimitiveMatrix_mul_fromBlocks`, `New.exists_preimageLattice_eq_colLattice`: a left
  invertible matrix becomes primitive after multiplication by an invertible (block triangular)
  matrix.
* `New.exists_mulVec_eq_of_orthogonal`: for `J` hermitian and invertible, if the left invertible `F`
  and `n` have orthogonal columns, as many in all as `J` has rows, the orthogonal complement of `n`
  lies in the span of `F`.
* `New.genIndex_det_orthogonal_mul_submoduleIndex_sq`: Jacobi's identity between a lattice and its
  orthogonal complement; `New.Filling.jacobi_perp_discriminant` joins it with the previous result.
* `New.exists_fundamental_domain_classLattice`: the covolume of a lattice in `(E ⊗ ℝ)ⁿ` cut out by a
  finite adelic matrix and rescaled at the infinite places.
* `New.Filling.existsUnique_mul_mem_box`: suppose a group `Γ` shifts the coordinates of `G` in a
  triangular way by additive submonoids. Then the box over strict fundamental domains of these
  submonoids meets each coset `xΓ` exactly once.
* `New.Filling.exists_fundamental_domain_im_skew`: the covolume of the group
  `New.Filling.imSkewLattice` of rescaled purely imaginary integers of `E`, if `E` contains a
  primitive 5040th root of unity.

Notions from other files:
* `New.genIndex`: on units the inverse of the factor by which multiplication scales Haar measure,
  and `0` elsewhere; `New.submoduleIndex M M'`: the index of `M ∩ M'` in `M'`, as additive groups
  (`0` if infinite).
* `New.IsPrimitiveMatrix`: a matrix with entries in `R` and a left inverse with entries in `R`.
* `New.colLattice`: the `R`-module spanned by the columns of `M`; `New.preimageLattice`: the
  `R`-module of vectors `v` over `A` such that `M v` has entries in `R`.
* `New.Variety.classLattice g S Q`: the image, under the CM embedding followed by the linear map
  `Q`, of the group of `y` in `Eⁿ` such that the class of `g⁻¹ y` in `(𝔸_f/Ô)ⁿ` lies in `S`.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` and `New.Spanning.RemainingTerms.SiegelLemma` for sources.
-/

namespace New

/-! ## Indices, primitive matrices and Jacobi's identity -/

/-! ## The quotient of a unimodular lattice by an isotropic sublattice -/

/-!
## Covolumes of scaled lattices and boxes of fundamental domains

Fundamental domains are strict: every point has exactly one translate in `F`.
-/

section FundamentalDomains

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Variety _root_.ZSpan _root_.GRHReadable.MeasurableEquiv _root_.MeasurableEquiv _root_.MeasureTheory.MeasurableEquiv _root_.NumberField.mixedEmbedding

variable {E n : Type _} [Field E] [CMType E] [Fintype n]

/-- Let `c` be injective coordinates on a group `G`, with values in additive groups `V i` and
graded by `deg`, and let `F i` be strict fundamental domains of submonoids `L i` of `V i`. Let `Γ`
be a subgroup that acts on the coordinates from the right in a triangular way: every point of `L i`
is coordinate `i` of some `γ ∈ Γ` whose other coordinates of degree `≤ deg i` are those of `1`
(`h_onto`); if the coordinates of `γ ∈ Γ` of degree `< deg i` are those of `1`, then `c γ i ∈ L i`
(`h_mem`) and right multiplication by `γ` adds `c γ i` on the left to coordinate `i` (`h_transl`).
Then for every `x` exactly one `γ ∈ Γ` has `c (x γ)` in the box over the `F i`. -/
lemma Filling.existsUnique_mul_mem_box {G ι : Type*} [Group G] [Fintype ι] {V : ι → Type*}
    [∀ i : ι, AddGroup (V i)] (deg : ι → ℕ) (c : G → ∀ i : ι, V i) (h_inj : c.Injective)
    (Γ : Subgroup G) (L : ∀ i : ι, AddSubmonoid (V i)) (F : ∀ i : ι, Set (V i))
    (hF : ∀ (i : ι) (v : V i), ∃! l : L i, l.val + v ∈ F i)
    (h_onto : ∀ i : ι, ∀ l ∈ L i, ∃ γ : Γ, c γ i = l ∧ ∀ j ≠ i, deg j ≤ deg i → c γ j = c 1 j)
    (h_mem : ∀ (γ : Γ) (i : ι), (∀ j : ι, deg j < deg i → c γ j = c 1 j) → c γ i ∈ L i)
    (h_transl : ∀ (γ : Γ) (i : ι),
      (∀ j : ι, deg j < deg i → c γ j = c 1 j) → ∀ x : G, c (x * γ) i = c γ i + c x i)
    (x : G) :
    ∃! γ : Γ, c (x * γ) ∈ Set.univ.pi F := by
  classical
  have h_one (i : ι) : c 1 i = 0 := by simpa using h_transl 1 i (fun _ _ ↦ rfl) 1
  -- Existence: move the coordinates into their domains in the order of increasing degree.
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ, ∀ i ∈ univ, c (x * γ) i ∈ F i := by
    refine univ.induction_on_max_value deg (by simp) fun a s ha h_max ⟨γ, hγ⟩ ↦ ?_
    obtain ⟨l, hl⟩ := (hF a (c (x * γ) a)).exists
    obtain ⟨δ, hδ, hδ_zero⟩ := h_onto a l l.property
    refine ⟨γ * δ, fun i hi ↦ ?_⟩
    -- `δ` shifts coordinate `a` by `l` and leaves the coordinates treated before unchanged
    have h_deg : deg i ≤ deg a := by grind
    have h_low (j : ι) (hj : deg j < deg i) : c δ j = c 1 j :=
      hδ_zero j (ne_of_apply_ne deg (hj.trans_le h_deg).ne) (hj.trans_le h_deg).le
    have h_shift : c (x * γ * δ) i = c δ i + c (x * γ) i := h_transl δ i h_low (x * γ)
    rw [Subgroup.coe_mul, ← mul_assoc, h_shift]
    obtain rfl | hi_s := mem_insert.1 hi
    · rwa [hδ]
    · rw [hδ_zero i (ne_of_mem_of_not_mem hi_s ha) (h_max i hi_s), h_one, zero_add]
      exact hγ i hi_s
  refine ⟨γ, by simpa using hγ, fun γ' hγ' ↦ ?_⟩
  -- Uniqueness: if `x * γ` and `x * γ * δ` are both in the box, the coordinates of `δ` vanish, by
  -- induction on the degree.
  obtain ⟨δ, rfl⟩ := mul_left_surjective γ γ'
  have h_coord (i : ι) : c δ i = c 1 i := by
    induction i using (measure deg).wf.induction with | _ i ih => ?_
    have h_box : c δ i + c (x * γ) i ∈ F i := by
      simpa [← h_transl δ i ih (x * γ), mul_assoc] using hγ' i
    have h_zero : (⟨c δ i, h_mem δ i ih⟩ : L i) = 0 :=
      (hF i (c (x * γ) i)).unique h_box (by simpa using hγ i)
    simpa [h_one] using h_zero
  simpa using h_inj (funext h_coord)

end FundamentalDomains

/-! ## Lattices with an integral Gram matrix -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.LiftingGreenCharacters
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Shintani lifting of Green's characters along extensions of prime degree

For an extension `k'/k` of finite fields of prime degree, the file shows that Green's characters of
`GL_m` lift from `k` to `k'` by true characters. `New.Hall k` is the ring of complex functions on
similarity classes of square matrices over `k` of all sizes, with parabolic induction as product,
and μ is the inverse of the constant function 1 in it. For a label `c` (monic, squarefree,
`c(0) ≠ 0`), `New.labelChar T c` is the product Ξ_c of Green's functions `New.greenTau T P` over the
irreducible factors `P` of `c`. `thetaChar T q x` is a character of `K` attached to `x` and a field
size `q`; for `x` in `k`, `thetaChar T |k| x` at the norm from `k'` is `thetaChar T |k'| x`.
`New.Lift Z F F'` says that in each rank `m` one `Z`-combination of characters of
`GL_m(k') ⋊ Gal(k'/k)` restricts to `F'` on `GL_m(k')` and is `F` of the norm on the cosets of the
`σ` with fixed field `k` (`New.DescendsTo Φ F` for `F` over `k`; for `F'` over `k'`,
`DescendsTo Φ F'` means `Φ ∘ inl = F'.evalGL`).

## Main definitions and results

* `New.sum_evalGL_prod_eq_zero_iff`: the element `∑ conj (χ g) g` of a parabolically induced
  character `χ` kills a vector `v` if and only if the corresponding sum over the block upper
  triangular matrices kills all translates of `v`.
* `New.exists_isChar_descendsTo_labelChar`: let `P` be irreducible of degree `r = [L : k]`, a label
  (`IsLabel r P`), with a root `x`. Then one character of `GL_r(k') ⋊ Gal(k'/k)` descends both to
  the cuspidal function of `θ_x` times `μ` and to `(-1) ^ r Ξ_P μ` over `k'`. This is used to lift
  `Ξ_P` from `k` to `k'`.
* `New.lift_detChar`: the lift of `χ ∘ det`.
* `New.DescendsTo.card_mul_classInner`: the inner product of two lifts in terms of the inner
  products over `k'` and over `k`.
* `New.shintani_lift_labelChar`: the lift by true characters for any label (`New.IsLabel`: monic,
  squarefree, non-zero constant term).

Notions from other files:
* `New.Hall.evalGL`: for `F : Hall k` and `g : GL n k`, the value of `F` at the similarity class of
  the endomorphism of `n → k` given by `g`.
* `New.blockHom b a`: the homomorphism sending a block upper triangular invertible matrix (for the
  level function `b`) to its diagonal block of level `a`.
* `New.classInner f h`: the inner product of complex functions on a finite set, the average of
  `conj (f g) * h g`; `New.Hall.rankInner n F H` is the same over `GL_n(k)` for functions on
  classes, `F.mulMoebius` is `F` times `μ`, and `New.finMean f` is the average of `f` over a finite
  type.

## Relation to the literature

Known result: Shintani lifting of characters of GL_n(F_q) to an extension field, with the lift
identified for Green's characters. Here the degree is prime, and only Green's characters with
squarefree labels and characters of the determinant are treated. For these, one character of the
semidirect product with the Galois group is the lifted character on GL_n(k'), and on the cosets of
the σ with fixed field k it is the original character at the norm; no bijection of characters is
given. Source: T. Shintani, J. Math. Soc. Japan 28 (1976) 396-414; A. Silberger and E.-W. Zink, J.
Algebra 319 (2008) 4147-4176, Thm 5.1; for tensor induction, Gluck-Isaacs, Illinois J. Math. 27
(1983).

See also `Lib.LocalGL.Green.TauFunctions`.
-/

/-!
## Frobenius reciprocity for parabolically induced characters

A criterion for the element `∑ conj (χ g) g` of a parabolically induced character `χ` to kill a
vector, in terms of the sum over the block upper triangular matrices.
-/

namespace New

open _root_.MonoidAlgebra _root_.Representation _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix

attribute [local instance low] Fintype.ofFinite

variable {k n V ι : Type*} [Field k] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]

@[simp]
lemma evalGL_detChar (χ : MulChar k ℂ) (g : GL n k) : (detChar χ).evalGL g = χ g.val.det := by
  simp [Hall.evalGL, detChar, det_eq_sign_charpoly_coeff]

end New

/-! ## A Galois-twisted character descending to Green's functions -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.PolynomialVectors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Polynomial vectors in Fock space: inner product, density and Weil derivative

The polynomial vectors v_P = `New.Fock.polyVector` ε P lie in the Fock space `New.Fock.fockSpace`
with signs ε. On this space U(ε) acts by the Weil representation ω₀ = `New.Fock.realWeil`.

## Main definitions and results

* `New.Fock.fockMatrixCoeff_raiseOp`, `New.Fock.fockMatrixCoeff_lowerOp`: how the operators
  `New.Fock.raiseOp`, `New.Fock.lowerOp` (multiplication by X_a or differentiation, according to
  the sign ε_a) move across ω₀(u) in a matrix coefficient `New.Fock.fockMatrixCoeff`.
* `New.Fock.fockInner_X_mul`, `New.Fock.fockInner_polyVector`: X_i is adjoint to ∂_i, so ⟨v_P, v_Q⟩
  is the Fischer pairing (P̄(∂)Q)(0). For monomials see `New.Fock.fockInner_polyVector_monomial`.
* `New.Fock.denseRange_polyVector`: the vectors v_P are dense.
* `New.Fock.hasDerivAt_realWeil`: along a curve in U(ε) through 1 with velocity Y, ω₀ has derivative
  v_Q on v_P, where Q = `New.Fock.weilDeriv` ε Y P.

The action of block diagonal isometries on the v_P by substitution is
`New.Fock.realWeil_polyVector_of_mem_blockDiagAlg` in `Lib.Weil.DualPair.WeilAction`.

Notions from other files:
* `New.Fock.vacVector`: The Gaussian exp(−|x|²/2) regarded as an element of the Fock space.
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε).

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

open _root_.MvPolynomial in
/-- A sesquilinear form B on complex polynomials vanishes if B(1, 1) = 0 and multiplication by each
variable X_j on either side moves to the derivative ∂_j on the other side:
B(Q, P X_j) = B(∂_j Q, P) and B(Q X_j, P) = B(Q, ∂_j P). -/
lemma MvPolynomial.sesqForm_apply_eq_zero_of_mul_X_eq_pderiv {σ : Type*}
    (B : MvPolynomial σ ℂ →ₗ⋆[ℂ] MvPolynomial σ ℂ →ₗ[ℂ] ℂ) (h_one : B 1 1 = 0)
    (h_right : ∀ (j : σ) (P Q : MvPolynomial σ ℂ),
      B Q (P * MvPolynomial.X j) = B (MvPolynomial.pderiv j Q) P)
    (h_left : ∀ (j : σ) (P Q : MvPolynomial σ ℂ),
      B (Q * MvPolynomial.X j) P = B Q (MvPolynomial.pderiv j P))
    (Q P : MvPolynomial σ ℂ) :
    B Q P = 0 := by
  -- First `B Q 1 = 0` by induction on `Q`; then induction on `P`.
  have h_left_one (Q : MvPolynomial σ ℂ) : B Q 1 = 0 := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.C_eq_smul_one, h_one]
    | add Q R hQ hR => simp [hQ, hR]
    | mul_X Q j _ => simp [h_left]
  induction P using MvPolynomial.induction_on generalizing Q with
  | C a => simp [MvPolynomial.C_eq_smul_one, h_left_one]
  | add P R hP hR => simp [hP, hR]
  | mul_X P j ih => simp [h_right, ih]

namespace New.Fock

/-! ## The inner product of polynomial vectors and their density -/

/-!
## The derivative of the real Weil representation on polynomial vectors

`New.Fock.hasDerivAt_realWeil`: along a curve in U(ε) through 1 with velocity Y, ω₀ acts on v_P with
derivative v_Q, where Q = ∑ Y_ab A_a B_b P (`New.Fock.weilDeriv`). The two sides are compared
through their inner products with the dense family of the v_R, using
`New.Fock.fockMatrixCoeff_raiseOp` and `New.Fock.fockMatrixCoeff_lowerOp`.
-/

section FockDerivative

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Int _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {ε : ι → ℤˣ}

/-- For a curve γ in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, the determinant
det(P₊ + P₋γ(t)) has derivative tr(P₋Y) at 0. Here P₊ = `New.Fock.posProj` ε is the projection
on the coordinates of sign 1 and P₋ = 1 − P₊; the determinant is the minor of γ(t) on the
coordinates of sign −1 (`New.Fock.principalMinor_sign_eq_det`). -/
lemma hasDerivAt_det_posProj_add_mul [DecidableEq ι] {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) :
    HasDerivAt (fun t : ℝ ↦ (posProj ε + (1 - posProj ε) * ((γ t : GL ι ℂ) : Matrix ι ι ℂ)).det)
      ((1 - posProj ε) * Y).trace 0 :=
  hasDerivAt_det_of_eq_one (by simp [hγ_zero]) ((hγ.const_mul _).const_add (posProj ε))

/-- For a curve γ in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, the matrix Y is
skew-adjoint for the signs: conj(Y_ji) ε_j = −ε_i Y_ij for all indices i, j. -/
lemma star_mul_sign_eq_neg_sign_mul_of_hasDerivAt [DecidableEq ι]
    {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) (i j : ι) :
    star (Y j i) * ε j = -(ε i * Y i j) := by
  -- Differentiate the equation γ(t)* J γ(t) = J of the unitary group, J = diag(ε), at 0.
  have form_const :
      HasDerivAt (fun t : ℝ ↦ star ((γ t : GL ι ℂ) : Matrix ι ι ℂ) * signMatrix ε *
        ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) (0 : Matrix ι ι ℂ) 0 :=
    (hasDerivAt_const 0 (signMatrix ε)).congr_of_eventuallyEq (.of_forall fun t ↦ (γ t).prop)
  have sum_zero :
      star Y * signMatrix ε * ((γ 0 : GL ι ℂ) : Matrix ι ι ℂ) +
        star ((γ 0 : GL ι ℂ) : Matrix ι ι ℂ) * signMatrix ε * Y = 0 :=
    ((hγ.star.mul_const _).mul hγ).unique form_const
  simpa [hγ_zero, signMatrix, add_eq_zero_iff_eq_neg] using congrFun (congrFun sum_zero i) j

/-- For a curve γ in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, and a polynomial P,
the curve t ↦ `New.Fock.realWeil`(γ(t))v_P in the Fock space is differentiable at 0. -/
lemma differentiableAt_realWeil_polyVector [DecidableEq ι] {γ : ℝ → USign ε}
    {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ realWeil (γ t) (polyVector ε P)) 0 := by
  -- By `weilRep_eq_integral`, ω₀(γ(t))v_P = conj(det(P₊ + P₋γ(t))) • I(γ(t)⁻¹, (γ(t)⁻¹)*), where
  -- P₊ = `posProj ε`, P₋ = 1 − P₊ and I(a, b) is the integral in `integral` below. Its integrand
  -- is holomorphic in `(a, b)`, so I is differentiable at `a₀` by
  -- `differentiableAt_integral_smul_realHeisenbergOp`; the determinant is differentiable by
  -- `hasDerivAt_det_posProj_add_mul`.
  have inv : DifferentiableAt ℝ (fun t : ℝ ↦ Ring.inverse ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) 0 :=
    hγ.differentiableAt.inverse (by simp)
  let f : Matrix ι ι ℂ × Matrix ι ι ℂ → ℂ × (ι → ℂ) → (ι → ℂ) × ℂ := fun (a, b) (_, y) ↦
    (a *ᵥ y + posProj ε *ᵥ (star y ᵥ* b - a *ᵥ y), -(star y ᵥ* b ⬝ᵥ a *ᵥ y) / 2)
  let g₀ : Matrix ι ι ℂ := Ring.inverse ((γ 0 : GL ι ℂ) : Matrix ι ι ℂ)
  let a₀ : Matrix ι ι ℂ × Matrix ι ι ℂ := (g₀, star g₀)
  have f_diff (x : ℂ × (ι → ℂ)) : Differentiable ℂ (f · x) := by
    fun_prop [mulVec, vecMul, dotProduct]
  have f_cont : Continuous f.uncurry := by fun_prop [mulVec, vecMul, dotProduct]
  have f_at_a₀ (y : ℂ × (ι → ℂ)) : f a₀ y =
    (holomorphicCoord ε y.snd, -(star y.snd ⬝ᵥ y.snd) / 2) := by
    simp [f, a₀, g₀, hγ_zero, holomorphicCoord]
  have f_hom (z : Matrix ι ι ℂ × Matrix ι ι ℂ) (r : ℝ) (y : ℂ × (ι → ℂ)) :
      f z (r • y) = (r • (f z y).fst, r ^ 2 • (f z y).snd) := by
    simp [f, star_trivial, smul_vecMul, field, ← smul_sub, mulVec_smul]
  have integral : DifferentiableAt ℂ (fun z : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
        ∫ x : ι → ℂ, (eval (f z (1, x)).fst P * Complex.exp (f z (1, x)).snd) •
          realHeisenbergOp x (vacVector : fockSpace ε) ∂normalizedVolume ι)
      a₀ := differentiableAt_integral_smul_realHeisenbergOp ε P f f_diff f_cont f_at_a₀ f_hom
  -- (`using!`: after `simp` the two sides differ only in the instance paths of the module
  -- structures, which plain `simpa` does not unfold.)
  simpa [f, star_mulVec, weilRep_eq_integral, ← principalMinor_sign_eq_det, holomorphicCoord,
    realVac] using!
    (hasDerivAt_det_posProj_add_mul hγ_zero hγ).differentiableAt.star.smul
      ((integral.restrictScalars ℝ).comp 0 (inv.prodMk inv.star))

/-- The polynomial vector of A_a B_b 1 = `New.Fock.glOp` ε a b 1 (A_a = X_a or −∂_a, B_b = ∂_b or
X_b by the signs) takes at 0 the value −1 if a = b has sign −1, and 0 otherwise: minus the (b, a)
entry of 1 − `New.Fock.posProj` ε. -/
lemma valueAt_zero_polyVector_glOp_one [DecidableEq ι] (a b : ι) :
    valueAt 0 (polyVector ε (glOp ε a b 1)) = -(1 - posProj ε) b a := by
  aesop (add simp [glOp, raiseOp, lowerOp, realVac, posProj, one_apply, diagonal])

end FockDerivative

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.OscillatorPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harmonic matrix coefficients of the Weil representation and oscillator pairs on matrices

Let ω₀ = `New.Fock.realWeil` be the Weil representation of U(ε) on the Fock space. Let u be block
diagonal with respect to labels d, and let P, Q be harmonic: ∂_i∂_j kills them whenever d_i = d_j
and ε_i ≠ ε_j. Then the coefficient ⟨v_Q, ω₀(u) v_P⟩ is an inner product after a linear
substitution, divided by the determinant of the negative block of u. The dual pair U(ε) × U(ε′) acts
on the Fock space of R × C matrices, and the pulled-back, det-twisted Weil representations of the
two factors form an oscillator pair.

## Main definitions and results

* `New.Fock.complexLinearPart`: the matrix formed from the positive block of u and the conjugate of
  its negative block; it is invertible.
* `New.Fock.fockMatrixCoeff_eq_fockInner`: the coefficient is an inner product after a linear
  substitution (`New.linSubst`), divided by the determinant of the negative block of u.
* `New.Fock.detTwist`: the Weil representation `New.Fock.realWeil` pulled back along a homomorphism
  f and twisted by det^γ; `New.Fock.isUnitaryRep_detTwist`, `New.Fock.isDerivedAction_detTwist`,
  `New.Fock.fockInner_detTwist_pos` give unitarity with polynomial growth of the operator norm
  (`New.IsUnitaryRep`), the derivative (`New.IsDerivedAction`) and positivity at positive definite
  elements.
* `New.OscillatorRep`, `New.OscillatorPair`: these three properties as a structure, for U(ε) acting
  on the Fock space of an arbitrary dual-pair datum `T : New.FockDualPair ε ε' ι`, and for commuting
  actions of U(ε) and of U(ε′) (the latter via `T.swap`).
* `New.Fock.oscillatorPair_detTwist`: the twisted left and right actions on matrices form such a
  pair.

Notions from other files:
* `New.USign`: for a vector of signs ε, the unitary group U(ε) of the diagonal matrix diag(ε).
* `New.Fock.fockInner`: the bounded sesquilinear form (c, c′) ↦ ∫ c̄ c′ on the Fock space,
  conjugate-linear in the first variable.
* `New.Fock.polyVector`: the linear map P ↦ v_P from complex polynomials to the Fock space,
  v_P(x) = P(ζ(x))exp(−|x|²/2), where ζ(x)_i is x̄_i at positive and x_i at negative coordinates.
* `New.Fock.fockMatrixCoeff`: the coefficient ⟨v_Q, ω₀(u) v_P⟩, written `fockMatrixCoeff u Q P`.
* `New.Fock.weilDeriv`: the derivative of `New.Fock.realWeil` on polynomials, the linear map u ↦ Σ
  u_ab A_a B_b, where (A_a, B_a) is (X_a, ∂_a) if ε_a = 1 and (−∂_a, X_a) otherwise; A_a is
  `raiseOp ε a` and B_a is `lowerOp ε a`.

## Relation to the literature

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). Here the
space is the L¹ (Feichtinger) space of vacuum coefficients rather than the Hilbert Fock space, and
weighted moments replace Schwartz seminorms. This file treats unitarity, growth, the derivative and
the coefficients between harmonic polynomials. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).
-/

/-!
## Matrix coefficients between harmonic polynomial vectors

The identities `New.Fock.fockMatrixCoeff_raiseOp` and `New.Fock.fockMatrixCoeff_lowerOp`, which
move `raiseOp` and `lowerOp` from one polynomial of a coefficient to the other, are solved for a
factor X_j on the left (`New.Fock.fockMatrixCoeff_X_mul`). Induction by Euler's identity
(`New.Fock.harmonic_induction`) then reduces `New.Fock.fockMatrixCoeff_eq_fockInner` to the overlap
of the vacuum with its image.
-/

namespace New.Fock

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

/-- For u in U(ε), the conjugate `realMultiplier u` of the determinant of the negative block of u is
not zero. -/
lemma realMultiplier_ne_zero : realMultiplier u ≠ 0 := fun h_zero ↦ by
  -- The cocycle identity at `(u, u)` writes `1` as a product with the factor `realMultiplier u`.
  simpa [realAction, h_zero] using (realAction ε).cocycle u u

omit [DecidableEq ι] in
/-- Induction for polynomials P with ∂_i∂_j P = 0 whenever r(i, j). A subspace S contains all of
them if it contains 1 and contains X_j P whenever P ∈ S and ∂_i P = 0 for all i with r(i, j). -/
lemma harmonic_induction {r : Rel ι ι} (S : Submodule ℂ (MvPolynomial ι ℂ)) (h_one : 1 ∈ S)
    (h_mul : ∀ j : ι, ∀ P ∈ S, (∀ i : ι, r i j → _root_.MvPolynomial.pderiv i P = 0) → X j * P ∈ S)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j : ι, r i j → _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j P) = 0) : P ∈ S := by
  have h_comm (j : ι) (m : ℕ) (R : MvPolynomial ι ℂ) :
      _root_.MvPolynomial.pderiv j (homogeneousComponent (m + 1) R) = homogeneousComponent m (_root_.MvPolynomial.pderiv j R) := by
    simp [MvPolynomial.ext_iff, coeff_pderiv, coeff_homogeneousComponent]
  -- It suffices to treat the homogeneous components, by induction on the degree. Euler's identity
  -- writes the component of degree `n + 1` through those of degree `n` of the derivatives.
  have h_comp (n : ℕ) : homogeneousComponent n P ∈ S := by
    induction n generalizing P with
    | zero => simpa [C_eq_smul_one] using S.smul_mem _ h_one
    | succ n ih =>
      have h_euler : ((n + 1 : ℕ) : ℂ) • homogeneousComponent (n + 1) P =
          ∑ j : ι, X j * homogeneousComponent n (_root_.MvPolynomial.pderiv j P) := by
        simp [← h_comm, (homogeneousComponent_mem (n + 1) P).sum_X_mul_pderiv,
          ← Nat.cast_smul_eq_nsmul ℂ]
      rw [← S.smul_mem_iff (NeZero.natCast_ne (n + 1) ℂ), h_euler]
      have h_deriv (j i k : ι) (hik : r i k) : _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv k (_root_.MvPolynomial.pderiv j P)) = 0 := by
        rw [pderiv_comm k j, pderiv_comm i j, hP i k hik, map_zero]
      refine sum_mem fun j _ ↦ h_mul j _ (ih _ (h_deriv j)) fun i hij ↦ ?_
      cases n <;> simp [h_comm, hP i j hij]
  rw [← P.sum_homogeneousComponent]
  exact sum_mem fun n _ ↦ h_comp n

end New.Fock

/-!
## Oscillator pairs on the Fock space of matrices

The dual pair U(ε) × U(ε′) acts on the Fock space `New.Fock.fockSpace` of R × C matrices, with sign
ε_r ε′_c at the entry (r, c).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel systems at a real place: length and norm bounds, lattice basis, discriminant

The file sets up the objects that connect the analysis at one real place with the filling argument.
`New.Shape.G₁` is the unitary group of a hermitian form made of ϱ hyperbolic planes, a positive
space X₀ with basis κ and a vector z with h(z, z) = −1. The frame is (e₁, …, e_ϱ, z). The Bessel
subgroup `New.Shape.Form.besselS` is generated by the unipotent group 𝖴 = `New.Shape.Form.besselU`
and by `New.Shape.Form.besselH` = U(X₀). `New.frameVector y a` is the image under `y⁻¹` of the
`a`-th frame vector. The file first proves elementary bounds on the length `New.besselLength y`, the
infimum of `‖s * y‖ + 1` over `s` in `besselS`. It then defines the lattice basis, the discriminant
𝗀 and the link, and the structure `New.BesselSystem` listing what is used of a Bessel function W and
its cut W♭. Norms on G₁ are those of the Euclidean norm for which the basis e_a, x_i, z, e*_a is
orthonormal. The frame has n = ϱ + 1 vectors.

## Main definitions and results

* `New.norm_add_one_le_of_mem_frameBox`: `‖y‖` is bounded by the lengths of `y⁻¹ e_a`, `y⁻¹ z` and
  `y⁻¹ e*_a`.
* `New.orthoFrame`, `New.gramSchmidtMatrix`: Gram–Schmidt for the frame. The orthogonal vectors are
  left invariant under `besselS` (`New.orthoFrame_besselS_mul`), and the Bessel length bounds their
  lengths on both sides (`New.norm_orthoFrame_mem_Icc`). The triangular matrix depends continuously
  on the point (`New.continuous_gramSchmidtMatrix`).
* `New.besselLength_le_of_norm_orthoFrame`: conversely, these lengths bound `besselLength y`; the
  proof corrects `y` on the left until the first bound applies. `New.besselLength_le_of_dual` is the
  case of a frame with a bounded triangular dual system.
* `New.besselLatticeBasis`: the basis of the lattice, in which `x_{k₀}` is replaced by
  `v = x_{k₀} / p̄ + z / N`. `New.gram_besselLatticeBasis` gives its Gram matrix, with middle block
  `New.latticeMiddleGram`.
* `New.frameDisc`: the quantity `|D_{ϱ+1}|² - N² |D_ϱ|²` in the leading minors `New.leadingMinor`,
  written `𝗀`. Up to sign it is the Gram determinant of the frame and its image under an isometry
  (`New.det_gram_framePair`).
* `New.IsCutPair`: the L² bounds of W and W♭, the support of W♭, and decay below a common integrable
  majorant (`New.IsDecayMajorant`).

Notions from other files:
* `New.Shape.besselFrame`: The indices of the frame (e₁, …, e_ϱ, z) among the basis indices.
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.

## Relation to the literature

References on Bessel functions and kernels are in `New.Spanning.Bessel.FillingData`; references on
the decay of discrete series coefficients are in `New.Spanning.Bessel.CutTailBound`.
-/

noncomputable section

/-!
## Frame vectors and the Bessel length

Norms of matrices are `L²` operator norms.
-/

section SizeFunction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Matrix.Norms.L2Operator

namespace New

variable {𝔰 : Shape} {y s : 𝔰.G₁} (a : Fin (𝔰.ϱ + 1))

lemma besselLength_nonneg (y : 𝔰.G₁) : 0 ≤ besselLength y :=
  Real.iInf_nonneg fun _ ↦ by positivity

/-- The frame vectors at `y` do not change when `y` is multiplied on the left by an element of
`besselFixer`, the group of the elements that fix the frame. -/
lemma frameVector_mul_of_mem_besselFixer (hs : s ∈ besselFixer) :
    frameVector (s * y) = frameVector y := by
  have h_fix (i : 𝔰.BesselIndex) (a : Fin (𝔰.ϱ + 1)) :
      (s.val.val)⁻¹ i (𝔰.besselFrame a) = (1 : Matrix _ _ ℂ) i (𝔰.besselFrame a) := by
    simpa using (inv_mem hs : s⁻¹ ∈ besselFixer) i _ ⟨a, rfl⟩
  ext
  simp [frameVector, mul_apply, h_fix, Matrix.one_apply]

/-- For `s` in the unipotent group `New.Shape.Form.besselU`, the frame at `y` is the frame at
`s * y` times the matrix `frameMatrix s` of the action of `s` on the frame. -/
lemma frameVector_eq_sum (hs : s ∈ besselU) :
    frameVector y a = ∑ b : Fin (𝔰.ϱ + 1), frameMatrix s b a • frameVector (s * y) b := by
  -- `y⁻¹ = (s * y)⁻¹ * s`, and `s` maps the span of the frame to itself by `frameMatrix s`.
  have h_cols : y⁻¹.val.val.submatrix id 𝔰.besselFrame =
      (s * y)⁻¹.val.val.submatrix id 𝔰.besselFrame * frameMatrix s := by
    simpa using submatrix_mul_besselFrame hs (y⁻¹ * s⁻¹).val.val id
  ext i
  simpa [frameVector, mul_apply, mul_comm] using congrFun₂ h_cols i a

/-- The vector `frameVector y a` = y⁻¹ f_a, where f_a is the `a`-th vector of the frame (e₁, …, e_ϱ,
z), is not longer than the operator norm of `y`. -/
lemma norm_frameVector_le : ‖frameVector y a‖ ≤ ‖y.val.val‖ := by
  -- `y⁻¹` applied to a unit vector has norm at most `‖y⁻¹‖`, and `‖y⁻¹‖ = ‖y‖` in the unitary group
  -- (`U.norm_inv`).
  have h_col : frameVector y a = WithLp.toLp 2
      (y⁻¹.val.val *ᵥ EuclideanSpace.single (𝔰.besselFrame a) (1 : ℂ)) := by
    ext i
    simp [frameVector]
  rw [← U.norm_inv, h_col]
  exact (l2_opNorm_mulVec _ _).trans (by simp)

/-- The norm of the `i`-th entry of `s` applied to `∑ c a • Pi.single (𝔰.besselFrame (e a)) 1` is at
most `‖s * y‖` times the norm of `∑ c a • frameVector y (e a)`. -/
lemma norm_sum_le_mul_norm_sum_frameVector {ι : Type*} [Fintype ι] (e : ι → Fin (𝔰.ϱ + 1))
    (c : ι → ℂ) (i : 𝔰.BesselIndex) :
    ‖∑ a : ι, c a * s.val i (𝔰.besselFrame (e a))‖ ≤
      ‖(s * y).val.val‖ * ‖∑ a : ι, c a • frameVector y (e a)‖ := by
  -- The left side is an entry of `(s * y) *ᵥ ∑ c a • frameVector y (e a)`.
  grw [← l2_opNorm_mulVec, ← PiLp.norm_apply_le _ i]
  simp [frameVector, mulVec_sum, mulVec_smul, ← mul_apply, mulVec_apply_eq_sum]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- If `besselLength y ≤ T`, then some `u` in the unipotent group `besselU` gives `‖u * y‖ ≤ T` in
operator norm. -/
lemma RealPlace.exists_norm_le_of_besselLength_le {T : ℝ} (hT : besselLength y ≤ T) :
    ∃ u ∈ besselU, ‖(u * y).val.val‖ ≤ T := by
  -- The infimum gives `s` in `besselS` with `‖s * y‖ + 1 < T + 1`. Write `s⁻¹ = u * embedH w` with
  -- `u` in `besselU`; then `embedH w * s = u⁻¹`, and `embedH w` does not change the norm.
  obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt (hT.trans_lt (lt_add_one T))
  obtain ⟨u, hu, w, hs_eq⟩ := exists_besselU_mul_toBesselH s⁻¹.2 isUnit_one
  have h_inv : embedH w * s.val = u⁻¹ := by simp_all [inv_eq_iff_eq_inv]
  refine ⟨u⁻¹, inv_mem hu, ?_⟩
  rw [← h_inv, mul_assoc, norm_embedH_mul]
  linarith

end New

end SizeFunction

/-!
## Norm bounds from a frame and its dual frame

* `New.realFrameGram_eq_inner`, `New.realFrameGram_mul_of_mem_besselFixer`,
  `New.realFrameGram_eq_frameMatrix_mul`, `New.norm_realFrameGram_le_mul`: the Gram matrix
  `New.realFrameGram` as products of moved frames, its behaviour under `New.Shape.Form.besselU`
  and `New.Shape.Form.besselFixer`, and a bound on its entries.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.WithLp _root_.GRHReadable.Subgroup _root_.Subgroup _root_.CStarRing _root_.InnerProductSpace

variable {𝔰 : Shape} (γ y : 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) {M : ℝ}

/-! ### Gram–Schmidt for the frame -/

attribute [local simp] _root_.GRHReadable.New.norm_J₁
/-- Gram–Schmidt gives the same vectors for `v` and `w` if each `v a - w a` is a combination of the
`w b` with `b < a`. -/
lemma gramSchmidt_eq_of_sub_mem_span {ι V : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] {v w : ι → V}
    (h_sub : ∀ a : ι, v a - w a ∈ Submodule.span ℂ (w '' Set.Iio a)) :
    gramSchmidt ℂ v = gramSchmidt ℂ w := by
  -- The difference `d` of the two vectors of index `a` lies in the span `B` of the earlier ones,
  -- which agree by induction, and is orthogonal to `B`.
  funext a
  induction a using WellFoundedLT.induction with | ind a ih
  let B : Submodule ℂ V := .span ℂ (gramSchmidt ℂ w '' Set.Iio a)
  have h_proj (x : ι → V) (hx : ∀ b < a, gramSchmidt ℂ x b = gramSchmidt ℂ w b) :
      x a - gramSchmidt ℂ x a ∈ B ∧ gramSchmidt ℂ x a ∈ Bᗮ := by
    constructor
    · rw [gramSchmidt_def'' ℂ x a, add_sub_cancel_left]
      exact B.sum_mem fun b hb ↦ B.smul_mem _
        (Submodule.subset_span ⟨b, mem_Iio.1 hb, (hx b (mem_Iio.1 hb)).symm⟩)
    · suffices h_perp : B ⟂ ℂ ∙ gramSchmidt ℂ x a from
        h_perp.ge (Submodule.mem_span_singleton_self _)
      refine Submodule.isOrtho_span.2 ?_
      rintro _ ⟨b, hb, rfl⟩ _ rfl
      rw [← hx b hb]
      exact gramSchmidt_orthogonal ℂ x (ne_of_lt hb)
  obtain ⟨hv_span, hv_orth⟩ := h_proj v ih
  obtain ⟨hw_span, hw_orth⟩ := h_proj w fun _ _ ↦ rfl
  have h_diff : v a - w a ∈ B := (span_gramSchmidt_Iio ℂ w a).ge (h_sub a)
  have h_span : gramSchmidt ℂ v a - gramSchmidt ℂ w a ∈ B := by
    simpa [sub_sub_sub_comm] using B.sub_mem h_diff (B.sub_mem hv_span hw_span)
  exact sub_eq_zero.1 (inner_self_eq_zero.1
    (B.inner_right_of_mem_orthogonal h_span (Bᗮ.sub_mem hv_orth hw_orth)))

lemma inner_orthoFrame_eq_zero_of_ne {a b : Fin (𝔰.ϱ + 1)} (hab : a ≠ b) :
    ⟪orthoFrame y a, orthoFrame y b⟫_ℂ = 0 := gramSchmidt_orthogonal ℂ _ hab

/-- The frame at `y` is `orthoFrame y` times the matrix `gramSchmidtMatrix y`. -/
lemma frameVector_eq_sum_orthoFrame :
    frameVector y b = ∑ a : Fin (𝔰.ϱ + 1), gramSchmidtMatrix y a b • orthoFrame y a := by
  -- This is the Gram–Schmidt formula; the terms `a ≥ b` of the sum are `orthoFrame y b` and zeros.
  simpa [gramSchmidtMatrix, unitriangularMatrix, orthoFrame, add_comm (gramSchmidt ..), sum_ite,
    filter_gt_eq_Iio, filter_filter] using gramSchmidt_def'' ℂ (frameVector y) b

/-- There is a `u` in the Bessel unipotent group `besselU` whose submatrix `frameMatrix u` on the
rows and columns of the frame is `gramSchmidtMatrix y`, and for which `frameVector (u * y)` is
`orthoFrame y`. -/
lemma exists_frameVector_mul_eq_orthoFrame (y : 𝔰.G₁) :
    ∃ u ∈ besselU, frameMatrix u = gramSchmidtMatrix y ∧ frameVector (u * y) = orthoFrame y := by
  obtain ⟨u, hu, h_matrix⟩ : ∃ u ∈ besselU, frameMatrix u = gramSchmidtMatrix y :=
    exists_mem_besselU_frameMatrix_eq isUnit_one fun a b hba ↦ by
      simp [gramSchmidtMatrix, unitriangularMatrix, hba.not_gt, Matrix.one_apply]
  refine ⟨u, hu, h_matrix, funext fun b ↦ ?_⟩
  -- compare the two expansions of `frameVector y b`, by induction on `b`
  induction b using WellFoundedLT.induction with | ind b ih
  have h_expansions_eq : ∑ a : Fin (𝔰.ϱ + 1), gramSchmidtMatrix y a b • frameVector (u * y) a =
      ∑ a : Fin (𝔰.ϱ + 1), gramSchmidtMatrix y a b • orthoFrame y a := by
    rw [← frameVector_eq_sum_orthoFrame, frameVector_eq_sum b hu, h_matrix]
  simpa +contextual [ih, gramSchmidtMatrix, unitriangularMatrix, sum_ite] using h_expansions_eq

/-- For `y` in the unitary group `𝔰.G₁`, let `orthoFrame y` be the Gram–Schmidt vectors of the moved
frame. They do not change when `y` is multiplied on the left by an element `s` of the Bessel
subgroup `besselS`, the group of the elements of `𝔰.G₁` that map each vector of the frame (e₁, …,
e_ϱ, z) to itself plus a combination of the earlier ones. -/
theorem orthoFrame_besselS_mul (y : 𝔰.G₁) {s : 𝔰.G₁} (hs : s ∈ besselS) :
    orthoFrame (s * y) = orthoFrame y := by
  obtain ⟨u, hu, k, rfl⟩ : ∃ u ∈ besselU, ∃ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      s = u * toBesselH 𝔰 1 k :=
    exists_besselU_mul_toBesselH hs isUnit_one
  have h_fix : frameVector (embedH k * y) = frameVector y :=
    frameVector_mul_of_mem_besselFixer (mem_besselFixer_of_mem_besselH (toBesselH_mem k))
  rw [orthoFrame, orthoFrame, ← h_fix, mul_assoc]
  refine (gramSchmidt_eq_of_sub_mem_span fun a ↦ ?_).symm
  -- `u` acts on the frame by a unitriangular matrix
  rw [frameVector_eq_sum a hu, ← add_sum_erase _ _ (mem_univ a),
    frameMatrix_unitriangular hu a a le_rfl, one_apply_eq, one_smul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  obtain hba | hab := (ne_of_mem_erase hb).lt_or_gt
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hba, rfl⟩)
  · simp [frameMatrix_unitriangular hu b a hab.le, hab.ne']

/-- A Gram–Schmidt vector `orthoFrame y a` is not longer than the vector `frameVector y a` of the
moved frame (y⁻¹ e₁, …, y⁻¹ e_ϱ, y⁻¹ z) from which it comes. -/
lemma norm_orthoFrame_le : ‖orthoFrame y a‖ ≤ ‖frameVector y a‖ := by
  -- `‖f‖ ^ 2 = ⟪f, y⁻¹ f_a⟫` for `f = orthoFrame y a`, by orthogonality
  have h_inner : ⟪orthoFrame y a, frameVector y a⟫_ℂ = ‖orthoFrame y a‖ ^ 2 := by
    rw [frameVector_eq_sum_orthoFrame, inner_sum, sum_eq_single a _ (by simp)]
    · simp [gramSchmidtMatrix, unitriangularMatrix]
    · simp +contextual [inner_smul_right, inner_orthoFrame_eq_zero_of_ne y (Ne.symm _)]
  have h_sq : ‖orthoFrame y a‖ * ‖orthoFrame y a‖ ≤ ‖orthoFrame y a‖ * ‖frameVector y a‖ := by
    simpa [h_inner, sq] using norm_inner_le_norm (𝕜 := ℂ) (orthoFrame y a) (frameVector y a)
  nlinarith [norm_nonneg (orthoFrame y a), norm_nonneg (frameVector y a)]

/-- The Gram–Schmidt vectors `orthoFrame y a` of the moved frame (y⁻¹ e₁, …, y⁻¹ e_ϱ, y⁻¹ z) have
length at least `‖y‖⁻¹`, with the operator norm of `y`. -/
lemma one_le_norm_mul_norm_orthoFrame : 1 ≤ ‖y.val.val‖ * ‖orthoFrame y a‖ := by
  -- `y` maps `orthoFrame y a` to the frame vector `f_a` plus a combination of the earlier ones
  obtain ⟨u, hu, -, h_frame⟩ : ∃ u ∈ besselU,
      frameMatrix u = gramSchmidtMatrix y ∧ frameVector (u * y) = orthoFrame y :=
    exists_frameVector_mul_eq_orthoFrame y
  have h_expand : orthoFrame y a = ∑ b, frameMatrix u⁻¹ b a • frameVector y b := by
    rw [← h_frame, frameVector_eq_sum a (inv_mem hu), inv_mul_cancel_left]
  have h_entry : ‖frameMatrix u⁻¹ a a‖ ≤ ‖y.val.val‖ * ‖orthoFrame y a‖ := by
    simpa [← h_expand, one_apply, besselFrame_injective.eq_iff] using
      norm_sum_le_mul_norm_sum_frameVector (s := 1) (y := y) id (frameMatrix u⁻¹ · a)
        (𝔰.besselFrame a)
  simpa [frameMatrix_unitriangular (inv_mem hu) a a le_rfl] using h_entry

lemma orthoFrame_ne_zero : orthoFrame y a ≠ 0 := fun h_zero ↦
  zero_lt_one.not_ge (by simpa [h_zero] using one_le_norm_mul_norm_orthoFrame y a)

/-- If `besselLength y`, the infimum of ‖s y‖ + 1 over `s` in the Bessel subgroup `besselS`, is at
most `M`, the Gram–Schmidt vectors `orthoFrame y a` of the moved frame (y⁻¹ e₁, …, y⁻¹ e_ϱ, y⁻¹ z)
have length between `M⁻¹` and `M`. -/
theorem norm_orthoFrame_mem_Icc (h_size : besselLength y ≤ M) :
    ‖orthoFrame y a‖ ∈ Set.Icc M⁻¹ M := by
  obtain ⟨u, hu, h_norm⟩ : ∃ u ∈ besselU, ‖(u * y).val.val‖ ≤ M :=
    exists_norm_le_of_besselLength_le h_size
  rw [← orthoFrame_besselS_mul y (mem_partialUnitriangularGroup_of_mem_besselU hu)]
  have hM : 0 < M := (Units.norm_pos _).trans_le h_norm
  constructor
  · grw [inv_le_iff_one_le_mul₀' hM, ← h_norm, ← one_le_norm_mul_norm_orthoFrame]
  · grw [norm_orthoFrame_le, norm_frameVector_le, h_norm]

lemma linearIndependent_orthoFrame : LinearIndependent ℂ (orthoFrame y) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero (orthoFrame_ne_zero y)
    fun _ _ ↦ inner_orthoFrame_eq_zero_of_ne y

/-- For `y` in the unitary group `𝔰.G₁`, let `gramSchmidtMatrix y` be the unitriangular matrix of
the moved frame in its Gram–Schmidt vectors. Let `s` lie in the Bessel subgroup `besselS`, the group
of the elements of `𝔰.G₁` that map each vector of the frame (e₁, …, e_ϱ, z) to itself plus a
combination of the earlier ones, and let `frameMatrix s` be the submatrix of `s` on the rows and
columns of the frame. Then `gramSchmidtMatrix y` is `gramSchmidtMatrix (s * y)` times
`frameMatrix s`. -/
theorem gramSchmidtMatrix_besselS_mul (y : 𝔰.G₁) {s : 𝔰.G₁} (hs : s ∈ besselS) :
    gramSchmidtMatrix (s * y) * frameMatrix s = gramSchmidtMatrix y := by
  -- Both matrices express the frame at `y` in the same orthogonal family of nonzero vectors.
  have h_orth : orthoFrame (s * y) = orthoFrame y := orthoFrame_besselS_mul y hs
  obtain ⟨u, hu, k, rfl⟩ : ∃ u ∈ besselU, ∃ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      s = u * toBesselH 𝔰 1 k :=
    exists_besselU_mul_toBesselH hs isUnit_one
  have h_fix : frameVector (embedH k * y) = frameVector y :=
    frameVector_mul_of_mem_besselFixer (mem_besselFixer_of_mem_besselH (toBesselH_mem k))
  set C : 𝔰.FrameMatrix :=
    gramSchmidtMatrix (u * toBesselH 𝔰 1 k * y) * frameMatrix (u * toBesselH 𝔰 1 k) with hC
  have h_same_expansion (b : Fin (𝔰.ϱ + 1)) : ∑ a : Fin (𝔰.ϱ + 1), C a b • orthoFrame y a =
      ∑ a : Fin (𝔰.ϱ + 1), gramSchmidtMatrix y a b • orthoFrame y a := by
    rw [← frameVector_eq_sum_orthoFrame, ← h_fix, frameVector_eq_sum b hu, ← mul_assoc, hC,
      frameMatrix_mul_besselH u (toBesselH_mem k)]
    simp only [frameVector_eq_sum_orthoFrame, h_orth, mul_apply, sum_smul, smul_sum, smul_smul,
      mul_comm]
    exact sum_comm
  ext a b
  exact Fintype.linearIndependent_iffₛ.1 (linearIndependent_orthoFrame y) (C · b)
    (gramSchmidtMatrix y · b) (h_same_expansion b) a

/-- The Gram–Schmidt vectors `orthoFrame y a` of the moved frame (y⁻¹ e₁, …, y⁻¹ e_ϱ, y⁻¹ z) depend
continuously on `y` in the unitary group `𝔰.G₁`. -/
lemma continuous_orthoFrame : Continuous fun y : 𝔰.G₁ ↦ orthoFrame y a := by
  -- Induction along the Gram–Schmidt recursion, which divides only by nonzero lengths.
  induction a using WellFoundedLT.induction with | ind a ih
  have h_step (y : 𝔰.G₁) : orthoFrame y a = frameVector y a - ∑ i ∈ Iio a,
      (⟪orthoFrame y i, frameVector y a⟫_ℂ / ‖orthoFrame y i‖ ^ 2) • orthoFrame y i :=
    eq_sub_of_add_eq (gramSchmidt_def'' ℂ (frameVector y) a).symm
  rw [funext h_step]
  refine (continuous_frameVector a).sub (continuous_finsetSum _ fun i hi ↦ ?_)
  have := ih i (mem_Iio.1 hi)
  fun_prop (disch := simp [orthoFrame_ne_zero])

lemma continuous_gramSchmidtMatrix : Continuous (gramSchmidtMatrix : 𝔰.G₁ → 𝔰.FrameMatrix) := by
  refine continuous_unitriangularMatrix.comp (continuous_pi fun p ↦ ?_)
  have := continuous_orthoFrame (𝔰 := 𝔰) p.val.1
  fun_prop (disch := simp [orthoFrame_ne_zero])

lemma measurable_gramSchmidtMatrix : Measurable fun y : 𝔰.G₁ ↦ gramSchmidtMatrix y a b :=
  (continuous_gramSchmidtMatrix.matrix_elem a b).measurable

end New

namespace New

/-!
## Lattice basis, Gram matrix, link and the discriminant 𝗀

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (indices `𝔰.BesselIndex`) and the Gram matrix
`T.splitGram`, which pairs `e_a` with `e*_a` and is `T` on the middle block.

* `New.link`: the relation on `X^⊥/X` defined by an isometry, built from the matrix
  `New.linkMatrix`.
-/

/-!
## Bessel systems: cut pairs, Schur bounds and local bounds

* `New.HasLocalBounds`: local bounds, a system of forms (`New.SieveSystem`) whose top form comes
  from `New.besselOrbitalIntegral`.
-/

section BesselSystem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.RealPlace

/-! ### Constants -/

/-! ### The scaled length and the bounds at a real place -/

/-! ### Bessel systems -/

end BesselSystem

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Levels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Place data, floor measures and depth

A place datum `F` fixes a unit M, a compact set K and a basis adapted to the frame. The group
measure is built floor by floor: floor `l ≤ ϱ` chooses the frame vector f_l on its quadric and an
element of the Heisenberg group along it, and floor ϱ + 1 carries the measure of H. The letters
Y^(l), K and M are those of the head of `New.Spanning.Frames.Lengths`.

Notions from other files:
* G = `T.G` is the unitary group of `T.splitGram`, a hermitian form with ϱ = `𝔰.ϱ` hyperbolic pairs
  e_a, e*_a; its basis vectors are indexed by `𝔰.BesselIndex`, and n = `𝔰.n` is ϱ + 1.
* G^(l) = `floorGroup l` is the group of isometries that fix the basis vectors of floor below l;
  H = `besselH` is G^(ϱ+1).
* R^(l) = `partialUnitriangularGroup l` is the group of isometries that are unitriangular on the
  first l frame vectors, and U = `besselU` is the Bessel unipotent group.
* `orbitPoint b g` is the vector g⁻¹ f_b, where f_b is the frame vector of floor b, and
  `F.floorQuadricMeasure b` is the measure on the quadric through f_b.
* η_l = `heisenbergMeasure l` is the measure of the Heisenberg group of floor l, and `weylLaw l` is
  a measure carried by the inverse Weyl elements of floor l.

## Main definitions and results

* `New.Floors.PlaceData`, `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.groupMeasure`:
  the data and the measures.
* `New.Floors.PlaceData.IsNear`, `New.Floors.PlaceData.IsStable`,
  `New.Floors.PlaceData.stableProducts`, `New.Floors.PlaceData.depth`,
  `New.Floors.PlaceData.depthWeight`: points near K, stable vectors, their products with e_a, depth
  and the weight.
* `New.Floors.PlaceData.measurePreserving_orbitPoint`: a floor measure maps to the measure of the
  quadric.
* `New.Floors.PlaceData.partialGroupMeasure_mconv_dirac`,
  `New.Floors.PlaceData.lintegral_partialGroupMeasure_weylElem_inv_mul`: invariance on the right,
  and invariance under a Weyl element on the left for the lower floors, for integrals of functions
  fixed on the left by G^(j), when the group measure is Haar.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section LevelGauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.Function _root_.Function _root_.Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] {𝔰 : Shape} (T : 𝔰.Form A) (m : ℕ)
  [IsHermitianUnit T.splitGram] {l i j : ℕ}

/-!
## Place data, floor measures and their invariance

`New.Floors.descConv σ a i` is the convolution `σ (a + i - 1) ∗ ⋯ ∗ σ a`, and `η_l` is
`New.Floors.Place.heisenbergMeasure l`.
-/

/-- The data of a place: a basis of hyperbolic pairs and orthonormal vectors, the measures of the
top floor and of H, the level M (the field `levelUnit`), the close pairs of vectors, the compact set
K of the group and the set of positions. -/
structure PlaceData extends HyperbolicBasis ι T m where
  /-- The measure of the top floor, on G^(ϱ) = `floorGroup 𝔰.ϱ`. -/
  topFloorMeasure : Measure T.G
  /-- A right invariant measure carried by H = `besselH`; see
  `measureH_mem_and_invariant_and_le_one`. -/
  measureH : Measure T.G
  /-- The level M, a unit by which differences of vectors and frequencies are divided. -/
  levelUnit : Aˣ
  /-- The close pairs (ω₁, ω₂) of vectors. In the place data that are used they are the pairs with
  |ω₁|² + |ω₂|² < 1 at a real place, and those with ω₁ in the lattice and ω₂ ≡ ω₁ modulo M at the
  finite places. -/
  closePairs : Set ((𝔰.BesselIndex → A) × (𝔰.BesselIndex → A))
  /-- The compact set K in the unitary group G. -/
  boxSet : Set T.G
  /-- The positions: the elements of G by which the second point of a pair differs from the
  first. -/
  positions : Set T.G
  /-- The measure `topFloorMeasure` is s-finite. -/
  [sFinite_topFloorMeasure : SFinite topFloorMeasure]
  /-- The measure of H is s-finite. -/
  [sFinite_measureH : SFinite measureH]
  /-- The measure of H is not zero. -/
  [neZero_measureH : NeZero measureH]
  /-- `topFloorMeasure` is carried by G^(ϱ), and σ ↦ σ⁻¹ f_ϱ maps it to the measure of the top
  quadric. -/
  topFloorMeasure_mem_and_map_eq :
      (∀ᵐ x : T.G ∂topFloorMeasure, x ∈ floorGroup 𝔰.ϱ) ∧
      topFloorMeasure.map (orbitPoint 𝔰.top) = toHyperbolicBasis.floorQuadricMeasure 𝔰.top
  /-- The measure of H is carried by H, is invariant under right translation by H, and for every g
  gives mass at most 1 to the h with h g ∈ U K. -/
  measureH_mem_and_invariant_and_le_one :
      (∀ᵐ x : T.G ∂measureH, x ∈ besselH) ∧
      (∀ s ∈ besselH, measureH ∗ₘ dirac s = measureH) ∧
      ∀ g : T.G, measureH {h : T.G | ∃ u ∈ besselU, u * (h * g) ∈ boxSet} ≤ 1
  /-- The level is fixed by the involution. -/
  star_levelUnit : star levelUnit.1 = levelUnit
  /-- The set of close pairs is open, contains 0 and has compact closure. -/
  isOpen_closePairs_and_zero_mem_and_isCompact_closure :
    IsOpen closePairs ∧ 0 ∈ closePairs ∧ IsCompact (closure closePairs)
  /-- The set K is compact and the set of positions is measurable. -/
  isCompact_boxSet_and_measurableSet_positions : IsCompact boxSet ∧ MeasurableSet positions

variable {ι T m} {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ]
  {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞} (F : PlaceData ι T m) (b : Fin 𝔰.n)

namespace PlaceData

attribute [instance] sFinite_topFloorMeasure sFinite_measureH neZero_measureH

/-- The measure θ_l of floor l on G^(l). For l ≤ ϱ the map `orbitPoint l` carries it to the quadric
measure `F.floorQuadricMeasure l`, and for l < ϱ it lives on the big cell. Floor n = ϱ + 1 carries
the measure of H, and higher floors a unit mass at 1. -/
def floorMeasure (l : ℕ) : Measure T.G :=
  if l < 𝔰.ϱ then weylLaw l ∗ₘ heisenbergMeasure l
  else if l = 𝔰.ϱ then F.topFloorMeasure
  else if l = 𝔰.n then F.measureH
  else dirac 1

/-- The convolution θ_(ϱ+1) ∗ ⋯ ∗ θ_l of the floor measures from l on. It serves to integrate
functions on G^(l) that are left invariant under U ∩ G^(l). -/
@[simp]
abbrev quotientMeasureFrom (l : ℕ) : Measure T.G := descConv F.floorMeasure l (𝔰.ϱ + 2 - l)

/-- The rank 2 m + 2 of a block of orthonormal basis vectors in which the equation of a quadric is
solved. -/
abbrev blockRank (_ : PlaceData ι T m) : ℕ := 2 * m + 2

/-- The indices of the orthonormal basis vectors that remain when two blocks are set aside. These
vectors span the space X'. -/
abbrev FreeIndex : Type := Fin (card ι - 2 * F.blockRank)

/-- The index in ι of a basis vector of X'. These are the first `card ι - 2 * F.blockRank`
orthonormal basis vectors in a fixed numbering of ι. -/
def freeIndex (i : F.FreeIndex) : ι :=
  (equivFin ι).symm (i.castLE (Nat.sub_le (card ι) (2 * F.blockRank)))

/-- The matrix whose columns are the basis vectors of X'; it embeds X' into the space. For a vector
y, we write y_X for the vector of the products of these columns with y. -/
abbrev orthonormalPart : Matrix 𝔰.BesselIndex F.FreeIndex A :=
  fromRows 0 ((F.basisMatrix.toCols₂.toCols₂.toCols₁.submatrix id F.freeIndex).fromRows 0)

/-- A vector ω is short from g and g' if (g⁻¹ ω, g'⁻¹ ω) is a close pair. -/
abbrev IsShortFrom (g g' : T.G) (ω : 𝔰.BesselIndex → A) : Prop :=
  (g⁻¹.val.val *ᵥ ω, g'⁻¹.val.val *ᵥ ω) ∈ F.closePairs

/-- The exponent s of the depths in `depthWeight`: the rank of X' minus (3 n + 1 + m). -/
abbrev volumeExponent : ℕ := card F.FreeIndex - (3 * 𝔰.n + 1 + m)

/-- The common vectors: the ω in X' that are killed by the rows of v and are short from g
and g z. -/
def commonVectors (g z : T.G) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A) : Set (F.FreeIndex → A) :=
  {ω : F.FreeIndex → A | v *ᵥ ω = 0 ∧ F.IsShortFrom g (g * z) (F.orthonormalPart *ᵥ ω)}

/-- The numbers (⟨ω₁, ω'₁⟩ - ⟨ω₂, ω'₂⟩) / M for two pairs (ω₁, ω₂), (ω'₁, ω'₂) in `closePairs`. In
the place data that are used they lie in the disc of radius 1 at a real place and are integral at
the finite places. -/
def productDifferences : Set A :=
  {c : A | ∃ z ∈ F.closePairs, ∃ z' ∈ F.closePairs,
    c = F.levelUnit⁻¹ * (star z.1 ⬝ᵥ T.splitGram *ᵥ z'.1 - star z.2 ⬝ᵥ T.splitGram *ᵥ z'.2)}

/-- The function φ on X' controls the products with the set W of vectors, and its s-th power,
s = `F.volumeExponent`, has integral at most Λ^(99 n (j+1)) over the vectors of size j for the
scale `S`. -/
structure IsCommonBound (S : Size T) (Λ : ℝ≥0∞) (W : Set (F.FreeIndex → A))
    (φ : (F.FreeIndex → A) → ℝ≥0∞) : Prop where
  /-- The function φ is measurable. -/
  measurable : Measurable φ
  /-- φ(u) bounds 1 / vol ⟨u, W⟩. -/
  inv_volume_le (u : F.FreeIndex → A) :
    (volume ((fun ω : F.FreeIndex → A ↦ star u ⬝ᵥ ω) '' W))⁻¹ ≤ φ u
  /-- φ(u) bounds the volume of the numbers c with ⟨c u, W⟩ inside `productDifferences`. -/
  volume_le (u : F.FreeIndex → A) :
    volume {c : A | ∀ ω ∈ W, star (c • u) ⬝ᵥ ω ∈ F.productDifferences} ≤ φ u
  /-- The integral of φ^s over the vectors of size j is at most Λ^(99 n (j+1)). -/
  lintegral_le (j : ℕ) :
    ∫⁻ u : F.FreeIndex → A in S.vecsOfSize j, φ u ^ F.volumeExponent ≤ Λ ^ (99 * 𝔰.n * (j + 1))

end PlaceData

end LevelGauge

end New.Floors

end
end GRHReadable
end


