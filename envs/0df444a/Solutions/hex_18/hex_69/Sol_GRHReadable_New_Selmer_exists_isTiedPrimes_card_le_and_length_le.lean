-- Prove2me | solution 1 for GRHReadable.New.Selmer.exists_isTiedPrimes_card_le_and_length_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:51:31.447036+00:00
-- url     : https://prove2.me/submissions/2890d0e5-004a-4b6e-9ce6-69d2753ebafd

import Mathlib
import Definitions.hex_1f.hex_b2.Def_GRHReadableT125
import Theorems.hex_07.hex_12.Thm_GRHReadable_New_Selmer_SelmerDatum_exists_length_tiedSelmer_le

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCyclotomic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition and inertia groups, and cyclotomic characters at Frobenii and inertia

This file studies decomposition and inertia groups of valuation subrings in a Galois group, and the
values of cyclotomic characters at Frobenius elements and on inertia groups. For a valuation subring
`A` of `Ω`, `New.decompGroup Γ A` is the stabiliser of `A`. `New.inertiaGroup Γ A` consists of the
elements of `New.decompGroup Γ A` that act trivially modulo the maximal ideal.
`New.cyclotomicCharMod Ω N : Γ →* (ZMod N)ˣ` and `New.cyclotomicChar Ω l : Γ →* ℤ_[l]ˣ` give the
action on the `N`-th roots of unity and on the roots of unity of `l`-power order, and
`New.IsFrob A q σ` says that `σ` preserves `A` and acts as `x ^ q` modulo its maximal ideal.

## Main definitions and results

* `New.cyclotomicCharMod_eq_iff`: the value at `g` is `a` iff `g • ζ = ζ ^ a` whenever `ζ ^ N = 1`.
* `New.IsFrob.cyclotomicCharMod_eq`, `New.IsFrob.cyclotomicChar_eq`: the value at a Frobenius for
  `q` is `q`, away from `N` or `l`; the case `q = 1` is inertia. The reason is
  `New.eq_of_val_sub_lt_one`: distinct `N`-th roots of unity stay distinct modulo the maximal ideal.
* `New.cyclotomicCharMod_surjective`: for the Galois group of `New.Ω` over `ℚ`, the character modulo
  `N` is onto.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Decomposition and inertia groups in a Galois group

Here `Γ` is the Galois group of `Ω / K` (`New.IsProGalois`) and `A` is a valuation subring of `Ω`.
-/

/-!
## Cyclotomic characters modulo N and ℓ-adic at Frobenii and inertia

Here a group `Γ` acts on a field `Ω` by ring automorphisms. `A N = 1` says that `N` is a unit of
`A`.
-/

namespace New

open _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.ZMod _root_.HasEnoughRootsOfUnity _root_.PadicInt _root_.Units _root_.rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

/-- Let `Ω` be algebraically closed of characteristic `0`, let `A` be a `ℤ_l`-module (here not the
valuation subring) and `f : A → B` additive with image killed by `l ^ r` (`h_kill`). Then
`f (χ_l(σ) • x) = χ_{l^r}(σ) • f x`, where `χ_l` is the `l`-adic and `χ_{l^r}` the mod `l ^ r`
cyclotomic character. -/
lemma map_cyclotomicChar_smul {A B : Type*} [AddCommGroup A] [Module ℤ_[l] A] [AddCommGroup B]
    (f : A →+ B) (r : ℕ) (h_kill : ∀ x : A, l ^ r • f x = 0) (x : A) :
    f ((cyclotomicChar Ω l σ).val • x) =
      (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val • f x := by
  -- Write the value of `cyclotomicChar` as its residue plus a multiple of `l ^ r`, which `f` kills.
  obtain ⟨c, hc⟩ : (l : ℤ_[l]) ^ r ∣
      (cyclotomicChar Ω l σ).val - (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val :=
    (pow_dvd_cyclotomicChar_sub_iff r).mpr zmod_eq_natCast_val
  rw [eq_add_of_sub_eq hc, add_smul, mul_smul]
  norm_cast
  simp [h_kill]

open _root_.IntermediateField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.IsCyclotomicExtension

/-! ### Roots of unity and the cyclotomic field -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUOfNatMatrix _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsInt _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeGfMemSubgroupOfIsLevel _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

namespace New

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Set _root_.Set _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

include hs hn hy

/-- Let `s` lie in the inertia group of `A` (`hs`), `n` be a unit of `A` (`hn`) and `y ^ n = π`
with `π` in `kˣ` (`hy`). Then `s ^ i • y / y = (s • y / y) ^ i` for every natural number `i`. -/
lemma inertia_pow_smul_div [SMulCommClass Γ k Ω] (i : ℕ) : s ^ i • y / y = (s • y / y) ^ i := by
  induction i with
  | zero => simp [ne_zero_of_tame_root hn hy]
  | succ i ih =>
    -- `s ^ i • y` is another `n`-th root of `π`, so `s` multiplies it by `s • y / y`.
    have root : (s ^ i • y) ^ n = algebraMap k Ω π := by simp [← smul_pow', hy]
    rw [pow_succ', mul_smul, smul_root_eq_ratio_mul hs hn hy root, mul_div_assoc, ih, pow_succ']

end Cohomology

include hπ

variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-- Let `f` be a homomorphism on inertia with open kernel of index dividing `n ^ M`, with
`f g ^ n = 1` for all `g`; let `n` be a unit of `A` and `y₁ ^ (n ^ M * n) = π` for the
uniformiser `π` (the section hypothesis `hπ`). Then every element of inertia that fixes `y₁` lies
in the kernel of `f`. -/
private lemma IsLocalGalois.stabilizer_le_ker_of_pow_eq {P : Type*} [Monoid P] {n : ℕ}
    (hn : A.valuation n = 1) (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen)
    (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) {M : ℕ} (card_dvd : f.ker.index ∣ n ^ M) {y₁ : Ω}
    (hy : y₁ ^ (n ^ M * n) = algebraMap k Ω π) :
    stabilizer (inertiaGroup Γ A) y₁ ≤ f.ker := by
  have h_fact : Fact f.ker.IsOpen := ⟨hf⟩
  obtain ⟨y₁_ne, ⟨N_ne⟩⟩ :=
    ne_zero_of_tame_root (A := A) (n := n ^ M * n) (by aesop) hy
  have hn_ne : NeZero n := ⟨right_ne_zero_of_mul N_ne⟩
  -- By Galois theory it is enough that an `r` fixing `y₁` fixes the fixed field of `f.ker`.
  intro r hr
  refine (fixingSubgroup_fixedFieldOf f.ker).le fun ⟨x, hx⟩ ↦ ?_
  apply eq_of_sub_eq_zero
  by_contra h_ne
  -- Otherwise `r x - x`, which `f.ker` fixes, has an orbit of size dividing `n ^ M * n`. As
  -- `y₁ ^ (n ^ M * n) = π`, it has the valuation of a power of `y₁`.
  have ker_le : f.ker ≤ stabilizer (inertiaGroup Γ A) (r • x - x) :=
    fun g hg ↦ mem_stabilizer_iff.2 (sub_mem (smul_mem_fixedPoints_of_normal r hx) hx ⟨g, hg⟩)
  obtain ⟨m, hm⟩ : (stabilizer (inertiaGroup Γ A) (r • x - x)).index ∣ n ^ M * n :=
    (index_dvd_of_le ker_le).trans (card_dvd.mul_right n)
  obtain ⟨d, hd⟩ := G.exists_valuation_pow_inertia_index hπ h_ne
  let w : Ω := (r • x - x) / y₁ ^ (m * d)
  have w_unit : A.valuation w = 1 := by
    simp_all [w, valuationVia, ← hy, zpow_mul, ← zpow_natCast, zpow_comm, zpow_left_inj₀,
      zpow_ne_zero]
  -- Each `r ^ i • w / w` is `1` modulo the maximal ideal, but their sum over `i < n`
  -- telescopes to a multiple of `r ^ n • x - x = 0`. So `n` would not be a unit.
  have pow_fix : r ^ n • x = x := hx ⟨r ^ n, by simp [hP]⟩
  have sum_eq : ∑ i ∈ range n, ((r ^ i).1 • w / w - 1) = -n := by
    -- `↓` rewrites the subgroup action before simp splits the sum
    simp [w, smul_div₀', ← sum_div, smul_sub, smul_smul, smul_eq_self_of_mem_zpowers _ hr,
      ← pow_succ, ↓← Subgroup.smul_def, sum_range_sub (r ^ · • x), pow_fix]
  have h_sum_lt : A.valuation (∑ i ∈ range n, ((r ^ i).1 • w / w - 1)) < 1 :=
    A.valuation.map_sum_lt' one_pos fun i _ ↦ valuation_smul_div_sub_one_lt_one (r ^ i).2 w_unit
  simp only [sum_eq, Valuation.map_neg, hn, lt_self_iff_false] at h_sum_lt

/-! ### The tame theorem -/

omit hπ in
/-- If `f` is trivial on the stabiliser of `y` in inertia (where `y ^ n = π`), then `f g = f s ^ i`
whenever `g` moves `y` by the `i`-th power of the ratio by which `s` moves it. -/
private lemma map_eq_pow_of_smul_div_eq (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π)
    {P : Type*} [Monoid P] {f : inertiaGroup Γ A →* P}
    (h_stab : stabilizer (inertiaGroup Γ A) y ≤ f.ker) (s g : inertiaGroup Γ A) (i : ℕ)
    (h_eq : (g : Γ) • y / y = ((s : Γ) • y / y) ^ i) : f g = f s ^ i := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  refine (f.eq_iff.mpr (h_stab ?_)).trans (map_pow f s i)
  simp_all [mul_smul, ← inertia_pow_smul_div s.property hn hy, Subgroup.smul_def]

omit hπ in
/-- First part of the tame theorem. Let `k` be a local field (`New.IsLocalGalois Γ k A`), `π` a
uniformiser of `k`, `n` a unit of `A` and `y ^ n = π`. A homomorphism `f` on inertia with open
kernel and `f g ^ n = 1` for all `g` is trivial on the stabiliser of `y` in inertia, so `f g`
depends only on `g y / y`. -/
lemma IsLocalGalois.stabilizer_le_ker_of_pow_eq_one (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) :
    stabilizer (inertiaGroup Γ A) y ≤ f.ker := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  -- The image of `f` has order dividing some `n ^ M`; pass to a root `y₁` with `y₁ ^ n ^ M = y`.
  obtain ⟨M, card_dvd⟩ : ∃ M : ℕ, f.ker.index ∣ n ^ M := by
    have h_finite := quotient_finite_of_isOpen _ hf
    -- Every element of the finite quotient by `f.ker` has order dividing `n`.
    exact IsPGroup.exists_card_dvd_pow fun g ↦ ⟨1, g.ind' (by simp [← mk_pow, hP])⟩
  obtain ⟨y₁, rfl⟩ := exists_pow_nat_eq y (n ^ M)
  rw [← pow_mul] at hy
  have hN : A.valuation ↑(n ^ M * n) = 1 := by aesop
  obtain ⟨y₁_ne, ⟨N_ne⟩⟩ := ne_zero_of_tame_root hN hy
  -- An `r` that fixes `y₁` fixes every `x` in the fixed field of `f.ker`, so by Galois theory it
  -- lies in `f.ker`.
  have deep : stabilizer (inertiaGroup Γ A) y₁ ≤ f.ker :=
    IsLocalGalois.stabilizer_le_ker_of_pow_eq hπ hn f hf hP card_dvd hy
  -- Now let `r` fix `y`; write `r y₁ / y₁ = ξ ^ n` and take `t` in inertia with `t y₁ = ξ y₁`.
  intro r hr
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Ω, ξ ^ n = r • y₁ / y₁ := exists_pow_nat_eq _ n
  have h_pow_eq : (ξ * y₁) ^ (n ^ M * n) = y₁ ^ (n ^ M * n) := by
    simp_all [mul_pow, pow_mul' ξ, div_pow]
  obtain ⟨t, t_ine, ht⟩ := G.exists_inertia_smul_eq_of_pow_eq hπ N_ne.pos hy h_pow_eq
  -- Then `r` and `t ^ n` move `y₁` alike, so `f r = f t ^ n = 1`.
  have same : f r = f (⟨t, t_ine⟩ ^ n) := by
    refine f.eq_iff.mpr (deep ?_)
    -- `t ^ n` multiplies `y₁` by `(t y₁ / y₁) ^ n = ξ ^ n = r y₁ / y₁`, as `r` does.
    have h_ratio : (t ^ n) • y₁ / y₁ = r • y₁ / y₁ := by
      rw [inertia_pow_smul_div t_ine hN hy n, ht, mul_div_cancel_right₀ ξ y₁_ne, hξ]
    simpa [mul_smul, inv_smul_eq_iff] using ((div_left_inj' y₁_ne).mp h_ratio).symm
  rw [MonoidHom.mem_ker, same, map_pow, hP]

omit hπ in
/-- Second part of the tame theorem. Assume `IsLocalGalois Γ k A`: `Γ` is the Galois group of an
algebraically closed field `Ω` of characteristic 0 over `k`, it stabilises the valuation subring
`A`, and `A ∩ k` is a discrete valuation ring with finite residue field. Let `π` be a uniformiser of
`k` for `A`, `n` a natural number that is a unit of `A`, `y ^ n = π`, and `f` a monoid homomorphism
on the inertia group of `A` with open kernel and `f g ^ n = 1` for all `g`. If `s` is in inertia and
`s • y / y` is a primitive `n`-th root of unity, then every value `f g` is a power `f s ^ i`. -/
lemma IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1)
    (s : inertiaGroup Γ A) (hs_prim : IsPrimitiveRoot (s • y / y) n) (g : inertiaGroup Γ A) :
    ∃ i : ℕ, f g = f s ^ i := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  -- `g y / y` is an `n`-th root of unity, hence a power of the primitive one `s y / y`.
  have h_root : ((g : Γ) • y / y) ^ n = 1 := by simp [div_pow, ← smul_pow', hy]
  obtain ⟨i, -, h_pow⟩ := hs_prim.eq_pow_of_pow_eq_one h_root
  exact ⟨i, map_eq_pow_of_smul_div_eq hn hy (stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP) s g i
    h_pow.symm⟩

omit hπ in
/-- Third part of the tame theorem. Assume `IsLocalGalois Γ k A`: `Γ` is the Galois group of an
algebraically closed field `Ω` of characteristic 0 over `k`, it stabilises the valuation subring
`A`, and `A ∩ k` is a discrete valuation ring with finite residue field. Let `π` be a uniformiser of
`k` for `A`, `n` a natural number that is a unit of `A`, `y ^ n = π`, and `f` a monoid homomorphism
on the inertia group of `A` with open kernel and `f g ^ n = 1` for all `g`. If `s` is in inertia and
`φ` is a `q`-Frobenius (it stabilises `A` and `φ • x ≡ x ^ q` modulo the maximal ideal for all
`x ∈ A`), then `φ s φ⁻¹` is in inertia and `f (φ s φ⁻¹) = f s ^ q`. -/
lemma IsLocalGalois.map_conj_eq_pow_of_isFrob (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1)
    (s : inertiaGroup Γ A) {q : ℕ} {φ : Γ} (hφ : IsFrob A q φ) :
    f ⟨φ * s * φ⁻¹, hφ.conj_mem_inertiaGroup s⟩ = f s ^ q := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  refine map_eq_pow_of_smul_div_eq hn hy (stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP) s _ q ?_
  have h_root : ((s : Γ) • y / y) ^ n = 1 := by simp [div_pow, ← smul_pow', hy]
  -- `φ s φ⁻¹ y / y = φ (s y / y)`, and `φ` raises `n`-th roots of unity to the power `q`.
  simp [smul_root_eq_ratio_mul (b := _ • y) s.property hn hy, ← smul_pow', *, mul_smul,
    ← cyclotomicCharMod_eq_iff.mp (hφ.cyclotomicCharMod_eq hn)]

include hn hy in
/-- The tame theorem. Let `k` be a local field (the section instance `IsLocalGalois Γ k A`), `n` be
a unit of `A`, `y ^ n = π` a uniformiser of `k`, and `f` a homomorphism on inertia with open kernel
and `f g ^ n = 1` for all `g`. Then (a) `f` is trivial on the stabiliser of `y`, so `f g` depends
only on `g y / y`; and for `s` in inertia, (b) if `s y / y` is a primitive `n`-th root of unity,
every `f g` is a power of `f s`; (c) if `φ` is a `q`-Frobenius, `φ s φ⁻¹` is in inertia and
`f (φ s φ⁻¹) = f s ^ q`. The three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
`New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
`New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.

Here `hπ`, `hn` and `hy` are the section hypotheses. The theorem treats one `n` at a time and does
not construct the map onto the inverse limit of roots of unity.

This is a finite-level form of the structure of tame inertia (Serre, Local Fields, IV §2), stated
for homomorphisms with open kernel that are killed by `n`. -/
lemma IsLocalGalois.tame_inertia {P : Type*} [Monoid P] (f : inertiaGroup Γ A →* P)
    (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) :
    -- (a)
    stabilizer (inertiaGroup Γ A) y ≤ f.ker ∧
    ∀ s : inertiaGroup Γ A,
      -- (b)
      (IsPrimitiveRoot (s • y / y) n → ∀ g : inertiaGroup Γ A, ∃ i : ℕ, f g = f s ^ i) ∧
      -- (c)
      ∀ (q : ℕ) (φ : Γ), IsFrob A q φ → ∃ h_mem :
      φ * s * φ⁻¹ ∈ inertiaGroup Γ A, f ⟨φ * s * φ⁻¹, h_mem⟩ = f s ^ q :=
  ⟨stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP, fun s ↦
    ⟨exists_map_eq_pow_of_isPrimitiveRoot hπ hn hy f hf hP s, fun _ _ hφ ↦
      ⟨hφ.conj_mem_inertiaGroup s, map_conj_eq_pow_of_isFrob hπ hn hy f hf hP s hφ⟩⟩⟩

end New

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.IsProGalois end GRHReadable.New.IsProGalois
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local and global Artin maps, algebraic Hecke characters and tame inertia

The file defines the local Artin map `New.artinAt` with values in `Γ^ab`, the global Artin map
`New.artinMap` of a number field `K`, and algebraic Hecke characters. In the parts on number fields,
`Γ` is the Galois group (`IsProGalois Γ K Ω`) of an algebraically closed field `Ω` over `K`; `Ω` has
no binder here (it is fixed elsewhere), and `New.ClosurePlace` is the type of valuation subrings of
`Ω`. For a local field, the file shows that the local Artin map sends uniformisers to inverse
Frobenii. At a place of a number field, it proves the main properties of the local Artin map
`New.localArtin`: the defining formula, compatibility with norms, its image, its relation to
`New.artinAt`, and tame inertia.

## Main definitions and results

* `New.artinAt`: the local Artin map at `v`, with values in the topological abelianisation of `Γ`.
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the abelianised Galois
  group. It is chosen (`Classical.epsilon`) so that each character of `Γ` takes on it the product of
  its values on the local Artin maps. This file does not prove that such a map exists;
  `New.abelianLift_artinMap_eq_finprod_of_exists` gives the product formula when one does.
* `New.algHeckeChars`, `New.AlgHeckeChar`: algebraic Hecke characters, as characters of the finite
  ideles (`New.AlgHeckeChar.character`) together with their infinity type
  (`New.AlgHeckeChar.infinityType`).
* `New.IsPlaceOver.isLocalArtin_localArtin`: the formula holds; the local theory in `ℚ̄_p` then
  applies.
* `New.IsTameGenerator`, `New.IsPlaceOver.exists_eq_pow_and_apply_conj_eq_pow`: tame generators of
  inertia, and the values on inertia of a homomorphism of exponent prime to `w`.
* `New.IsPlaceOver.tameGenerator`, `New.IsPlaceOver.tame_inertia`,
  `New.IsPlaceOver.exists_isTameUnit`: a chosen tame generator, and a unit of `K_w`
  whose symbol it is and whose residue generates the units of the residue field.

Notions from other files:
* `New.localArtin Γ A w`: a chosen homomorphism from `K_w^×` to the topological abelianisation of
  the decomposition group of `A`, pinned down on `K^×` by `New.IsLocalArtin`.
* `New.IsCompletionEmb w p Γ A j`: embeddings of `K_w` and of `Ω` (by `j`) in `ℚ̄_p` that induce `A`
  and make the decomposition group of `A` the Galois group of `ℚ̄_p` over `K_w`.
* `New.IsLocalArtin`: The homomorphism `f : Lˣ → Γ^ab` satisfies `New.Cohomology.classOfInvariant (χ
  (f x)) = −(δχ ∪ x)` for all continuous characters `χ` and all `x` in `Lˣ`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring `A` of `Ω` lies over the prime `w` of `K`: an integer of
  `K` is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.

## Relation to the literature

Known result: Local class field theory, with Brauer invariant, Artin map, norms and tame symbol. It
is proved for henselian fields such as fixed fields of decomposition groups, with the norm index in
prime degree coming from Tate's lemma on the Herbrand quotient. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Places.LocalFields`.
-/

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `New.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `New.IsLocalArtin`: writing `Art` for `New.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`New.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`New.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

namespace New

open _root_.Filter _root_.WithZero _root_.Units _root_.Module _root_.LinearMap _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.DFunLike _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.IsProGalois _root_.Valued
open scoped _root_.Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

namespace IsPlaceOver

open _root_.GRHReadable.Valuation _root_.Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w) [IsGalois K Ω]

include h

/-- For every `n` that is a unit at `A`, the tame generator multiplies some `n`-th root `y` of a
uniformiser `π` of `K` at `A` by a primitive `n`-th root of unity. -/
lemma exists_isPrimitiveRoot_tameGenerator_smul_div {n : ℕ} (hn : A.valuation n = 1) :
    ∃ (π : Kˣ) (y : Ω), IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧
      IsPrimitiveRoot (h.tameGenerator • y / y) n :=
  h.exists_tameGenerator.choose_spec n hn

/-- The chosen element `New.IsPlaceOver.tameGenerator` is a tame generator of inertia at `A`. -/
lemma isTameGenerator_tameGenerator : IsTameGenerator h.tameGenerator :=
  fun _ hn ↦ h.exists_isPrimitiveRoot_tameGenerator_smul_div hn

/-- The structure of tame inertia at a place of a number field. Let `γ` be a tame generator at `A`,
and let `f` kill the elements of inertia near `1` and have `f g ^ n = 1` on inertia, with `n` prime
to `w`. For `s` in inertia, `f s` is a power of `f γ`, and conjugation by a `q`-Frobenius raises
`f s` to the power `q`. -/
lemma exists_eq_pow_and_apply_conj_eq_pow {γ : inertiaGroup Gal(Ω/K) A} (hγ : IsTameGenerator γ)
    {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :
    -- (a) `f s` is a power of `f γ`
    (∃ i : ℕ, f s = f γ ^ i) ∧
    -- (b) conjugation by a `q`-Frobenius raises `f s` to the power `q`
    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q := by
  -- Apply the local theorem `IsLocalGalois.tame_inertia` to the decomposition group `D` and its
  -- fixed field, with the root `y ^ n = π` on which the tame generator is primitive.
  obtain ⟨π, y, hπ, hy, h_prim⟩ := hγ n hn
  let D := decompGroup Gal(Ω/K) A
  let f' : inertiaGroup D A →* P := (f.domRestrict D).domRestrict _
  let incl (g : inertiaGroup Gal(Ω/K) A) : inertiaGroup D A := ⟨⟨g, g.property.left⟩, g.property⟩
  have h_open : IsOpen (SetLike.coe f'.ker) := isOpen_of_mem_nhds _ <|
    mem_of_superset (continuous_subtype_val.subtype_val.tendsto 1 hf) fun g hg ↦ hg g.property
  obtain ⟨h_galois, -, h_unif⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Gal(Ω/K)
  have h_local : ∀ s : inertiaGroup D A,
      (IsPrimitiveRoot (s • y / y) n → ∀ g : inertiaGroup D A, ∃ i : ℕ, f' g = f' s ^ i) ∧
      ∀ (q : ℕ) (φ : D), IsFrob A q φ →
        ∃ h_mem : φ * s * φ⁻¹ ∈ inertiaGroup D A, f' ⟨φ * s * φ⁻¹, h_mem⟩ = f' s ^ q :=
    (h_galois.tame_inertia (h_unif hπ) hn hy f' h_open fun g ↦ hP _ g.property).right
  obtain ⟨h_gen, -⟩ := h_local (incl γ)
  obtain ⟨-, h_frob⟩ := h_local (incl s)
  refine ⟨h_gen h_prim (incl s), fun q φ hφ ↦ ?_⟩
  obtain ⟨h_mem, h_conj⟩ := h_frob q ⟨φ, hφ.left⟩ hφ
  exact h_conj

/-- The structure of tame inertia for the chosen tame generator. Let `f` kill the elements of
inertia near `1` and have `f g ^ n = 1` on inertia, with `n` prime to `w`. For `s` in inertia,
`f s` is a power of the image of the tame generator, and conjugation by a `q`-Frobenius raises
`f s` to the power `q`. -/
lemma tame_inertia {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :
    -- (a) `f s` is a power of `f` at the tame generator
    (∃ i : ℕ, f s = f h.tameGenerator ^ i) ∧
    -- (b) conjugation by a `q`-Frobenius raises `f s` to the power `q`
    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q :=
  h.exists_eq_pow_and_apply_conj_eq_pow h.isTameGenerator_tameGenerator f hf hn hP s

/-- Let the valuation subring `A` of `Ω` lie over the finite place `w` of the number field `K`, with
`Ω / K` Galois. Then some unit `u` of `K_w` lies in the valuation ring, has local Artin symbol equal
to the tame generator at `A`, and has a residue that generates the multiplicative group of the
residue field (`New.IsPlaceOver.IsTameUnit`).

A consequence of local reciprocity (units correspond to inertia). Weaker than the tame symbol
formula (Serre, Local Fields, XIV), which determines the residue of such a unit; here it is only
shown to be a generator. -/
lemma exists_isTameUnit : ∃ u : (LocField w)ˣ, h.IsTameUnit u := by
  -- Take a unit `u` with symbol `γ = h.tameGenerator` and a root `y ^ (q - 1) = π`. By
  -- `valuation_sub_lt_one_iff_of_localArtin_eq`, `u ^ d ≡ 1` forces `(γ y / y) ^ d = 1`, so the
  -- residue of `u` has order at least `q - 1`.
  have hq : A.valuation (w.q - 1 : ℕ) = 1 := by
    simp [map_sub_eq_of_lt_right, h.valuation_q_lt_one]
  let γ : decompGroup Gal(Ω/K) A := ⟨h.tameGenerator, h.tameGenerator.property.left⟩
  obtain ⟨u, hu : v u.val = 1, hu_art : localArtin Gal(Ω/K) A w u = γ⟩ :=
    h.exists_localArtin_eq_of_mem_inertiaGroup h.tameGenerator.property
  obtain ⟨π, y, hπ, hy, h_prim : IsPrimitiveRoot (γ • y / y) (w.q - 1)⟩ :=
    h.exists_isPrimitiveRoot_tameGenerator_smul_div hq
  have hu_mem : u ∈ (LocInt w).unitGroup := (mem_unitGroup_iff ..).mpr hu
  let r : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits ⟨u, hu_mem⟩
  let d : ℕ := orderOf r
  have u_cong : v ((u ^ d).val - algebraMap K (LocField w) 1) < 1 :=
    residue_eq_iff_valuation_sub_lt_one.mp (val_inj.mpr (pow_orderOf_eq_one r))
  have root_cong : A.valuation ((γ • y / y) ^ d - 1) < 1 := by
    rw [← inertia_pow_smul_div (s := γ) h.tameGenerator.property hq hy d,
      ← map_one (algebraMap K Ω)]
    exact (h.valuation_sub_lt_one_iff_of_localArtin_eq hπ (s := γ ^ d) (u := u ^ d)
      (by simp [hu]) (by simp [hu_art]) hy).mp u_cong
  -- Roots of unity of order dividing `q - 1` are distinct modulo the maximal ideal.
  have root_eq : (γ • y / y) ^ d = 1 := eq_of_val_sub_lt_one hq
    (by rw [pow_right_comm, h_prim.pow_eq_one, one_pow]) (one_pow _) root_cong
  have card_le : Nat.card (ResField w)ˣ ≤ Nat.card (zpowers r) := by
    rw [Nat.card_zpowers, Nat.card_units, card_ResField]
    exact Nat.le_of_dvd (orderOf_pos r) (h_prim.dvd_of_pow_eq_one d root_eq)
  exact ⟨u, hu_mem, hu_art, (eq_top_iff' _).mp (eq_top_of_le_card _ card_le), hu⟩

end IsPlaceOver

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations, relative lengths and Fitting ideals for Selmer group estimates

This file gives linear algebra for the Selmer group estimates. Conditions on a function `c : Γ → Bⁿ`
are written as relations: finitely supported matrix-valued `f` on `Γ` acting by `c ↦ ∑ γ, f γ • c γ`
(`New.relEval`). Sizes are lengths of modules in `ℕ∞`, and `addVal` is the valuation of a discrete
valuation ring, normalised to be 1 at a uniformiser. The zeroth Fitting ideal of a quotient is
controlled as relations are added.

## Main definitions and results

* `New.obeying R B`: the functions with values in `Bⁿ` killed by all relations in `R`. For
  `New.cocycleRelations ρ` these are the cocycles (`New.mem_obeying_cocycleRelations`).
* `New.relLength S T`: the length of `S / (S ⊓ T)`, with its monotonicity and additivity rules.
* `New.length_obeying_relationsOn_le`: the relations `New.relationsOn Z` of a finitely generated `Z`
  cut out a module of length at most `rank Z * length B`.
* `New.length_ker_le_addVal_det`, `New.exists_matrix_addVal_det_le_length`: lengths compared with
  valuations of determinants.
* `New.Lift.relLength_le_of_relations`: if `p ^ t L ≤ L'` and any `m + 1` elements of `L` killed by
  `p` modulo `L'` have a combination in `L'` with some coefficient `1`, the length of `L` modulo
  `L'` is at most `t m`.
* `New.Selmer.fittingIdeal.exists_addVal_le_relLength`: if `p ≠ 0`, `R` is Noetherian and
  `Φ (p • v) ∈ N` for all `v`, then for a condition `V` on the linear forms modulo `p`, some `c` of
  valuation at most the length modulo `V` of the forms that vanish on `Φ⁻¹ N` multiplies the Fitting
  ideal of an enlargement `K` of `N` into that of `N`; here `K` contains `Φ v` for every `v` killed
  by all the forms that satisfy `V`.

## Relation to the literature

Three standard properties of Fitting ideals are proved in the cases that are used, for fixed
generators: base change (Stacks Project, Tag 07ZA), the product rule for an exact sequence, and the
bound by a length.
-/

noncomputable section

/-!
## Modules cut out by matrix relations, their lengths and determinants

The classes `New.DVR` and `New.PadicIntegerRing` describe the coefficient rings: a discrete
valuation ring, and the integer ring of a finite extension of `ℚ_ℓ`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap _root_.Finsupp _root_.LinearEquiv _root_.Finsupp.LinearEquiv _root_.IsDiscreteValuationRing _root_.GRHReadable.Ideal _root_.Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

lemma relLength_ker : relLength S f.ker = length A (S.map f) := by
  rw [← f.range_domRestrict S]
  exact (f.domRestrict S).quotKerEquivRange.length_eq

/-- The length of `S` is the sum of its length modulo `T` and the length of `S ⊓ T`. -/
lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  -- Additivity of length in `0 → S ⊓ T → S → S ⧸ T → 0`.
  have h_exact : Function.Exact (inclusion (inf_le_left : S ⊓ T ≤ S)) (T.submoduleOf S).mkQ := by
    rw [exact_iff, ker_mkQ, range_inclusion]
    simp [submoduleOf]
  rw [length_eq_add_of_exact _ _ (inclusion_injective _) (mkQ_surjective _) h_exact, add_comm,
    relLength]
@[simp]
lemma relLength_bot : relLength S ⊥ = length A S := by rw [← ker_id, relLength_ker, S.map_id]

/-! ### Maps and monotonicity of relative lengths -/

/-! ### Length bounds over a discrete valuation ring -/

end New

/-!
## Relative lengths of p-adic integer modules

Lemmas on `New.relLength L L'`, the length of `L / (L ⊓ L')` ("the length of `L` modulo `L'`"), for
`ℤ_p`-submodules `L`, `L'`, `L''` of a module `V`, where `p` is a prime natural number (not the
`p : O` used above) and `m`, `n` are natural numbers.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.CMSplittingCharacters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# CM fields: complex conjugation, invariant ideles and splitting characters

This file treats a CM field `L` over its maximal real subfield `L⁺`. The chosen complex conjugation
`c = New.cmConj` of `Ω` acts on the Galois group `Gal(Ω/E)` of a CM field `E` by `g ↦ c g c`, and on
the places of `Ω`.

## Main definitions and results

* `New.Cohomology.upsilon_eq_quadraticIdeleChar`: on the ideles fixed by conjugation (the ideles of
  `L⁺`), a splitting character is the quadratic character `η` of `L/L⁺`
  (`New.Cohomology.quadraticIdeleChar`), which is `1` on the ideles `a z z̄` with `a = ā`
  (`New.Cohomology.IsRealTimesNorm`) and `-1` on the others.
* `New.nonempty_splittingChar`: a splitting character exists when `E` contains a primitive 5040-th
  root of unity and every root of unity of `E` is `δ / δ̄` for a unit `δ` of `𝓞 E` with
  `∏ w, Φ w δ = 1`.
* `New.artinMap_star`, `New.IsPlaceOver.conjPlace_star`, `New.IsFrob.conjPlace_conjGal`,
  `New.conjGal_mem_inertiaGroup_iff`: conjugation is compatible with the Artin map, places,
  Frobenius elements and inertia.
* `New.IsFromU1.apply_idOrConjInv`, `New.IsFromU1.eq_one_of_mem_decompGroup`,
  `New.IsFromU1.eq_one_of_mem_inertiaAbove`: a character `χ` with `χ (Art x) = η (x / x̄)`
  (`New.IsFromU1 S I χ`) is invariant under `g ↦ (c g c)⁻¹`, trivial on decomposition groups above
  `S` and unramified outside `I` and its conjugates.

Notions from other files:
* `New.SplittingChar L`: a unitary Hecke character `υ` of `L` with `υ x̄ = (υ x)⁻¹` that is
  `∏ τ, x_τ / |x_τ|` on the ideles whose finite part is a unit; `υ.atUniformizer w` is its value at
  the chosen uniformiser at the finite place `w`.
* `New.Ω`: an algebraic closure of `ℚ`; the fields `E` with a Galois group `Gal(Ω/E)` carry an
  embedding in it (`New.EmbeddedNumberField`).
* `New.IsFromU1 S I χ`: `χ` is locally constant and `χ (Art x) = η (x / x̄)` for a character `η` of
  the finite ideles that is trivial on `Eˣ` and on the ideles that are units off `S ∪ S̄` and `≡ 1`
  at the places of `I` off `S ∪ S̄`.

## Relation to the literature

Known result: Type A₀ Hecke characters and extension of a CM field's quadratic character. The
results on `New.IsFromU1` concern characters of the norm-one torus of a CM field that are tamely
ramified off `S ∪ S̄`. A splitting character extends the quadratic character and is everywhere
unramified of weight one; such an extension exists under the hypotheses of
`New.nonempty_splittingChar`, but not for every CM field. Source: A. Weil, On a certain type of
characters of the idèle-class group of an algebraic number-field, Tokyo–Nikko symposium 1955 (1956);
exposition A. Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §4.

See also `Lib.ClassField.Global.AlbertBrauerHasseNoether` and `Lib.ClassField.Places.LocalFields`.
-/

/-!
## Invariant ideles and splitting characters at inert places

Here `L⁺ = maximalRealSubfield L`, `star` (written `z ↦ z̄`) is complex conjugation on `L`, its
finite adeles `𝔸f L` and its places, `New.CMType` chooses an embedding `Φ w` for each infinite
place `w`, `New.principalIdele` is the diagonal map to the finite ideles, `adeleNorm K L` is the
norm of finite adeles from `L` to `K`, and `finAdeleIncl K L` is base change of finite adeles from
`K` to `L`. For a character `χ` of `Gal(Ω/L⁺)`, `abelianLift χ (artinMap _ b)` is its value at
the Artin symbol of the finite idele `b`, and `IsProGalois (ker χ) L Ω` says that `χ` cuts out
`L`: its kernel is `Gal(Ω/L)`. Finally `0 < c` for `c : ℂ` means that `c` is a positive real
number.
-/

/-!
## Existence of a splitting character

`New.nonempty_splittingChar` constructs a splitting character `New.SplittingChar E` of a CM field
`E` that contains a primitive 5040-th root of unity (`New.HasPrimitiveRoot5040`) and in which every
root of unity is `δ / δ̄` for a unit `δ` of `𝓞 E` with `∏ w, Φ w δ = 1`.

The adeles `New.𝔸 E` have one factor `ℂ` for each infinite place, in which `E` is embedded by the
chosen embedding `Φ w` of `New.CMType`.
-/

/-! ## Complex conjugation on the Galois group, places and Artin map; characters from U(1) -/

namespace New

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

/-! ### Conjugation on the Galois group and on places -/

variable {g}

/-! ### Characters that come from U(1) -/

variable {C : Type*} [CommMonoid C] {S I : Set (FinPlace E)} {χ : Gal(Ω/E) →* C}

/-- Let `S` and `I` be sets of finite places of the CM field `E`, and let `χ` be a character of
`Gal(Ω/E)` with `IsFromU1 S I χ`. This means `χ(Art x) = η(x / x̄)` for an idele class character `η`
of modulus `I` that is trivial on the local components at `S ∪ S̄`. Then `χ` kills the decomposition
groups above `S`: if the place `A` of `Ω` lies over a place `v ∈ S` of `E` and `g` is in the
decomposition group of `A`, then `χ g = 1`. -/
lemma IsFromU1.eq_one_of_mem_decompGroup (h : IsFromU1 S I χ) (hv : v ∈ S)
    (hA : IsPlaceOver A v) (hg : g ∈ decompGroup Gal(Ω/E) A) :
    χ g = 1 := by
  obtain ⟨η, -, hη_one, hχ⟩ := h.exists_ideleChar
  -- The local Artin map has dense range and `χ` is locally constant, so `χ g = χ s` for some `s`
  -- in the decomposition group whose class is the local symbol of some `x`.
  obtain ⟨x, s, hs, hx⟩ : ∃ (x : (LocField v)ˣ) (s : decompGroup Gal(Ω/E) A),
      χ g = χ s ∧ ↑s = localArtin Gal(Ω/E) A v x :=
    hA.denseRange_localArtin.exists_mem_open
      (QuotientGroup.isOpenMap_coe _ (h.isLocallyConstant _).preimage_val) ⟨_, ⟨g, hg⟩, rfl, rfl⟩
  have h_art : artinMap Gal(Ω/E) (locIdele v x) = (s : Gal(Ω/E)) := by
    simp [hA.artinAt_eq_of_localArtin_eq hx.symm]
  rw [hs, hχ _ _ h_art, star_locIdele]
  -- `η` kills the idele `x / x̄`: its components off `v` and `star v`, which both lie in
  -- `S.conjClosure`, are `1`
  have hv_mem : v ∈ S.conjClosure := Or.inl hv
  have h_star_v_mem : star v ∈ S.conjClosure := Or.inr (by simpa using hv)
  have h_at_one (a : (LocField v)ˣ) (a' : (LocField (star v))ˣ) (w : FinPlace E)
      (hw : w ∉ S.conjClosure) : ideleAt w (locIdele v a / locIdele (star v) a') = 1 := by
    rw [map_div, ideleAt_locIdele_of_ne (ne_of_mem_of_not_mem hv_mem hw).symm,
      ideleAt_locIdele_of_ne (ne_of_mem_of_not_mem h_star_v_mem hw).symm, div_one]
  apply hη_one
  · simp +contextual [idelesUnitOff, h_at_one]
  · intro w hw
    simp [h_at_one _ _ w (Set.notMem_of_mem_sdiff hw)]

/-- Let `S` and `I` be sets of finite places of the CM field `E`, and let `χ` be a character of
`Gal(Ω/E)` with `IsFromU1 S I χ`. This means `χ(Art x) = η(x / x̄)` for an idele class character `η`
of modulus `I` that is trivial on the local components at `S ∪ S̄`. Then `χ` kills inertia outside
`I` and its conjugates: `χ g = 1` for `g` in the inertia group of a place of `Ω` above a place of
`E` not in `I ∪ Ī`. -/
lemma IsFromU1.eq_one_of_mem_inertiaAbove (h : IsFromU1 S I χ) (g : Gal(Ω/E))
    (hg_inertia : g ∈ inertiaAbove I.conjClosureᶜ) : χ g = 1 := by
  obtain ⟨v, hv_not_mem, A, hA, hg⟩ := hg_inertia
  obtain ⟨η, -, hη_one, hχ⟩ := h.exists_ideleChar
  -- the class of an inertia element is the local Artin symbol of a unit `x`
  obtain ⟨x, hx_unit, hx⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hg
  have h_art : artinMap Gal(Ω/E) (locIdele v x) = g := by simp [hA.artinAt_eq_of_localArtin_eq hx]
  rw [hχ _ _ h_art, star_locIdele]
  -- `η` kills `x / x̄`: it is a unit everywhere, and `1` at the places of `I`, because
  -- `v ∉ I.conjClosure`
  apply hη_one
  · have hx_val : Valued.v (x : LocField v) = 1 := by simpa using hx_unit
    exact div_mem (locIdele_mem_idelesUnitOff hx_val)
      (locIdele_mem_idelesUnitOff (by simpa using hx_val))
  · rintro w ⟨hw_I, -⟩
    have hw_ne_v : w ≠ v := ne_of_mem_of_not_mem hw_I fun hv_I ↦ hv_not_mem (Or.inl hv_I)
    have hw_ne_star_v : w ≠ star v := ne_of_mem_of_not_mem hw_I fun hv_I ↦ hv_not_mem (Or.inr hv_I)
    simp [ideleAt_locIdele_of_ne hw_ne_v, ideleAt_locIdele_of_ne hw_ne_star_v]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.TameSelmerCocycles
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer groups unramified outside a set and cocycles of tamely ramified actions

The file concerns locally constant cocycles of `Gal(Ω/E)`, where `Ω` is the fixed algebraic closure
of `ℚ` and the number field `E` is embedded in it (`EmbeddedNumberField E`), with values in `B ^ n`
for a matrix action `ρ`. It describes membership in the Selmer modules `New.selmerModule ρ S L B`
and how they depend on `S` and `L`. It then studies such cocycles at a place where `ρ` is tamely
ramified, for `B` killed by `ℓ ^ M` with `ℓ ^ M` prime to the place.

## Main definitions and results

* `New.Selmer.mem_selmerModule_iff`: membership spelled out as the cocycle identity, vanishing on
  inertia outside `S`, the relations `L` and local constancy.
* `New.Selmer.mem_selmerModule_of_eq_zero_on_inertiaAbove`: a member for `(S, L)` is a member for
  `(T, K)` when `K ⊆ L` and it vanishes on inertia at the places of `S` outside `T`. The case
  `S ⊆ T` is `New.Selmer.mem_selmerModule_of_subset`.
* `New.Selmer.cocycle_eq_zero_on_inertia_of_tameGenerator`: a cocycle that vanishes at the tame
  generator vanishes on inertia.
* `New.Selmer.length_localCocycles_le`: a bound for the length of the local cocycles
  `New.Selmer.localCocycles`.
* `New.Selmer.exists_conj_side_detects`: at a place prime to `ℓ` or at its complex conjugate, where
  `ρ` is unramified, vanishing at two elements detects vanishing on the decomposition group.

Notions from other files:
* `New.IsPlaceOver A P`: the place `A` of `Ω` lies above the place `P` of the number field.
* `New.IsPlaceOver.tameGenerator`: a chosen generator of tame inertia at `A`.
* `New.IsFrob A q φ`: `φ` fixes `A` and acts as `x ↦ x ^ q` on its residue field; `P.q` is the order
  of the residue field of `P`.
* `New.idOrConjInv b g`: `g` if `b` is true, `(conjGal g)⁻¹` otherwise, where `conjGal g` is the
  conjugate of `g` by a chosen complex conjugation.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts`,
`Lib.ClassField.GaloisCohomology.KummerCyclicClasses`,
`Lib.ClassField.LocalDuality.CrystallineDuality` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

namespace New.Selmer

/-!
## Membership and monotonicity of Selmer modules

`New.selmerModule ρ S L B` is the module of locally constant cocycles `Gal(Ω/E) → B ^ n` for the
map `ρ` to matrices. They vanish on the inertia groups outside `S` (`New.inertiaAbove`) and obey
the linear relations `L`: the function `c` is in `New.obeying L B` if it annihilates each formal
combination of group elements with matrix coefficients in `L`.
-/

/-!
## Cocycles of tamely ramified actions

Locally constant cocycles `c` of `Gal(Ω/E)` for a matrix representation `ρ`, with values in `n → B`,
`B` killed by `ℓ ^ M`, at a place `A` of `Ω` where `ρ` is tamely ramified. The idea is to apply the
structure of tame inertia (`New.IsPlaceOver.tame_inertia`) to the affine action
`New.Selmer.affineAction`, `v ↦ c g + ρ g • v`.
-/

section TameCocycles

open _root_.Equiv.Perm _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.MulAction _root_.LinearMap

variable {ℓ : ℕ} {E : Type} {O n : Type*} [Field E] [EmbeddedNumberField E] [CommRing O]
  [Fintype n] [DecidableEq n] {ρ : Gal(Ω/E) →* Matrix n n O} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
  {A : ClosurePlace} {B : Type*} [AddCommGroup B] [Module O B] {M : ℕ} {P : FinPlace E}
  {c : Gal(Ω/E) → n → B} {m : ℕ}

/-- The affine action of a cocycle `c` sends `u` to `c g + ρ g • u`. -/
private lemma affineAction_apply_eq (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (g : Gal(Ω/E)) (u : n → B) : affineAction hc g u = c g + ρ g • u := by
  simp [affineAction, Units.smul_def]

lemma cocycle_apply_inv (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) (g : Gal(Ω/E)) :
    c g⁻¹ = -(ρ g⁻¹ • c g) := by
  have h_one : c 1 = 0 := by simpa using hc 1 1
  rw [eq_neg_iff_add_eq_zero, ← hc, inv_mul_cancel, h_one]

/-- A cocycle that vanishes at the tame generator vanishes on inertia. In detail: let `A` be a place
of `Ω` over `P` and let `c` be a locally constant cocycle for the representation `ρ` with values in
`B ^ n`, where `ℓ ^ M` kills `B`. Assume that `ρ` is trivial on inertia at `A` near `1` and on the
`m`-th powers of inertia, and that `m * ℓ ^ M` is prime to `A`. If `c` is zero at the tame generator
of `A`, it is zero at every inertia element `γ`. -/
lemma cocycle_eq_zero_on_inertia_of_tameGenerator (hB : ∀ b : B, ℓ ^ M • b = 0)
    (hA : IsPlaceOver A P) (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (h_exp : ∀ i ∈ inertiaGroup Gal(Ω/E) A, ρ (i ^ m) = 1)
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → ρ g = 1)
    (γ : inertiaGroup Gal(Ω/E) A) (h_prime : A.valuation (m * ℓ ^ M : ℕ) = 1)
    (hc_lc : IsLocallyConstant c) (h_zero : c hA.tameGenerator = 0) : c γ = 0 := by
  -- The affine action is trivial on inertia near `1` and kills `m * ℓ ^ M`-th powers of inertia,
  -- so it is tame, and `γ` acts as a power of the tame generator.
  have h_one : c 1 = 0 := by simpa using hc 1 1
  have h_near : ∀ᶠ g in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → affineAction hc g = 1 := by
    filter_upwards [hc_lc.eventually_eq 1, h_open] with g hg_const hg_triv hg_inertia
    simp [Equiv.ext_iff, affineAction_apply_eq, hg_const, h_one, hg_triv hg_inertia]
  -- `g ^ m` acts as a translation, and translations are killed by `ℓ ^ M`.
  have h_pow (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) A) :
      affineAction hc g ^ (m * ℓ ^ M) = 1 := by
    rw [pow_mul, ← map_pow]
    simp [affineAction, Equiv.ext_iff, Units.smul_def, coe_pow, ← map_pow ρ, h_exp g hg, hB,
      Function.comp_def, funext_iff]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, affineAction hc γ = affineAction hc hA.tameGenerator ^ a :=
    (hA.tame_inertia (affineAction hc) h_near h_prime h_pow γ).1
  -- `c g` is the image of `0` under `g`, and the tame generator fixes `0`.
  have h_apply (g : Gal(Ω/E)) : affineAction hc g 0 = c g := by simp [affineAction_apply_eq]
  rw [← h_apply γ, ha, coe_pow, Function.iterate_fixed ((h_apply _).trans h_zero)]

/-- A locally constant cocycle `c` for `ρ` that vanishes on the inertia group of a place `A'` over
`v` and at a Frobenius element there vanishes on the decomposition group of `A'`. -/
lemma eq_zero_on_decompGroup {A' : ClosurePlace} {v : FinPlace E} (hA' : IsPlaceOver A' v)
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) (hc_lc : IsLocallyConstant c)
    (h_zero : ∀ g ∈ inertiaGroup Gal(Ω/E) A', c g = 0) {φ : Gal(Ω/E)} (hφ : IsFrob A' v.q φ)
    (hφ_zero : c φ = 0) (g : decompGroup Gal(Ω/E) A') : c g = 0 :=
  -- The zeros of `c` form an open subgroup containing inertia and `φ`.
  hA'.decompGroup_le hφ (U := cocycleKer ρ hc) (hc_lc {0}) h_zero hφ_zero g.2

/-- Let `A'` be a place of `Ω` over `v`, and let `ρ` be trivial on the inertia groups above `v`.
A cocycle `c` for `ρ` that vanishes on the inertia group of `A'` vanishes on every inertia group
above `v`. -/
lemma eq_zero_on_inertiaAbove {A' : ClosurePlace} {v : FinPlace E} (hA' : IsPlaceOver A' v)
    (hρ : ∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → ρ g = 1)
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (h_zero : ∀ g ∈ inertiaGroup Gal(Ω/E) A', c g = 0) :
    ∀ g ∈ inertiaAbove {v}, c g = 0 := by
  intro g hg_above
  have h_triv : ρ g = 1 := hρ g hg_above
  obtain ⟨v', rfl : v' = v, A'', hA'', hg⟩ := hg_above
  -- The inertia groups above `v` are conjugate: `A'` is `s • A''` for some `s`.
  obtain ⟨s, rfl⟩ := hA''.exists_smul Gal(Ω/E) hA'
  exact add_eq_right.mp <| calc
    c g + c s⁻¹ = c (g * s⁻¹) := by rw [hc, h_triv, one_smul]
    _ = c (s⁻¹ * (s * g * s⁻¹)) := by simp [mul_assoc]
    _ = c s⁻¹ := by rw [hc, h_zero _ (hg.conj s), smul_zero, add_zero]

/-- Let `A` be a place of `Ω` over `P`, prime to `ℓ`, let `ℓ ^ M` kill `B`, let `θ` be an
endomorphism of `Gal(Ω/E)` and let `ρ ∘ θ` be trivial on inertia at `A`. A locally constant cocycle
for `ρ ∘ θ` that vanishes at the tame generator vanishes on inertia at `A`. -/
lemma eq_zero_on_inertiaGroup_of_tameGenerator (hB : ∀ b : B, ℓ ^ M • b = 0) (hA : IsPlaceOver A P)
    (hP : P ∉ placesDividing E ℓ) (θ : Gal(Ω/E) →* Gal(Ω/E))
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ (θ g) • c h)
    (hθ : ∀ g ∈ inertiaGroup Gal(Ω/E) A, ρ (θ g) = 1)
    (hc_lc : IsLocallyConstant c) (h_zero : c hA.tameGenerator = 0) :
    ∀ g ∈ inertiaGroup Gal(Ω/E) A, c g = 0 := fun g hg ↦
  -- The case `m = 1` of `cocycle_eq_zero_on_inertia_of_tameGenerator`, as `ℓ` is a unit at `A`.
  cocycle_eq_zero_on_inertia_of_tameGenerator hB hA (ρ := ρ.comp θ) hc (m := 1) (by simpa)
    (.of_forall hθ) ⟨g, hg⟩ (by simp [hA.valuation_natCast_eq_one_iff.2 hP]) hc_lc h_zero

/-- Let `P` be a place of the CM field `E` prime to `ℓ`, let `A` be a place of `Ω` over `P` and let
`ℓ ^ M` kill `B`. Let `v` be `P` or its complex conjugate, and let `ρ` be unramified at `v`. For a
side `b`, write `idOrConjInv b g` for `g` or `(conjGal g)⁻¹` according to `b`, where `conjGal g` is
the conjugate of `g` by complex conjugation. Then vanishing at two elements detects vanishing at
`v`. Precisely, there are a side `b` and a place `A'` over `v` such that every cocycle `c` in
`selmerModule ρ S L B` that is zero at `idOrConjInv b` of the tame generator at `A` is unramified at
`v`. If it is also zero at `idOrConjInv b φ` for a Frobenius element `φ` at `A`, it is zero on the
decomposition group at `A'`. Here `selmerModule ρ S L B` consists of the locally constant cocycles
for `ρ` in `B ^ n` that are zero on inertia above places outside `S` and obey the relations `L`. -/
lemma exists_conj_side_detects [NumberField.IsCMField E] (hB : ∀ b : B, ℓ ^ M • b = 0)
    (hA : IsPlaceOver A P) (hP : P ∉ placesDividing E ℓ) {v : FinPlace E}
    (hρ : ∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → ρ g = 1) (hv : v = P ∨ v = star P) :
    ∃ (b : Bool) (A' : ClosurePlace), IsPlaceOver A' v ∧
      ∀ {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)},
      ∀ c : Gal(Ω/E) → n → B, c ∈ selmerModule ρ S L B →
        c (idOrConjInv b hA.tameGenerator) = 0 →
        (∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → c g = 0) ∧
        ∀ φ : Gal(Ω/E), IsFrob A P.q φ → c (idOrConjInv b φ) = 0 →
          ∀ g : decompGroup Gal(Ω/E) A', c g = 0 := by
  -- The side `v = P` uses `A`, and the side `v = star P` the conjugate place.
  obtain rfl | rfl := hv
  · refine ⟨true, A, hA, fun {S L} c hc h_gen ↦ ?_⟩
    obtain ⟨h_cocycle, -, -, h_locConst⟩ := mem_selmerModule_iff.1 hc
    have h_unram : ∀ g ∈ inertiaGroup Gal(Ω/E) A, c g = 0 :=
      eq_zero_on_inertiaGroup_of_tameGenerator hB hA hP (MonoidHom.id Gal(Ω/E)) h_cocycle
        (fun g hg ↦ hρ g ⟨v, rfl, A, hA, hg⟩) h_locConst h_gen
    exact ⟨eq_zero_on_inertiaAbove hA hρ h_cocycle h_unram,
      fun φ hφ hφ_zero ↦ eq_zero_on_decompGroup hA h_cocycle h_locConst h_unram hφ hφ_zero⟩
  · -- Argue as in the first case with `c ∘ conjGal`, a cocycle for `ρ ∘ conjGal`.
    refine ⟨false, conjPlace A, hA.conjPlace_star, fun {S L} c hc h_gen ↦ ?_⟩
    obtain ⟨h_cocycle, -, -, h_locConst⟩ := mem_selmerModule_iff.1 hc
    have h_of_inv (g : Gal(Ω/E)) (hg : c (conjGal g)⁻¹ = 0) : c (conjGal g) = 0 := by
      simpa [hg] using cocycle_apply_inv h_cocycle (conjGal g)⁻¹
    have h_conj_unram : ∀ g ∈ inertiaGroup Gal(Ω/E) A, c (conjGal g) = 0 :=
      eq_zero_on_inertiaGroup_of_tameGenerator hB hA hP conjGal (c := c ∘ conjGal)
        (by simp [h_cocycle])
        (fun g hg ↦ hρ _ ⟨star P, rfl, conjPlace A, hA.conjPlace_star, hg.conjPlace_conjGal⟩)
        (h_locConst.comp_continuous continuous_conjGal) (h_of_inv hA.tameGenerator h_gen)
    have h_unram (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) (conjPlace A)) : c g = 0 := by
      simpa using h_conj_unram (conjGal g) (conjGal_mem_inertiaGroup_iff.1 (by simpa using hg))
    exact ⟨eq_zero_on_inertiaAbove hA.conjPlace_star hρ h_cocycle h_unram, fun φ hφ hφ_zero ↦
      eq_zero_on_decompGroup hA.conjPlace_star h_cocycle h_locConst h_unram
        (by simp [hφ.conjPlace_conjGal] : IsFrob (conjPlace A) (star P).q (conjGal φ))
        (h_of_inv φ hφ_zero)⟩

end TameCocycles

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteModule.trivialisedCocycles end GRHReadable.New.DiscreteModule.trivialisedCocycles
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trivialised cocycles and power residue relations at split primes

Let `G` act on a discrete module `V`. A trivialised cocycle is a pair `(f, z)` of a continuous map
`z : G → V` vanishing on `I` and a map `f : X → V` with `g • f x = f (g • x) + z g`; when `X` is
nonempty, `z` is then a cocycle. At split primes off `N`, the values of such cocycles on tame
generators `γ i` of inertia satisfy linear relations.

## Main definitions and results

* `New.DiscreteModule.trivialisedCocycles`: pairs `(f, z)` of a continuous `z : G → V` vanishing on
  `I` and `f : X → V` with `g • f x = f (g • x) + z g`; so `z` is the coboundary of `f x` on the
  stabiliser of `x`.
* `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps`,
  `New.DiscreteModule.trivialisedCocycles.corestrict_mem`: such pairs are built from data at one
  point per orbit, and by corestriction.
* `New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`: the bound `(#V) ^ k` for
  the number of such pairs (`New.DiscreteModule.HasFewCocycles`) passes from the ends of a short
  exact sequence to the middle term.
* `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` (as one conjunction,
  `power_residue_reciprocity`): the `m`-th power residue symbols of the `N`-units of the field of
  `U` give linear relations among these values when `V` is trivial on `U`. If the field of `U` is
  totally complex, solutions of the relations give such cocycles.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of `G`; `New.DiscreteModule.restrictTo` restricts the action to a subgroup.
* `New.Z1`: the `R`-module of continuous 1-cocycles of `ρ`, that is, of continuous maps
  `f : G → M` with `f (g * h) = f g + ρ g (f h)`.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`. The subgroup `U` fixes the `m`-th roots of
  unity, and `m` divides `N`.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U; `fixedSUnitsRep` is the
  action of G / U on them.
* `New.IsTameGeneratorFor`: γ lies in the inertia group of A, and γy/y is the root of unity
  `New.rootPowHom Ω m 1` for some m-th root y of some uniformiser π of K for A.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

/-! ## Cocycles trivialised at places and corestriction -/

/-!
## Power residue relations among values on inertia at split primes

Fix primes `s.v i` off `N` with places `s.valuationSubring i` of `Ω`, Frobenii `s.φ i` in the open
normal subgroup `U` of `G = Gal(Ω/K)`, and tame generators `γ i` of inertia at
`s.valuationSubring i`. We describe the values `z (γ i)` of cocycles `z` that are trivialised above
`N` and infinity and vanish on the inertia `I` at all other primes off `N`.

`New.DiscreteUnits Ω` is `Ωˣ` written additively (as the discrete module `unitsModule G`;
`(unitsModule G).H0` is its `G`-invariants, and `ofBase` maps the units of the fixed field onto
them), so `m • r = y` means `r ^ m = y`, `unitsRep g r - r` is `g r / r`, and `New.rootPowHom Ω m a`
is `ζ ^ a` for a fixed primitive `m`-th root of unity `ζ`, and `cyclotomicCharMod Ω m g` is the
`c : ZMod m` with `g ζ = ζ ^ c`.
-/

namespace New

variable {G K R : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {m N : ℕ} [NeZero m]
  {ι : Type} {U : OpenNormalSubgroup G} {A : ClosurePlace} {v : FinPlace K}
  {V : DiscreteModule R G} [Module (ZMod m) V]
  {I : Set G} (s : IsLargeLevel.SplitPlaces m N I U ι)

open _root_.NumberField _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.DiscreteModule.trivialisedCocycles _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.ZModModule

attribute [local instance low] Fintype.ofFinite

/-- Let `A` lie over a prime `v` not dividing `m`, and let `γ` in the inertia group of `A` move an
`m`-th root of a uniformiser by the primitive root `ζ`. A locally constant map `f` to a group
killed by `m` that is additive on inertia takes there only multiples of `f γ`. -/
lemma IsTameGeneratorFor.exists_apply_eq_nsmul (h : IsPlaceOver A v) (hm : ↑m ∉ v.asIdeal) {γ τ : G}
    (hγ : IsTameGeneratorFor m A γ) (hτ : τ ∈ inertiaGroup G A) {V : Type*} [AddCommGroup V]
    [Module (ZMod m) V] (f : G → V) (hf : IsLocallyConstant f)
    (h_add : ∀ g ∈ inertiaGroup G A, ∀ k ∈ inertiaGroup G A, f (g * k) = f g + f k) :
    ∃ c : ℕ, f τ = c • f γ := by
  obtain ⟨hγ_ine, π, y, hπ, hy, hγy⟩ : γ ∈ inertiaGroup G A ∧ ∃ (π : Kˣ) (y : DiscreteUnits Ω),
      IsUniformiser A π.val ∧ m • y = ↑(DiscreteUnits.ofBase G Ω (Additive.ofMul π)) ∧
        unitsRep γ y - y = (rootPowHom Ω m).val 1 := hγ
  obtain ⟨h_local, -, h_unif⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser G
  let F : inertiaGroup (decompGroup G A) A →* Multiplicative V :=
    .mk' (fun g ↦ .ofAdd (f g)) fun g g' ↦ h_add _ g.prop _ g'.prop
  let γ' : inertiaGroup (decompGroup G A) A := ⟨⟨γ, hγ_ine.1⟩, hγ_ine⟩
  -- `γ` moves the root `y` of the uniformiser by a root of unity of order `m`.
  have h_prim : IsPrimitiveRoot (γ • (y.toMul : Ω) / y.toMul) m := by
    simpa [← hγy, ← IsPrimitiveRoot.coe_units_iff] using isPrimitiveRoot_rootPowHom_one Ω m
  -- So, by the tame theorem, every value of `F` is a power of its value at `γ`.
  obtain ⟨-, tame⟩ := h_local.tame_inertia (h_unif hπ) (h.valuation_natCast_eq_one_iff.2 hm)
    (congrArg Units.val hy) F (hf _).preimage_val.preimage_val fun g ↦ char_nsmul_eq_zero m (f g)
  have h_pow : ∀ g : inertiaGroup (decompGroup G A) A, ∃ c : ℕ, F g = F γ' ^ c :=
    (tame γ').left h_prim
  exact h_pow ⟨⟨τ, hτ.1⟩, hτ⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerRelations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes and their number (Greenberg–Wiles)

Relations are families of additive maps `n i` on `M` such that `∑ i, n i (x (γ i)) = 0` for all
Selmer cocycles `x`, with `γ i` elements at auxiliary split primes. They take the place of the dual
Selmer group.

* `New.selmerZ1.card_mul_pow_le`: a bound for trivialised cocycles gives a bound for Selmer
  cocycles.
* `New.selmerZ1.exists_splitPlaces_frob_mem_coset`, `New.selmerZ1.exists_three_values`: split primes
  with Frobenius elements in given cosets, and trivialised cocycles with given values at them.
* `New.selmerZ1.card_relations_ge`: a lower bound for the number of relations.

Notions from other files:
* `New.DiscreteUnits`: The multiplicative group Ω^×, written additively. Here Ω is an algebraic
  closure of ℚ that contains each `EmbeddedNumberField` K, and a `ClosurePlace` is a finite place of
  Ω.
* `New.unitsRep`: the ℤ-linear representation of `G` on Ω^× (written additively) coming from the
  action of `G` on the field Ω by ring automorphisms.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U: the N-units of Ω that are
  fixed by U.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`: distinct primes `s.v i` not dividing `N`,
  each with a Frobenius element `s.φ i` in `U`, where `U` fixes the `m`-th roots of unity and
  `m ∣ N`. The set `I` is the union of the inertia groups over the other primes not dividing `N`.
* `New.DiscreteModule.trivialisedCocycles`: pairs of f : X → V and continuous z : G → V vanishing on
  I, with g f(g⁻¹x) = f(x) + z(g) for all g, x. Here X is `New.PlaceAboveLevel q`, the places of Ω
  above q and infinity.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

namespace New.selmerZ1

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.New.IsLargeLevel _root_.Submodule _root_.Filter _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Pi _root_.Finset.Pi _root_.NeZero
variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {S : Finset (FinPlace K)} {A : FinPlace K → ClosurePlace}

/-- A prime does not divide two coprime integers. -/
lemma _root_.GRHReadable.New.natCast_notMem_of_coprime {F : Type} [Field F] [NumberField F] {v : FinPlace F}
    {p q : ℕ} (hqp : q.Coprime p) (hq : ↑q ∈ v.1) : ↑p ∉ v.1 := fun hp ↦ by
  obtain ⟨c, d, h_one⟩ : IsCoprime (q : 𝓞 F) p := hqp.cast
  refine (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top ?_
  simpa [h_one] using add_mem (v.1.mul_mem_left c hq) (v.1.mul_mem_left d hp)

end New.selmerZ1
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.DivisibleSelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer modules with divisible coefficients

`O` is a discrete valuation ring and `New.Selmer.DivisibleQuot O` is the module `Frac(O) / O`. For a
matrix-valued function `ρ` on the Galois group `Gal(Ω/E)` of `Ω` over the number field `E`
(`EmbeddedNumberField E`) with entries in `O` and `a ≠ 0`, the Selmer module with coefficients in
`O / a` is identified with the `a`-torsion of the Selmer module with coefficients in `Frac(O) / O`,
so it is no longer than the latter.

## Main definitions and results

* `New.Selmer.comp_mem_selmerModule_iff`, `New.Selmer.selmerModuleMapOfInjective`: an injective map
  of coefficient modules preserves and reflects the Selmer conditions, and so maps Selmer modules
  injectively.
* `New.Selmer.length_torsionBy_selmerModule`: if the map identifies `O / a` with the `a`-torsion of
  the coefficients, the Selmer module with coefficients in `O / a` has the length of the `a`-torsion
  of the other.
* `New.Selmer.divisibleSelmerLength`, `New.Selmer.length_le_divisibleSelmerLength`: the length of
  the Selmer module with coefficients in `Frac(O) / O` (for `E` with `CMFieldWithRoot5040 E`), which
  bounds the lengths of those with coefficients in `O / a`.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles for `ρ` with values in `B ^ n` that are
  unramified outside `S` and obey the linear relations `L`.

## Relation to the literature

Known. The comparison of Selmer groups with coefficients in `O / a` and in `Frac(O) / O` is
standard; here it is immediate, because cocycles are counted and not classes.
-/

noncomputable section

namespace New.Selmer

section SelmerLevels

open _root_.Module _root_.Submodule _root_.GRHReadable.Ideal _root_.Ideal _root_.IsDiscreteValuationRing _root_.LinearMap

variable {O : Type} [CommRing O]
  {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  {B B' : Type} [AddCommGroup B] [Module O B] [AddCommGroup B'] [Module O B']

/-- The value at `g` and `i` of the image of a Selmer cocycle `z` under the map induced by `f` is
`f (z g i)`. -/
lemma selmerModuleMapOfInjective_apply {f : B →ₗ[O] B'} (hf : Function.Injective f)
    (z : selmerModule ρ S L B) (g : Gal(Ω/E)) (i : n) :
    (selmerModuleMapOfInjective ρ S L hf z : Gal(Ω/E) → n → B') g i =
      f ((z : Gal(Ω/E) → n → B) g i) :=
  rfl

/-- An injective map of coefficient modules induces an injective map of Selmer modules. -/
lemma selmerModuleMapOfInjective_injective {f : B →ₗ[O] B'} (hf : Function.Injective f) :
    Function.Injective (selmerModuleMapOfInjective ρ S L hf) := by
  intro z w h_eq
  ext g i
  apply hf
  rw [← selmerModuleMapOfInjective_apply ρ S L hf z, h_eq, selmerModuleMapOfInjective_apply]

/-- If `f` identifies `O / a` (that is, `QuotSpan a`) with the `a`-torsion of `B`, then composition
with `f` maps the Selmer module (cocycles for `ρ` unramified outside `S` that obey the relations
`L`) with coefficients in `O / a` onto the `a`-torsion of the one with coefficients in `B`. -/
lemma range_selmerModuleMapOfInjective {a : O} {f : QuotSpan a →ₗ[O] B}
    (hf : Function.Injective f) (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    (selmerModuleMapOfInjective ρ S L hf).range = torsionBy O (selmerModule ρ S L B) a := by
  ext ⟨y, hy_mem⟩
  constructor
  · rintro ⟨z, hz⟩
    have hz_smul : a • z = 0 := by
      ext g i
      exact smul_quot_eq_zero_of_dvd dvd_rfl _
    rw [mem_torsionBy_iff, ← hz, ← map_smul, hz_smul, map_zero]
  · intro hy
    have hy_smul : a • y = 0 := by simpa [Subtype.ext_iff] using hy
    have h_lift (g : Gal(Ω/E)) (i : n) : ∃ x : QuotSpan a, f x = y g i :=
      h_onto (y g i) (congrFun₂ hy_smul g i)
    choose z hz using h_lift
    have hfz_mem : (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ∈ selmerModule ρ S L B := by
      simpa only [hz] using hy_mem
    refine ⟨⟨z, (comp_mem_selmerModule_iff ρ S L hf).1 hfz_mem⟩, ?_⟩
    ext g i
    rw [selmerModuleMapOfInjective_apply]
    exact hz g i

/-- If `f` identifies `O / a` (that is, `QuotSpan a`) with the `a`-torsion of `B`, then the Selmer
module (cocycles for `ρ` unramified outside `S` that obey the relations `L`, not classes) with
coefficients in `O / a` has the length of the `a`-torsion of the one with coefficients in `B`. -/
lemma length_torsionBy_selmerModule {a : O} {f : QuotSpan a →ₗ[O] B}
    (hf : Function.Injective f) (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    length O (torsionBy O (selmerModule ρ S L B) a) =
      length O (selmerModule ρ S L (QuotSpan a)) := by
  rw [← range_selmerModuleMapOfInjective ρ S L hf h_onto,
    ← (LinearEquiv.ofInjective _ (selmerModuleMapOfInjective_injective ρ S L hf)).length_eq]

end SelmerLevels

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.FrobeniusOrbits
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.HasPrimitiveRoot5040 end GRHReadable.New.HasPrimitiveRoot5040
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frobenius orbits of roots over finite fields and residue fields at self-conjugate places

This file collects arithmetic lemmas on finite fields and on finite places of a CM field `E`. For
`P` irreducible over a finite field with `q` elements and a root `x` of `P` in an extension `K`, the
roots of `P` in `K` are the Frobenius conjugates `x^(q^i)`, `i < deg P`. For a CM field `E` with a
primitive root of unity of order `5040`, a place fixed by conjugation has a norm that is a square,
so places of prime norm are split. The file also contains two summation lemmas.

* `New.FinPlace E`: the finite places `w` of `E`, that is, the nonzero primes of `𝓞 E`; `star w` is
  the complex conjugate of `w`.
* `w.q`: the norm of `w`, that is, the number of elements of its residue field.
* `w.IsSplit`: the statement `star w ≠ w`.

## Main definitions and results

* `New.card_selfAdjoint`: the size of a finite field with an involution that moves `√-1`.
* `New.two_notMem_of_star_eq`: if `E` contains an integer of trace `1` and even norm over its
  maximal real subfield, a place with `star w = w` does not lie above `2`;
  `New.HasPrimitiveRoot5040.isSplit_of_two_mem` is the case of the hypothesis
  `New.HasPrimitiveRoot5040 E`.
* `New.exists_sq_eq_q_of_star_eq`: if moreover `E` contains `√-1`, such a place has norm
  `w.q = r ^ 2` with `r % 4 = 3`; `New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert` is the case
  of the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.finite_prime_q_star_eq`, `New.isSplit_of_q_prime`: all but finitely many places of prime norm
  are moved by the conjugation, and all of them under the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.root_pow_card_pow_eq_self_iff`, `New.root_pow_card_pow_eq_iff_modEq`: `x^(q^n) = x` iff
  `deg P ∣ n`, and `x^(q^a) = x^(q^b)` iff `a ≡ b` modulo `deg P`.
* `New.aroots_eq_frobenius_orbit`, `New.aroots_pow_eq_frobenius_orbit`: with multiplicity, the roots
  of `P` in `K` are the `x^(q^i)` for `i < deg P`, and the roots of `P^j` are the `x^(q^i)` for
  `i < deg (P^j)`.

## Relation to the literature

Known: standard facts on finite fields and on residue fields of CM fields.
-/

/-! ## Integer powers with a sum as exponent -/

/-!
## Residue fields at self-conjugate places of a CM field

A count of the fixed points of an involution of a finite field, applied to the residue fields at
the finite places of a CM field `E` fixed by complex conjugation. If `E` has a primitive root of
unity of order `5040`, its integers contain a square root `i` of `-1` with `star i = -i`, and an `ω`
with `ω + star ω = 1` and `ω * star ω` even.
-/

section InertResidue

open _root_.GRHReadable.Nat _root_.Nat _root_.NumberField _root_.GRHReadable.New _root_.GRHReadable.New.HasPrimitiveRoot5040 _root_.FiniteField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.selfAdjoint

/-- In a CM field `E` only finitely many places of prime norm are fixed by complex conjugation. -/
lemma New.finite_prime_q_star_eq (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    {w : FinPlace E | w.q.Prime ∧ star w = w}.Finite := by
  -- Such a place divides `y - ȳ` for every integer `y` of `E`, as `y` is congruent to a rational
  -- integer, and `y - ȳ ≠ 0` for some `y`.
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, y - star y ≠ 0 := by
    by_contra! h_fixed
    refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x ↦ ?_)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have h_int (z : 𝓞 E) : IsCMField.complexConj E z = z :=
      congrArg (algebraMap (𝓞 E) E) (sub_eq_zero.1 (h_fixed z)).symm
    simp [h_int]
  have h_divisors : {w : FinPlace E | y - star y ∈ w.asIdeal}.Finite := by
    simp [← dvd_span_singleton, finite_factors, hy]
  refine h_divisors.subset fun w ⟨hq_prime, hw⟩ ↦ ?_
  have : Fact w.q.Prime := ⟨hq_prime⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n • (1 : 𝓞 E ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal y :=
    mem_zmultiples_of_prime_card (p := w.q)
      (by rw [FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]) one_ne_zero
  have h_mem : y - n ∈ w.asIdeal := Ideal.Quotient.eq.1 (by simp [← hn])
  have h_star_mem : star (y - n) ∈ w.asIdeal := mem_star_place.1 (by rwa [hw])
  simpa using w.asIdeal.sub_mem h_mem h_star_mem

end InertResidue

/-! ## Frobenius on the roots of polynomials over a finite field -/

/-! ## Sums over `ℤ/N` for `N` prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.AuxiliaryPrimes
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auxiliary primes, anticyclotomic characters, slopes and ties

The setting is a CM field `E` and anticyclotomic characters of `Gal(Ω/E)` with values in `ℤ/q`. The
file defines data at auxiliary primes and sets of auxiliary primes. Chebotarev's theorem yields
auxiliary primes carrying such data.

## Main definitions and results

* `New.IsAuxPrimeDataAt`: a prime `P ≠ P̄` of norm `≡ 1 mod q` outside `T`, with a Frobenius
  element, a generator of tame inertia and a character to `ℤ/q` that comes from an idele class
  character of level `P` (`New.IsFromU1`).
* `New.IsAuxiliary`: finite sets of primes of prime norm, disjoint from their conjugates, with
  neither the primes nor their conjugates in `S`.
* `New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots`: a Galois character that sends the tame
  generator above a prime `P` to the generator `1 ∈ ℤ/q` and comes from an idele class character of
  level `P`.
* `New.Selmer.exists_isAuxPrimeDataAt`: an auxiliary prime `P` of `E` of prime norm with data
  `New.Selmer.AuxPrimeData`. These include a Frobenius element close to a given element of the
  normal closure of the inertia groups at the places of a finite set `R` outside `S ∪ S̄` and not
  above `ℓ`, and a character of `Gal(Ω/E)` to `ℤ/ℓ^N` that is trivial at this Frobenius element. The
  data satisfy `New.IsAuxPrimeDataAt` for every `T` contained in `S ∪ {v ∣ ℓ}`.
* `New.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes with their data (place, tame generator
  `γ = tameGenerator`, Frobenius `φ = frob`, character, slopes) and a first prime `P₀`.
* `New.Selmer.tieRelations`: the relations `z γ = s • z φ` imposed on cocycles at the primes of `J`
  and their conjugates.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver.tameGenerator`: a chosen generator of tame inertia at a place above `w`, as an
  element of the inertia group.
* `New.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` and `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

/-!
## Auxiliary prime data and auxiliary sets of primes
-/

/-!
## An anticyclotomic character ramified at a new prime with prescribed Frobenius

`P` comes from Chebotarev's theorem so that, for a suitable finite set `T` of places, all `T`-units
are `ℓ^N`-th powers modulo `P`. The discrete logarithm at `P` then descends to idele classes.
-/

section AnticyclotomicChar

open _root_.NeZero _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Valued _root_.Multiplicative
open scoped _root_.Pointwise

/-- A discrete logarithm at `P`: let `P.q = 1 + q * k` be prime and let the residue of the local
unit `u` generate the units of the residue field. Then some character of `E_Pˣ` to `ℤ/q` sends `u`
to the generator `1` and is trivial on every `t` with `t ≡ 1` or `t ^ k ≡ 1` modulo `P`. -/
lemma New.Selmer.exists_discreteLog {E : Type*} [Field E] [NumberField E] {P : FinPlace E}
    {q k : ℕ} (hp : P.q.Prime) (hk : P.q = 1 + q * k) {u : (LocField P)ˣ}
    (hu : u ∈ (LocInt P).unitGroup)
    (h_gen : ∀ z : (IsLocalRing.ResidueField (LocInt P))ˣ,
      z ∈ zpowers ((LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩)) :
    ∃ lg : (LocField P)ˣ →* Multiplicative (ZMod q),
      lg u = ofAdd 1 ∧
      (∀ t : (LocField P)ˣ, v (t.val - 1) < 1 → lg t = 1) ∧
      ∀ t : (LocField P)ˣ, v ((t ^ k).val - 1) < 1 → lg t = 1 := by
  set g : (IsLocalRing.ResidueField (LocInt P))ˣ := (LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩
  have hu_unit : v u.val = 1 := (v.mem_unitGroup_iff _ u).mp hu
  have h_unit_mem (t : (LocField P)ˣ) :
      t * uniformizer P ^ (v t.val).log ∈ (LocInt P).unitGroup := by
    refine (v.mem_unitGroup_iff ..).mpr ?_
    have h_cancel : v t.val * WithZero.exp (-(v t.val).log) = 1 := by
      rw [WithZero.exp_neg, WithZero.exp_log (by simp), mul_inv_cancel₀ (by simp)]
    simpa [v_uniformizer, ← WithZero.exp_zsmul] using h_cancel
  -- `unitPart` divides out the power of the uniformizer; `residueUnit` is the residue of the result
  let unitPart : (LocField P)ˣ →* (LocInt P).unitGroup :=
    .mk' (fun t ↦ ⟨t * uniformizer P ^ (v t.val).log, h_unit_mem t⟩) <| by
      intro t t'
      have h_log : (v (t * t').val).log = (v t.val).log + (v t'.val).log := by simp
      ext1
      simp only [Subgroup.coe_mul, h_log, zpow_add]
      exact mul_mul_mul_comm ..
  let residueUnit : (LocField P)ˣ →* (IsLocalRing.ResidueField (LocInt P))ˣ :=
    (LocInt P).unitGroupToResidueFieldUnits.comp unitPart
  have h_residue_one (t : (LocField P)ˣ) (ht : v (t.val - 1) < 1) : residueUnit t = 1 := by
    have ht_unit : v t.val = 1 := by simpa using v.map_one_add_of_lt ht
    exact Units.ext (residue_eq_iff_valuation_sub_lt_one.mpr (by simpa [unitPart, ht_unit]))
  have h_order : orderOf g = q * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers h_gen, card_units, ← tsub_eq_of_eq_add_rev hk,
      ← card_ResField P]
    rfl
  have h_order_dvd : orderOf (ofAdd (1 : ZMod q)) ∣ orderOf g := by simp [h_order]
  -- `lg` is `residueUnit` followed by the character of the residue units that sends `g` to `1`
  let lg : (LocField P)ˣ →* Multiplicative (ZMod q) :=
    (monoidHomOfForallMemZpowers h_gen h_order_dvd).comp residueUnit
  have hlg_u : lg u = ofAdd 1 := by simp [lg, residueUnit, unitPart, hu_unit, g]
  refine ⟨lg, hlg_u, fun t ht ↦ by simp [lg, h_residue_one t ht], fun t ht ↦ ?_⟩
  -- `residueUnit t = g ^ e` has `k`-th power `1`, so the order `q * k` of `g` divides `e * k`
  obtain ⟨e, he⟩ : ∃ e : ℤ, g ^ e = residueUnit t := h_gen (residueUnit t)
  have h_residue_pow : residueUnit t ^ k = 1 := by simpa using h_residue_one _ ht
  have h_dvd : (q * k : ℤ) ∣ e * k := by
    simpa [← he, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, h_order]
      using h_residue_pow
  have hk_ne : k ≠ 0 := fun h ↦ hp.one_lt.ne' (by simpa [h] using hk)
  have hq_dvd : (q : ℤ) ∣ e := Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.2 hk_ne) h_dvd
  simpa [lg, ← he, ← orderOf_dvd_iff_zpow_eq_one] using hq_dvd

/-- Let `σ` be a Frobenius at a place above `P`, with `P.q = 1 + n * k`. If `σ` fixes an `n`-th root
of a `T`-unit `u`, where `P ∉ T`, then `u ^ k ≡ 1` modulo `P`. -/
lemma New.Selmer.valuation_pow_sub_one_lt_one_of_isFrob {E : Type*} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    {A : ClosurePlace} {P : FinPlace E} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    {n k : ℕ} [NeZero n] (hk : P.q = 1 + n * k) {T : Set (FinPlace E)} (hPT : P ∉ T) {u : Eˣ}
    (hu : u ∈ T.unit E) {y : Ω} (hy : y ^ n = algebraMap E Ω u) (hy_fix : σ • y = y) :
    v ((ideleAt P (principalIdele u) ^ k).val - 1) < 1 := by
  have hy_unit : A y = 1 := by
    simpa [ne, ← hy, valuationVia] using hA.valuationVia_eq_one_iff.mpr (hu P hPT)
  -- `y = σ y ≡ y ^ P.q = y * u ^ k`, and `y` is a unit at `A`
  have h_cong : A (algebraMap E Ω (u ^ k - 1)) < 1 := by
    have h_res : A (y - y * algebraMap E Ω (u : E) ^ k) < 1 := by
      simpa [hy_fix, hk, hy, pow_add, pow_mul] using hσ.2 y hy_unit.le
    simpa [hy_unit, ← mul_one_sub, Valuation.map_sub_swap] using h_res
  change v ((algebraMap E (LocField P) u) ^ k - 1) < 1
  simpa using (v_algebraMap_eq_valuation _).trans_lt (hA.isEquiv.lt_one_iff_lt_one.mp h_cong)

/-- Let the principal ideles and the `T`-ideles (those that are units off `T`) generate all finite
ideles. A continuous character `lg` of `E_Pˣ` that kills the `T`-units extends to a continuous
character of the idele classes which on `T`-ideles is `lg` of the component at `P`. -/
lemma New.Selmer.exists_ideleClassChar_of_local {E : Type*} [Field E] [NumberField E]
    {T : Set (FinPlace E)} (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {P : FinPlace E}
    {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] {lg : (LocField P)ˣ →* C}
    (hlg_cont : Continuous lg) (hlg_unit : ∀ x ∈ T.unit E, lg (ideleAt P (principalIdele x)) = 1) :
    ∃ θ : (𝔸f E)ˣ →* C,
      Continuous θ ∧
      (∀ x : Eˣ, θ (principalIdele x) = 1) ∧
      ∀ a ∈ idelesUnitOff T, θ a = lg (ideleAt P a) := by
  -- the `T`-ideles map onto the idele classes with kernel the `T`-units, so `lg` at `P` descends
  let cls : (𝔸f E)ˣ →* (𝔸f E)ˣ ⧸ principalIdele.range := mk' principalIdele.range
  let π : idelesUnitOff T →* (𝔸f E)ˣ ⧸ principalIdele.range := cls.domRestrict (idelesUnitOff T)
  have hπ : Function.Surjective π :=
    range_eq_top.mp (comap_injective (mk'_surjective _) (by simpa [π, cls] using h_gen))
  let lgT : idelesUnitOff T →* C := (lg.comp (ideleAt P)).domRestrict (idelesUnitOff T)
  have h_ker : π.ker ≤ lgT.ker := by
    rintro ⟨a, ha⟩ h1
    obtain ⟨x, rfl⟩ : a ∈ principalIdele.range := (eq_one_iff a).mp h1
    exact hlg_unit x (principalIdele_mem_idelesUnitOff.mp ha)
  let η : (𝔸f E)ˣ ⧸ principalIdele.range →* C := π.liftOfSurjective hπ ⟨lgT, h_ker⟩
  let θ : (𝔸f E)ˣ →* C := η.comp cls
  have hθ_rat (x : Eˣ) : θ (principalIdele x) = 1 := by
    simp [θ, show cls (principalIdele x) = 1 from (eq_one_iff _).mpr ⟨x, rfl⟩]
  have hθ (a : (𝔸f E)ˣ) (ha : a ∈ idelesUnitOff T) : θ a = lg (ideleAt P a) := by
    change η (π ⟨a, ha⟩) = lgT ⟨a, ha⟩
    exact π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨lgT, h_ker⟩ ⟨a, ha⟩
  -- `θ` agrees with `lg` at `P` on the open group of `T`-ideles
  have hθ_cont_on : ContinuousOn θ (SetLike.coe (idelesUnitOff T)) :=
    (hlg_cont.comp_continuousOn (by fun_prop)).congr hθ
  exact ⟨θ, continuous_of_continuousAt_one _
    (hθ_cont_on.continuousAt ((isOpen_idelesUnitOff T).mem_nhds (one_mem _))), hθ_rat, hθ⟩

/-- Let `E` be a CM field, `Ω` the algebraic closure of `ℚ` containing it, and `T` a set of finite
places such that the ideles that are units off `T` (the `T`-ideles) and the principal ideles
generate all finite ideles. Let `P ∉ T`, `P ≠ P̄`, have prime norm `1 + q * k`, and let a Frobenius
`σ` at a place `A` over `P` fix a `q`-th root of each element of a finite set `s` that generates the
`T`-units. Then there is a continuous character `χ` of `Gal(Ω/E)` with values in `ℤ/q` that takes
the value `1` at `hA.tameGenerator`, the generator of tame inertia at `A` fixed in
`New.IsPlaceOver.tameGenerator`. It satisfies `χ (Art x) = θ (x / x̄)` for the Artin map `Art` and a
character `θ` of the finite ideles that is trivial on `Eˣ` and on the `T`-ideles congruent to `1` at
`P`. -/
lemma New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {q k : ℕ} [NeZero q] {T : Set (FinPlace E)}
    (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {s : Finset (Additive (T.unit E))}
    (hs : Submodule.span ℤ (s : Set (Additive (T.unit E))) = ⊤) {P : FinPlace E}
    (hp : P.q.Prime) (hk : P.q = 1 + q * k) (hPT : P ∉ T) (hP_ne_star : star P ≠ P)
    {A : ClosurePlace} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    (h_fix : ∀ u ∈ s, ∃ y : Ω, y ^ q = algebraMap E Ω (u.toMul : Eˣ) ∧ σ • y = y) :
    ∃ (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q)),
      Continuous χ ∧
      χ hA.tameGenerator = ofAdd 1 ∧
      (∀ x : Eˣ, θ (principalIdele x) = 1) ∧
      (∀ a ∈ idelesUnitOff T, v ((ideleAt P a).val - 1) < 1 → θ a = 1) ∧
      ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = θ (x / star x) := by
  -- The discrete logarithm at `P` kills the `T`-units, so extends to a character `θ` of the idele
  -- classes; the existence theorem turns `θ (x / star x)` into a Galois character.
  obtain ⟨u₀, hu₀_mem, hu₀_art, hu₀_gen, hu₀_unit⟩ := hA.exists_isTameUnit
  obtain ⟨lg, hlg_u₀, hlg_one, hlg_pow⟩ := exists_discreteLog hp hk hu₀_mem hu₀_gen
  have hlg_gen (u : Additive (T.unit E)) (hu : u ∈ s) :
      lg (ideleAt P (principalIdele u.toMul)) = 1 := by
    obtain ⟨y, hy, hy_fix⟩ := h_fix u hu
    exact hlg_pow _ (valuation_pow_sub_one_lt_one_of_isFrob hA hσ hk hPT u.toMul.property hy hy_fix)
  let lgT : T.unit E →* Multiplicative (ZMod q) :=
    (lg.comp (ideleAt P)).comp (principalIdele.domRestrict (T.unit E))
  have h_ker : lgT.ker.toAddSubgroup.toIntSubmodule = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact Submodule.span_le.2 hlg_gen
  have hlg_unit (x : Eˣ) (hx : x ∈ T.unit E) : lg (ideleAt P (principalIdele x)) = 1 :=
    Submodule.eq_top_iff'.1 h_ker (Additive.ofMul ⟨x, hx⟩)
  -- `lg.ker` is open, as it contains all powers with exponent its finite index
  have hlg_cont : Continuous lg :=
    .of_isOpen_ker lg (isOpen_of_forall_pow_mem index_ne_zero_of_finite lg.ker.pow_index_mem)
  obtain ⟨θ, hθ_cont, hθ_rat, hθ⟩ := exists_ideleClassChar_of_local h_gen hlg_cont hlg_unit
  let θ' : (𝔸f E)ˣ →* Multiplicative (ZMod q) := θ.comp (.id _ / starMulAut.toMonoidHom)
  have hθ'_rat (x : Eˣ) : θ' (principalIdele x) = 1 := by
    have h_conj : star (principalIdele x) = principalIdele (star x) := by
      ext1
      simp [principalIdele]
    change θ (principalIdele x / star (principalIdele x)) = 1
    rw [h_conj, ← map_div, hθ_rat]
  obtain ⟨χ, hχ_cont, hχ⟩ := exists_comp_artinMap Gal(Ω/E) θ'
    (hθ_cont.comp (continuous_id.div' continuous_star)) hθ'_rat
  refine ⟨χ, θ, hχ_cont, ?_, hθ_rat, fun a ha ha_one ↦ (hθ a ha).trans (hlg_one _ ha_one), hχ⟩
  -- the tame generator is the Artin symbol of `u₀` at `P`; its conjugate has component `1` at `P`
  have h_art : artinMap Gal(Ω/E) (locIdele P u₀) = hA.tameGenerator.1 := by
    rw [artinMap_locIdele, hA.artinAt_eq_of_localArtin_eq hu₀_art]
  have h_conj_mem : star (locIdele P u₀) ∈ idelesUnitOff T := by
    rw [star_locIdele]
    exact locIdele_mem_idelesUnitOff (by simpa using hu₀_unit)
  have hθ_conj : θ (star (locIdele P u₀)) = 1 := by
    rw [hθ _ h_conj_mem]
    simp [star_locIdele, hP_ne_star.symm]
  rw [hχ _ _ h_art]
  change θ (locIdele P u₀ / star (locIdele P u₀)) = ofAdd 1
  rw [map_div, hθ_conj, div_one, hθ _ (locIdele_mem_idelesUnitOff hu₀_unit)]
  simpa using hlg_u₀

/-- Let `q` be a unit at all places off `T`, let the places of `R` lie off `T`, and let `y x` be a
`q`-th root of `x`. Then an element of the normal closure of the inertia groups above `R` fixes the
`q`-th roots of unity and the roots `y u` of each element `u` of a set `s` of `T`-units. -/
lemma New.Selmer.mem_ker_inf_stabilizer_of_mem_normalClosure {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    {q : ℕ} [NeZero q] {T R : Set (FinPlace E)} (hRT : ∀ w ∈ R, w ∉ T)
    (hq : ∀ (w : FinPlace E) (A : ClosurePlace), w ∉ T → IsPlaceOver A w → A (q : Ω) = 1)
    {y : E → Ω} (hy : ∀ x : E, y x ^ q = algebraMap E Ω x) (s : Finset (Additive (T.unit E)))
    {z : Gal(Ω/E)} (hz_mem : z ∈ normalClosure (inertiaAbove R)) :
    z ∈ (cyclotomicCharMod Ω q).ker ⊓
      ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y (u.val.toMul : Eˣ)) := by
  let U : Subgroup Gal(Ω/E) :=
    (cyclotomicCharMod Ω q).ker ⊓ ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y (u.val.toMul : Eˣ))
  -- the inertia groups in question lie in `U` together with all their conjugates
  have h_ine : inertiaAbove R ⊆ U.normalCore := by
    rintro g ⟨w, hw, A, hA, hg⟩ b
    have hA_conj : IsPlaceOver (b • A) w := hA.smul b
    have hq_unit : (b • A) (q : Ω) = 1 := hq w _ (hRT w hw) hA_conj
    refine ⟨cyclotomicCharMod_eq_one_of_mem_inertiaGroup (hg.conj b) hq_unit,
      mem_iInf.2 fun u ↦ ?_⟩
    -- `u` is a unit at `w`, so inertia above `w` fixes its `q`-th roots
    have hu_unit : w.valuation E (u.val.toMul : Eˣ) = 1 := u.val.toMul.property w (hRT w hw)
    exact Cohomology.inertia_fixes_root_of_unit (hg.conj b) hq_unit (hy _)
      (hA_conj.valuationVia_eq_one_iff.2 hu_unit) (by simp)
  exact U.normalCore_le (U.normalCore.normalClosure_le_normal h_ine hz_mem)

/-- Chebotarev gives auxiliary primes with prescribed Frobenius. Let `E` be a CM field in `Ω`, the
algebraic closure of `ℚ`, `ℓ` a prime (`New.ThePrime`), `S` and `R` finite sets of places of `E`,
and `W` a neighbourhood of an element `z` of the normal closure of the inertia groups at the places
of `R` that are outside `S ∪ S̄` and not above `ℓ`. Then there are a prime `P ∉ R ∪ R̄` of prime
norm and data `auxData`, made of a place `place` of `Ω`, elements `tameGenerator` and `frob` of
`Gal(Ω/E)` and a `character` to `ℤ / ℓ ^ N`, such that (a) `frob ∈ W` and `character` is trivial at
`frob`, and (b) `New.IsAuxPrimeDataAt` holds for every `T ⊆ S ∪ {v ∣ ℓ}`. -/
lemma New.Selmer.exists_isAuxPrimeDataAt {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {ℓ : ℕ}
    [ThePrime ℓ] (N : ℕ) (S : Finset (FinPlace E)) {R : Set (FinPlace E)} (hR_fin : R.Finite)
    {z : Gal(Ω/E)} {W : Set Gal(Ω/E)}
    (hz_mem : z ∈ normalClosure (inertiaAbove (R \ (Set.conjClosure S ∪ placesDividing E ℓ))))
    (hW : W ∈ nhds z) :
    ∃ P : FinPlace E, P ∉ R.conjClosure ∧
      P.q.Prime ∧
      ∃ auxData : AuxPrimeData E (ℓ ^ N),
        -- (a)
        auxData.frob ∈ W ∧ auxData.character auxData.frob = 1 ∧
        -- (b)
        ∀ T : Set (FinPlace E), T ⊆ ↑S ∪ placesDividing E ℓ → IsAuxPrimeDataAt T P auxData := by
  -- Take a finite `T` containing `S`, its conjugate and the places above `ℓ`, but no other place of
  -- `R`, whose ideles map onto the idele classes. The open group `U` fixing the `ℓ ^ N`-th roots of
  -- the `T`-units contains `z`; Chebotarev gives `P` with its Frobenii in `U` and in `W`. This
  -- gives the character `χ`; correct the Frobenius by tame inertia so that `χ` is trivial at it.
  obtain ⟨T, hT, hST, hRT, h_gen⟩ :=
    exists_sup_idelesUnitOff_eq_top (↑S ∪ placesDividing E ℓ).toFinite.conjClosure R hR_fin
  -- `ℓ` is a unit above the places off `T`
  have hℓ {w : FinPlace E} {A : ClosurePlace} (hw : w ∉ T) (hA : IsPlaceOver A w) :
      A (ℓ ^ N : ℕ) = 1 := by
    have hℓw : ↑ℓ ∉ w.asIdeal := fun h ↦ hw (hST (.inl (.inr h)))
    simp [hA.valuation_natCast_eq_one_iff, hℓw]
  -- the `T`-units are finitely generated, say by `s`
  obtain ⟨h_finite, -⟩ := SUnit.dirichlet_unit_theorem (K := E) hT
  obtain ⟨s, hs⟩ : ∃ s : Finset (Additive (T.unit E)),
      Submodule.span ℤ (s : Set (Additive (T.unit E))) = ⊤ := h_finite.fg_top
  have h_root (x : E) : ∃ y : Ω, y ^ ℓ ^ N = algebraMap E Ω x :=
    Variety.IsAbsIntegrallyClosed.exists_pow_eq (ℓ ^ N) (algebraMap E Ω x)
  choose y hy using h_root
  -- `U` fixes the roots of unity of order `ℓ ^ N` and the roots of the generators of the `T`-units
  let U : Subgroup Gal(Ω/E) :=
    (cyclotomicCharMod Ω (ℓ ^ N)).ker ⊓
      ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y (u.val.toMul : Eˣ))
  have hU_open : IsOpen (SetLike.coe U) := isOpen_ker_cyclotomicCharMod.1.inter
    (by simp [isOpen_iInter_of_finite, stabilizer_isOpen_of_isIntegral])
  -- the inertia groups in question sit at places off `T`, so `z` lies in `U`
  have hz : z ∈ U := by
    refine mem_ker_inf_stabilizer_of_mem_normalClosure ?_ (fun _ _ ↦ hℓ) hy s hz_mem
    rintro w ⟨hwR, hw⟩ hwT
    have hw_conj : w ∈ (↑S ∪ placesDividing E ℓ).conjClosure := hRT w hwR hwT
    simp_all
  -- Chebotarev: `P ≠ P̄` off `T ∪ R ∪ R̄` of prime norm, `A` over `P` and a Frobenius `σ` at `A`;
  -- every Frobenius at `A` lies in `U` and has `W` as a neighbourhood (`h_frob`)
  obtain ⟨P, hP, hp, A, hA, σ, ⟨⟨hσ_cyc, hσ_root⟩, -⟩, hσ, h_frob⟩ := chebotarev
    (hU_open.inter (isOpen_setOfPred_eventually_nhds (p := (· ∈ W)))) ⟨z, hz, hW⟩
    ((hT.union hR_fin.conjClosure).union (finite_prime_q_star_eq E))
  have hPT : P ∉ T := fun h ↦ hP (.inl (.inl h))
  have hP_ne_star : star P ≠ P := fun h ↦ hP (.inr ⟨hp, h⟩)
  -- `σ` fixes the roots of unity, so the norm of `P` is `1` modulo `ℓ ^ N`
  have h_norm : P.q ≡ 1 [MOD ℓ ^ N] := (hσ.mem_ker_cyclotomicCharMod_iff (hℓ hPT hA)).1 hσ_cyc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.q = 1 + ℓ ^ N * k := (modEq_iff_exists_eq_add hp.pos).1 h_norm.symm
  obtain ⟨χ, θ, hχ_cont, hχ_tg, hθ_rat, hθ_one, hχ⟩ :=
    exists_anticyclotomicChar_of_frob_fixes_roots h_gen hs hp hk hPT hP_ne_star hA hσ
      fun u hu ↦ ⟨y (u.toMul : Eˣ), hy _, mem_iInf.1 hσ_root ⟨u, hu⟩⟩
  -- multiply `σ` by a power of the tame generator to get a Frobenius `τ` at which `χ` is trivial
  let τ : Gal(Ω/E) := σ * hA.tameGenerator.1 ^ (χ σ⁻¹).toAdd.val
  have hτ : IsFrob A P.q τ := by simpa using hσ.mul_iff.2 (pow_mem hA.tameGenerator.2 _)
  have hχτ : χ τ = 1 := by simp [τ, hχ_tg, ← ofAdd_nsmul]
  obtain ⟨-, hτW⟩ := h_frob τ hτ
  have hχ_lc : IsLocallyConstant χ := fun V ↦ hχ_cont.isOpen_preimage V (isOpen_discrete V)
  refine ⟨P, fun h ↦ hP (.inl (.inr h)), hp, ⟨A, hA.tameGenerator, τ, χ⟩, hτW.self_of_nhds, hχτ,
    fun T' hT' ↦ ?_⟩
  have hT'T : T'.conjClosure ⊆ T :=
    (Set.union_subset_union hT' (Set.preimage_mono hT')).trans hST
  refine ⟨⟨hχ_lc, θ, hθ_rat, fun a ha ha_one ↦ ?_, hχ⟩, h_norm, hA, hτ,
    fun h ↦ hPT (hT'T (.inl h)), hP_ne_star, hA.tameGenerator.2, hχ_tg, rfl⟩
  -- an idele that is a unit off `T'.conjClosure ⊆ T` and `≡ 1` at `P` is killed by `θ`
  exact hθ_one a (idelesUnitOff_mono hT'T ha) (ha_one P ⟨rfl, fun h ↦ hPT (hT'T h)⟩)

end AnticyclotomicChar

/-!
## Auxiliary primes with slopes, and ties

Statements about a prime and its conjugate are indexed by `b : Bool` through `New.idOrConjInv`.

* `New.Selmer.pointChar`: the character `g ↦ ∏ j, y j ^ h j g` for `q`-th roots of unity `y j`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.SelmerData
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer data, tied Selmer groups and classes as functions

A lattice `T` is given by matrices `ρ g` over `O`, and `W = (O / a) ^ n` is its reduction modulo
`a`. The datum includes an element `γ_*` of the Galois group that acts on `T` by a scalar `ζ_*`
with `ζ_* ^ 2 - 1` a unit. A class in `H¹(E, W)` is identified with its cocycle that vanishes at
`γ_*`.

* `New.Selmer.SelmerDatum`: a lattice with modules `Z_w` of local cocycles above `ℓ`;
  `New.Selmer.SelmerDatum.β` is the sum of a global term and local terms.
* `New.Selmer.SelmerDatum.localRelations`,
  `New.Selmer.SelmerDatum.length_localCocycles_le_finrank_mul`: the linear relations that hold on
  the `Z_w`, and the length of the local cocycles that obey them.
* `New.Selmer.SelmerDatum.tiedSelmer`: the classes with ties at auxiliary primes.
* `New.Selmer.IsNewAuxiliaryPrime`: the primes that may be added.
* `New.Selmer.SelmerDatum.sahGroup`, `New.Selmer.SelmerDatum.span_image_sahGroup_eq_top`: the group
  `H` generated by commutators with `γ_*` and `γ_*^c`, on which classes are detected.
* `New.Selmer.congruenceTerm_le`: a bound for the global term from one element that acts by scalars.

Notions from other files:
* `New.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes ("tied primes") with places, Frobenius
  elements `φ`, tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, and a first prime
  `P₀ ∈ J`.
* `New.IsAuxPrimeDataAt`: for auxiliary data at a prime `P`, says that they consist of a place
  over `P`, a Frobenius, the tame generator `γ` and a character with value `1` at `γ` that is
  unramified outside `P` and its conjugate and kills the decomposition groups above a given set.
* `New.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

Known result: Sah's lemma, by which cocycles vanishing at an element that acts by a scalar `ζ` with
`ζ - 1` a unit are detected on commutators.

See `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

namespace New.Selmer

namespace SelmerDatum

open _root_.IsDiscreteValuationRing _root_.Module _root_.Matrix.Module

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

lemma isUnit_ζ_sub_one : IsUnit (T.ζ - 1) :=
  isUnit_of_mul_isUnit_right (x := T.ζ + 1)
    (by simpa [sq, mul_self_sub_one] using T.isUnit_sq_sub_one)

/-- The members of a tied Selmer group, which are cocycles with values in `(O / a) ^ n`, vanish at
the element `γ_*` of `T`: this is one of the defining relations. -/
lemma apply_γ_eq_zero {ι : Type} {q : ℕ} {R J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E q × (ι → O)} {i : ι} {a : O}
    {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a) : z T.γ = 0 := by
  obtain ⟨-, -, h_obey, -⟩ := mem_selmerModule_iff.1 hz
  simpa using mem_obeying.1 h_obey (Finsupp.single T.γ 1) (by simp [classRelations])

end SelmerDatum

section Values

/-! ### Values at conjugate elements, and Selmer cocycles -/

open _root_.Matrix.Module

variable {E n O B : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [CommRing B] [Algebra O B]

lemma evalConjPair_apply (g : Gal(Ω/E)) (z : Gal(Ω/E) → n → B) (p : Bool × n) :
    evalConjPair (O := O) g z p = z (idOrConjInv p.1 g) p.2 := rfl

/-- Let `z ∈ selmerModule ρ S L B`: a locally constant cocycle that is unramified outside `S` and
obeys the relations `L`. If `S ⊆ P ∪ Q` and `K ⊆ L`, then `z` is a Selmer cocycle (`New.selmerZ1`)
for the following conditions: unramified outside `P ∪ Q`, and for each `v ∈ P` the restriction to
the decomposition group at the chosen place `A v` is that of a cocycle obeying `K`
(`localCocycles`). -/
lemma mem_selmerZ1_of_mem_selmerModule {E n O B : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] [Fintype n] [CommRing O] [CommRing B] [Algebra O B] [DecidableEq n]
    [TopologicalSpace B] [DiscreteTopology B] {ρ : Gal(Ω/E) →* Matrix n n O}
    {S P Q : Set (FinPlace E)} {K L : Set (Gal(Ω/E) →₀ Matrix n n O)} {z : Gal(Ω/E) → n → B}
    {A : FinPlace E → ClosurePlace} {hρ : Continuous (Function.uncurry
      fun (g : Gal(Ω/E)) (b : n → B) ↦ actionRep O (n → B) ρ g b)}
    (hz : z ∈ selmerModule ρ S L B) (hKL : K ⊆ L) (hS : S ⊆ P ∪ Q) :
    z ∈ selmerZ1 (.of (actionRep O (n → B) ρ) hρ) P A
      (fun v : FinPlace E ↦ localCocycles ρ K (A v) B) Q := by
  -- `z` is unramified outside `S`, hence outside `P ∪ Q`.
  obtain ⟨h_cocycle, h_unram, -, h_const⟩ :=
    mem_selmerModule_iff.1 (mem_selmerModule_of_subset hz .rfl hS)
  refine ⟨⟨⟨h_const.continuous, h_cocycle⟩, h_unram⟩, fun v _ ↦ ?_, fun g hg ↦ ?_⟩
  · exact ⟨z, mem_selmerModule_of_subset hz hKL (Set.subset_univ S), rfl⟩
  · -- `E` is totally complex, so there is no complex conjugation in `Gal(Ω/E)`.
    exact (IsComplexConj.false_of_isTotallyComplex hg).elim

end Values

section Eligible

/-! ### New auxiliary primes -/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.GRHReadable.Set _root_.Set

variable {ℓ : ℕ} {E ι O : Type} [Field E]
  [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {S₀ J : Finset (FinPlace E)} {N : ℕ}
  {P₀ : FinPlace E} {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped _root_.Classical in
/-- Let `J` be a set of tied primes (`IsTiedPrimes`): primes of `E` outside `S₀`, no one of them
conjugate to another or to itself. Then for `v, w ∈ J` the character of `w` takes the value
`1 ∈ ℤ / ℓ ^ N` at the tame generator of `v` if `w = v`, and the value `0` otherwise. -/
lemma IsTiedPrimes.character_tameGenerator_eq_ite (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {v : FinPlace E} (hv : v ∈ J) (w : FinPlace E) (hw : w ∈ J) :
    (x w).1.character (x v).1.tameGenerator = if w = v then Multiplicative.ofAdd 1 else 1 := by
  obtain ⟨h_inertia, h_char, -⟩ := (hJ.isAuxPrimeDataAt v hv).tame_gen
  split_ifs with h_eq
  · rw [h_eq, h_char]
  · -- The character of `w` is unramified at `v`, as `v` is neither `w` nor its conjugate.
    have h_notMem : v ∈ (Set.conjClosure ({w} : Set (FinPlace E)))ᶜ := by
      grind [IsAuxiliary, star_star, hJ.auxiliary]
    exact (hJ.isAuxPrimeDataAt w hw).eq_one_of_mem_inertiaAbove _
      ⟨v, h_notMem, (x v).1.place, (hJ.isAuxPrimeDataAt v hv).isPlaceOver, h_inertia⟩

open scoped _root_.Classical in
/-- A new auxiliary prime `P` with data `l` may be added to a set `J` of tied primes, with slope `t`
for datum `i` and slope `0` for the other data: the result is again a set of tied primes with first
prime `P₀`. -/
lemma IsTiedPrimes.insert_of_isNewAuxiliaryPrime [DecidableEq ι]
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {i : ι} {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (t : O) :
    IsTiedPrimes ℓ S₀ V W N P₀ (insert P J) (Function.update x P (l, Pi.single i t)) := by
  have h_old (v : FinPlace E) (hv : v ∈ J) : Function.update x P (l, Pi.single i t) v = x v :=
    Function.update_of_ne (ne_of_mem_of_not_mem hv hl.notMem) _ _
  -- The new character kills the decomposition groups at the old primes other than `P₀`.
  have h_split (v : FinPlace E) (hv : v ∈ J) (hv' : v ≠ P₀) : l.character (x v).1.frob = 1 :=
    (hl.anticyclotomic (J.erase P₀) subset_union_left).eq_one_of_mem_decompGroup (by simp [hv, hv'])
      (hp.isAuxPrimeDataAt v hv).isPlaceOver (hp.isAuxPrimeDataAt v hv).isFrob.mem_decompGroup
  have hP : P ≠ P₀ := (ne_of_mem_of_not_mem hp.first_mem hl.notMem).symm
  constructor
  case auxiliary =>
    have h_star : star P ≠ P := (hl.anticyclotomic _ Set.subset_union_right).star_ne
    grind [star_star, IsNewAuxiliaryPrime, IsAuxiliary, hp.auxiliary]
  case first_mem => exact Finset.mem_insert_of_mem hp.first_mem
  case isAuxPrimeDataAt =>
    refine (Finset.forall_mem_insert ..).2 ⟨?_, fun v hv ↦ ?_⟩
    · simpa using hl.anticyclotomic _ Set.subset_union_right
    · simpa [h_old v hv] using hp.isAuxPrimeDataAt v hv
  case char_frob_eq_ite =>
    intro v hv hvP₀ w hw
    rcases Finset.mem_insert.1 hv with rfl | hv' <;> rcases Finset.mem_insert.1 hw with rfl | hw'
    · simp [hP, hl.char_frob_eq_one]
    · simp [h_old w hw', hl.char_frob_eq_ite w hw']
    · simp [h_old v hv', hP, h_split v hv' hvP₀]
    · simp [h_old v hv', h_old w hw', hp.char_frob_eq_ite v hv' hvP₀ w hw']
  case first_frob_mem => simpa [h_old P₀ hp.first_mem] using hp.first_frob_mem
  case first_slope => simpa [h_old P₀ hp.first_mem] using hp.first_slope
  case notMem_placesDividing => grind [hp.notMem_placesDividing, hl.notMem_placesDividing]
  case frob_of_slope_ne_zero =>
    refine (Finset.forall_mem_insert ..).2 ⟨fun j hj ↦ ?_, fun v hv j hj ↦ ?_⟩
    · -- At the new prime the slope is nonzero for datum `i` only.
      obtain rfl : j = i := of_not_not fun h_ne ↦ by simp [h_ne] at hj
      simpa [idOrConjInv] using And.intro (hl.apply_idOrConjInv_frob true)
        (hl.apply_idOrConjInv_frob false)
    · simpa [h_old v hv] using hp.frob_of_slope_ne_zero v hv j (by simpa [h_old v hv] using hj)

end Eligible

section Sah

/-! ### Classes as functions on the group `H` generated by commutators -/

open _root_.Matrix.Module _root_.GRHReadable.Subgroup _root_.Subgroup _root_.commutatorElement

/-- If a matrix maps a set of vectors into its span, it maps the span into itself. -/
lemma smul_mem_span_of_forall_smul_mem {O n B : Type} [CommRing O] [Fintype n] [DecidableEq n]
    [AddCommGroup B] [Module O B] (A : Matrix n n O) {s : Set (n → B)}
    (h : ∀ u ∈ s, A • u ∈ Submodule.span O s) {u : n → B} (hu : u ∈ Submodule.span O s) :
    A • u ∈ Submodule.span O s :=
  (Submodule.span_le (p := (Submodule.span O s).comap (DistribSMul.toLinearMap O _ A))).2 h hu

/-- Let `X` be a submodule of `(O / a) ^ n` that is stable under a set of matrices which spans all
matrices over `O`. If `X` contains a vector with a unit coordinate, it is the whole module. -/
lemma eq_top_of_stable_of_isUnit {O n : Type} [CommRing O] [Fintype n] [DecidableEq n] {a : O}
    {s : Set (Matrix n n O)} (hs : Submodule.span O s = ⊤) {X : Submodule O (n → QuotSpan a)}
    (h_stable : ∀ B ∈ s, ∀ u ∈ X, B • u ∈ X) {u : n → QuotSpan a} (hu : u ∈ X) {j : n}
    (hu_unit : IsUnit (u j)) : X = ⊤ := by
  have h_all (B : Matrix n n O) : B • u ∈ X := by
    induction Submodule.eq_top_iff'.1 hs B using Submodule.span_induction with
    | mem B hB => exact h_stable B hB u hu
    | zero => simp
    | add B C _ _ hB hC => simpa only [add_smul] using X.add_mem hB hC
    | smul t B _ hB => simpa only [smul_assoc] using X.smul_mem t hB
  -- The matrix whose only nonzero column, the `j`-th, lifts `m / u j` takes `u` to `m`.
  refine Submodule.eq_top_iff'.2 fun m ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w : QuotSpan a, w * u j = 1 := hu_unit.exists_left_inv
  have h_lift (k : n) : ∃ c : O, Ideal.Quotient.mk _ c = m k * w := Ideal.Quotient.mk_surjective _
  choose c hc using h_lift
  have h_eq : (Matrix.of fun k k' ↦ if k' = j then c k else 0) • u = m := by
    ext k
    simp [Matrix.Module.smul_apply, ite_smul, Algebra.smul_def (c k), hc, mul_assoc, hw]
  rw [← h_eq]
  exact h_all _

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

/-- The element `γ_* = T.γ` acts on `T` by the scalar `ζ_* = T.ζ`. -/
lemma ρ_γ : T.ρ T.γ = T.ζ • 1 := by simpa [idOrConjInv] using T.ρ_eq_smul_one true

/-- The element `γ_*^{-c} = (conjGal T.γ)⁻¹` acts on `T` by the scalar `ζ_* = T.ζ`. -/
lemma ρ_conjGal_γ_inv : T.ρ (conjGal T.γ)⁻¹ = T.ζ • 1 := by
  simpa [idOrConjInv] using T.ρ_eq_smul_one false

/-- The `ℓ`-adic cyclotomic character is `1` at `γ_* = T.γ`, which lies in an inertia group at a
place prime to `ℓ`. -/
lemma cyclotomicChar_γ : cyclotomicChar Ω ℓ T.γ = 1 := by
  obtain ⟨v, ⟨-, hvℓ⟩, A, hA, hγ⟩ := T.γ_mem_inertiaAbove
  exact cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hvℓ, A, hA, hγ⟩

lemma commutator_γ_mem (g : Gal(Ω/E)) : ⁅g, T.γ⁆ ∈ T.sahGroup := subset_closure (.inl ⟨g, rfl⟩)

lemma commutator_conjGal_γ_mem (g : Gal(Ω/E)) : ⁅g, conjGal T.γ⁆ ∈ T.sahGroup :=
  subset_closure (.inr ⟨g, rfl⟩)

/-- A subgroup that contains all commutators with `γ_* = T.γ` and with `γ_*^c = conjGal T.γ`
contains the group `T.sahGroup` that they generate. -/
lemma sahGroup_le {K : Subgroup Gal(Ω/E)} (hγ : ∀ g : Gal(Ω/E), ⁅g, T.γ⁆ ∈ K)
    (hγ' : ∀ g : Gal(Ω/E), ⁅g, conjGal T.γ⁆ ∈ K) : T.sahGroup ≤ K :=
  (closure_le K).2 (Set.union_subset (Set.range_subset_iff.2 hγ) (Set.range_subset_iff.2 hγ'))

/-- The group `H = T.sahGroup` is normal, as `g' [g, δ] g'⁻¹ = [g' g, δ] [g', δ]⁻¹`. -/
instance instNormalAlgEquivΩSahGroup : T.sahGroup.Normal where
  conj_mem h hh g' := by
    have h_conj (g δ : Gal(Ω/E)) : MulAut.conj g' ⁅g, δ⁆ = ⁅g' * g, δ⁆ * ⁅g', δ⁆⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    refine T.sahGroup_le (K := T.sahGroup.comap (MulAut.conj g').toMonoidHom) (fun g ↦ ?_)
      (fun g ↦ ?_) hh
    all_goals simp only [mem_comap, MulEquiv.coe_toMonoidHom, h_conj]
    · exact mul_mem (T.commutator_γ_mem _) (inv_mem (T.commutator_γ_mem g'))
    · exact mul_mem (T.commutator_conjGal_γ_mem _) (inv_mem (T.commutator_conjGal_γ_mem g'))

variable {T}

/-- The group `T.sahGroup`, generated by the commutators with `T.γ` and its conjugate, is stable
under the conjugation `conjGal` by complex conjugation. -/
lemma conjGal_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : conjGal h ∈ T.sahGroup := by
  refine T.sahGroup_le (K := T.sahGroup.comap conjGal) ?_ ?_ hh <;>
    simp [map_commutatorElement, commutator_γ_mem, commutator_conjGal_γ_mem]

/-- Homomorphisms to commutative groups are trivial on `H = T.sahGroup`, which is generated by
commutators. -/
lemma map_eq_one_of_mem_sahGroup {C : Type*} [CommGroup C] (χ : Gal(Ω/E) →* C) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) : χ h = 1 := by
  refine T.sahGroup_le (K := χ.ker) ?_ ?_ hh <;>
    simp [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- The group `H = T.sahGroup`, generated by commutators with `γ_* = T.γ` and its conjugate
`γ_*^c`, acts trivially through `T.ρ`, because `γ_*` and `γ_*^c` act by scalars. -/
lemma ρ_eq_one_of_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : T.ρ h = 1 := by
  have h_comm {δ : Gal(Ω/E)} (hδ : T.ρ δ = T.ζ • 1) (g : Gal(Ω/E)) :
      Commute (T.ρ.toHomUnits g) (T.ρ.toHomUnits δ) := Units.ext (by simp [hδ])
  suffices h ∈ T.ρ.toHomUnits.ker by simpa [Units.ext_iff] using this
  refine T.sahGroup_le (fun g ↦ ?_) (fun g ↦ ?_) hh <;>
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  · exact h_comm T.ρ_γ g
  · simpa using (h_comm T.ρ_conjGal_γ_inv g).inv_right

/-- Let `R` contain the places of `T.places` prime to `ℓ` and their conjugates. Then `T.sahGroup`,
the group generated by the commutators with `γ_*` and with its complex conjugate
`γ_*^c = conjGal T.γ`, lies in the normal subgroup generated by `inertiaAbove R`, the union of the
inertia groups at places above `R`. -/
lemma sahGroup_le_normalClosure {T : SelmerDatum ℓ S₀ g₀ O n} {R : Set (FinPlace E)}
    (hR : ∀ v ∈ T.places, v ∉ placesDividing E ℓ → v ∈ R ∧ star v ∈ R) :
    T.sahGroup ≤ normalClosure (inertiaAbove R) := by
  obtain ⟨v, ⟨hv, hvℓ⟩, B, hB, hγ⟩ := T.γ_mem_inertiaAbove
  -- Both `γ_*` and `γ_*^c` lie in this normal subgroup.
  have h_mem (b : Bool) : idOrConjInv b T.γ ∈ normalClosure (inertiaAbove R) :=
    subset_normalClosure (idOrConjInv_mem_inertiaAbove hB hγ (hR v hv hvℓ) b)
  have h_comm {δ : Gal(Ω/E)} (hδ : δ ∈ normalClosure (inertiaAbove R)) (g : Gal(Ω/E)) :
      ⁅g, δ⁆ ∈ normalClosure (inertiaAbove R) :=
    mul_mem (normalClosure_normal.conj_mem δ hδ g) (inv_mem hδ)
  exact T.sahGroup_le (h_comm (by simpa [idOrConjInv] using h_mem true))
    (h_comm (by simpa [idOrConjInv] using h_mem false))

section Cocycles

variable {B : Type} [AddCommGroup B] [Module O B]

/-- The map `b ↦ T.ρ T.γ • b - b` is bijective on `n → B`, since `γ_* = T.γ` acts by the scalar
`ζ_* = T.ζ` and `ζ_* - 1` is a unit. -/
lemma bijective_γ_smul_sub (T : SelmerDatum ℓ S₀ g₀ O n) {B : Type} [AddCommGroup B]
    [Module O B] : Function.Bijective fun b : n → B ↦ T.ρ T.γ • b - b := by
  simpa [T.ρ_γ, sub_smul] using T.isUnit_ζ_sub_one.smul_bijective (β := n → B)

/-- Let `z` be a cocycle with values in `B ^ n` for the action `T.ρ`. If `h` acts trivially, then
`z (g h g⁻¹) = g z(h)`. -/
lemma cocycle_conj_of_fixed {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (g : Gal(Ω/E)) {h : Gal(Ω/E)}
    (hh : ∀ b : n → B, T.ρ h • b = b) : z (g * h * g⁻¹) = T.ρ g • z h := by
  have h_inv : T.ρ g • z g⁻¹ = -z g := by simp [cocycle_apply_inv hz, ← mul_smul, ← map_mul]
  simp [hz, mul_smul, hh, h_inv]

/-- Sah's identity `z [g, γ_*] = (1 - ζ_*) z(g)` for a cocycle `z` that vanishes at `γ_* = T.γ`,
which acts by the scalar `ζ_* = T.ζ`. -/
lemma cocycle_commutator_γ {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0) (g : Gal(Ω/E)) :
    z ⁅g, T.γ⁆ = (1 - T.ζ) • z g := by
  have h_mul : ⁅g, T.γ⁆ * (T.γ * g) = g * T.γ := by simp [commutatorElement_def, mul_assoc]
  have h_val : z ⁅g, T.γ⁆ + T.ζ • z g = z g := by
    simpa [hz, ρ_eq_one_of_mem_sahGroup (T.commutator_γ_mem g), hγ, T.ρ_γ] using congrArg z h_mul
  simp [sub_smul, eq_sub_iff_add_eq, h_val]

/-- A cocycle `z` with values in `B ^ n` that vanishes at `γ_* = T.γ` and on the group
`H = T.sahGroup` is zero, by Sah's identity. -/
lemma cocycle_eq_zero_of_sahGroup {z : Gal(Ω/E) → n → B}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hH : ∀ h ∈ T.sahGroup, z h = 0) : z = 0 := by
  funext g
  have h_smul : (1 - T.ζ) • z g = 0 := by
    rw [← cocycle_commutator_γ hz hγ, hH _ (T.commutator_γ_mem g)]
  rwa [← neg_sub T.ζ 1, T.isUnit_ζ_sub_one.neg.smul_eq_zero] at h_smul

end Cocycles

/-- Let `O` be the integer ring of a finite extension of `ℚ_ℓ`, and let `O / a` be nonzero. Let `z`
be a cocycle for `T.ρ` with values in `(O / a) ^ n` that vanishes at `γ_*`. If some value of `z` has
a unit coordinate, then so does some value on `H = T.sahGroup`, the group generated by the
commutators with `γ_*` and with its conjugate `conjGal T.γ`. -/
lemma exists_mem_sahGroup_isUnit_apply {T : SelmerDatum ℓ S₀ g₀ O n} {a : O}
    [Nontrivial (QuotSpan a)] {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) :
    ∃ h ∈ T.sahGroup, ∃ j : n, IsUnit (z h j) := by
  have : IsLocalRing (QuotSpan a) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let z₀ : Gal(Ω/E) → n → IsLocalRing.ResidueField (QuotSpan a) :=
    fun g j ↦ IsLocalRing.residue _ (z g j)
  have hz₀ (g h : Gal(Ω/E)) : z₀ (g * h) = z₀ g + T.ρ g • z₀ h := by
    funext j
    simp [z₀, hz, Matrix.Module.smul_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply O (QuotSpan a) (IsLocalRing.ResidueField (QuotSpan a))]
  by_contra! h_nonunit
  have h_zero : z₀ = 0 := by
    refine cocycle_eq_zero_of_sahGroup hz₀ (funext fun j ↦ by simp [z₀, hγ]) fun h hh ↦ ?_
    exact funext fun j ↦ (IsLocalRing.residue_eq_zero_iff _).2 (h_nonunit h hh j)
  obtain ⟨g, j, hj⟩ := hz_unit
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hj (congrFun₂ h_zero g j)

/-- Let `z` be a cocycle for `T.ρ` with values in `W = (O / a) ^ n` that vanishes at `γ_*`. Suppose
some value of `z` has a unit coordinate. Then `z(H)` spans `W`, where `H = T.sahGroup` is the group
generated by the commutators with `γ_*` and with its conjugate `γ_*^c = conjGal T.γ`. -/
lemma span_image_sahGroup_eq_top {T : SelmerDatum ℓ S₀ g₀ O n} {a : O}
    {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hγ : z T.γ = 0)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) :
    Submodule.span O (z '' T.sahGroup) = ⊤ := by
  nontriviality QuotSpan a
  set X : Submodule O (n → QuotSpan a) := Submodule.span O (z '' T.sahGroup)
  have h_mem {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : z h ∈ X :=
    Submodule.subset_span (Set.mem_image_of_mem z hh)
  -- The span is stable under `G`, as `g z(h) = z (g h g⁻¹)` and `H` is normal.
  have h_stable (g : Gal(Ω/E)) : ∀ u ∈ X, T.ρ g • u ∈ X := by
    refine fun _ ↦ smul_mem_span_of_forall_smul_mem (T.ρ g) ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [← cocycle_conj_of_fixed hz g (by simp [ρ_eq_one_of_mem_sahGroup hh])]
    exact h_mem (Normal.conj_mem inferInstance h hh g)
  -- It contains a vector with a unit coordinate.
  obtain ⟨h, hh, j, h_unit⟩ := exists_mem_sahGroup_isUnit_apply hz hγ hz_unit
  exact eq_top_of_stable_of_isUnit T.span_range_eq_top (Set.forall_mem_range.2 h_stable)
    (h_mem hh) h_unit

end SelmerDatum

end Sah

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Count
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The dual of a tied Selmer group and the count

The dual group is a module of relations at split primes, and the count is the Greenberg–Wiles
inequality with the local terms estimated above `ℓ`, at the other places of `S`, and at the ties.

* `New.Selmer.SelmerDatum.dualSelmer`: the dual of the tied Selmer group.
* `New.Selmer.SelmerDatum.exists_length_tiedSelmer_le`: the tied group is no longer than its dual,
  up to the local terms at the places of `S` prime to `ℓ`.

Notions from other files:
* `New.Selmer.SelmerDatum`: a lattice `T = O ^ n` with Galois action `T.ρ`, unramified outside the
  finite set `S = T.places ⊆ S₀`, a module `Z_w = T.Z w` of local cocycles for each `w ∣ ℓ`, and an
  element `γ_* = T.γ` that acts by a scalar. The local conditions `T.localRelations` are the linear
  relations that hold on the modules `Z_w`. The module `T / a` is `n → QuotSpan a`.
* `New.Selmer.SelmerDatum.tiedSelmer T R J x i a`: the cocycles with values in `T / a` that are
  unramified outside `S ∪ R ∪ R̄` and obey `T.classRelations` (the local conditions
  `T.localRelations` and vanishing at `γ_*`) and the ties of index `i` on `J`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J x`: a set `J` of auxiliary primes, which with their
  conjugates lie outside `S₀`. Here `(x v).1` holds a tame generator `γ_v` and a Frobenius element
  `φ_v` at `v ∈ J`, and `(x v).2 i` is the slope at `v` for the index `i`. The first prime `P₀ ∈ J`
  has slope `0` and `φ_{P₀} ∈ W`. Where the slope for `i` is not zero, `φ_v` and `φ_v^{-c}` satisfy
  the condition `V i`.
* `New.Selmer.tieRelations`: the ties `z(γ_w) = s • z(φ_w)` with slope `s` at the primes `w` of `J`
  and of `J̄`; `New.Selmer.unionWithConj S J` is the set `S ∪ J ∪ J̄`.
* `New.Selmer.localCocycles`: the restrictions to a decomposition group of the cocycles that obey
  given relations.
* `New.RelationSetting`: a finite Galois module with local conditions;
  `New.RelationSetting.relations` is the module of relations at split primes, in place of dual
  cocycles.

## Relation to the literature

See `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

namespace New.Selmer.SelmerDatum

open _root_.Module _root_.Matrix.Module _root_.GRHReadable.Finset _root_.Finset _root_.commutatorElement

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n ι : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) {M N : ℕ} {a : O}

/-- The group `T.sahGroup` generated by the commutators `[g, γ_*]` and `[g, γ_*^c]` acts
trivially on `T / ℓ ^ M` and on the roots of unity of order `ℓ ^ N`. -/
lemma mem_reductionKer_of_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) :
    h ∈ T.reductionKer M N :=
  T.mem_reductionKer.2
    ⟨by simp [reduceModPow, ρ_eq_one_of_mem_sahGroup hh], map_eq_one_of_mem_sahGroup _ hh⟩

/-- Inertia at a prime outside `T.places` acts trivially on `T / ℓ ^ M` and on the roots of unity
of order `ℓ ^ N`. -/
lemma mem_reductionKer_of_mem_inertiaAbove {g : Gal(Ω/E)}
    (hg : g ∈ inertiaAbove (T.places : Set (FinPlace E))ᶜ) : g ∈ T.reductionKer M N := by
  have h_cyc : cyclotomicChar Ω ℓ g = 1 := cyclotomicChar_eq_one_of_mem_inertiaAbove
    (hg.imp fun _ hv ↦ ⟨fun h ↦ hv.1 (T.placesDividing_subset h), hv.2⟩)
  exact ⟨by simp [reduceModPow, T.unramified g hg], by simp [cyclotomicCharMod_prime_pow_eq, h_cyc]⟩

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

/-- Let `J` be a set of tied primes with first prime `P₀`, and let `z` be in the Selmer group modulo
`a` that may ramify at `T.places ∪ R ∪ R̄` and obeys the ties on `J`. Then `z` vanishes at the tame
generator `γ_{P₀}` (`side = true`) and at `γ_{P₀}^{-c}` (`side = false`), as `s_{P₀} = 0`. -/
lemma apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {R : Finset (FinPlace E)} {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a)
    (side : Bool) :
    z (idOrConjInv side (x P₀).1.tameGenerator) = 0 := by
  obtain ⟨-, -, h_obeys, -⟩ := mem_selmerModule_iff.1 hz
  simpa [hp.first_slope] using mem_obeying.1 h_obeys _ (.inr ⟨(⟨P₀, hp.first_mem⟩, side), rfl⟩)

open scoped _root_.Classical in
/-- Let `J` be a set of tied primes with first prime `P₀`, let `a ∣ ℓ ^ M`, and let `z` be in the
Selmer group modulo `a` that may ramify at `S ∪ R ∪ R̄`, for `S = T.places`, and obeys the ties on
`J`. Then `P₀` can be removed from `R`: the cocycle `z` is unramified outside `S ∪ I ∪ Ī`, where
`I = R \ {P₀}`, and obeys the same relations, namely the ties and `T.classRelations` (the local
conditions `T.localRelations` and vanishing at `γ_* = T.γ`). -/
lemma mem_selmerModule_erase (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    {R : Finset (FinPlace E)} {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a) :
    z ∈ selmerModule T.ρ (unionWithConj T.places (R.erase P₀))
      (T.classRelations ∪ tieRelations J x i) (QuotSpan a) := by
  refine mem_selmerModule_of_eq_zero_on_inertiaAbove hz .rfl fun v hv ↦ ?_
  obtain ⟨hvS, hv₀⟩ : v ∉ T.places ∧ (v = P₀ ∨ v = star P₀) := by
    grind only [unionWithConj, = mem_union, = mem_image, = mem_erase, = Set.mem_sdiff, = mem_coe]
  have h_aux : IsAuxPrimeDataAt (placesDividing E ℓ) P₀ (x P₀).1 :=
    hp.isAuxPrimeDataAt P₀ hp.first_mem
  have h_unr : ∀ g ∈ inertiaAbove {v}, T.ρ g = 1 :=
    fun g ⟨u, hu, h_inertia⟩ ↦ T.unramified g ⟨u, by simp_all, h_inertia⟩
  obtain ⟨-, -, h_tame : h_aux.isPlaceOver.tameGenerator = (x P₀).1.tameGenerator⟩ :=
    h_aux.tame_gen
  obtain ⟨side, B, -, h_side⟩ := exists_conj_side_detects (nsmul_quot_eq_zero ha)
    h_aux.isPlaceOver h_aux.notMem h_unr hv₀
  rw [h_tame] at h_side
  exact (h_side z hz (T.apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer hp hz side)).1

open scoped _root_.Classical in
/-- Let `J` be a set of tied primes with first prime `P₀`, where `V i g` says that `g` acts
trivially on `T / ℓ ^ M`, let `M < N` and `a ∣ ℓ ^ M`, and let `A v` be a place over each prime `v`.
Put `S' = T.places ∪ I ∪ Ī` with `I = J \ {P₀}`. Let `c` be a locally constant cocycle with values
in `T / a` that is unramified outside a set `S ⊆ S' ∪ P` and obeys relations `K` containing the
local conditions `T.localRelations` and the ties on `J`. Then `c` lies in the group `Z(P)` of
`T.tiedSetting`: the cocycles unramified outside `S' ∪ P` that agree on the decomposition group at
`A v`, for each `v ∈ S'`, with a cocycle that obeys the local conditions and the ties. -/
lemma mem_cocycles_tiedSetting (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v})
    {S P : Set (FinPlace E)} {K : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {c : Gal(Ω/E) → n → QuotSpan a} (hc : c ∈ selmerModule T.ρ S K (QuotSpan a))
    (hK : T.localRelations ∪ tieRelations J x i ⊆ K)
    (hS : S ⊆ unionWithConj T.places (J.erase P₀) ∪ P) :
    c ∈ (T.tiedSetting hp hV hN ha A).cocycles P :=
  letI : TopologicalSpace (QuotSpan a) := ⊥
  haveI : DiscreteTopology (QuotSpan a) := ⟨rfl⟩
  mem_selmerZ1_of_mem_selmerModule hc hK hS

end New.Selmer.SelmerDatum

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Mirror
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Reciprocity at conjugate primes

Given a tied class `z` of full order whose Frobenius values at all new auxiliary primes are tame
values, one attaches to each member `y` of the dual group a `G`-map `η : T / a → (T / a)^{*c}` with
`η(z(h)) = y(h^c)` on `H`, which determines `y`. Here `G = Gal(Ω/E)`, `T / a` is the lattice modulo
`a`, `g^c = New.conjGal g` is the conjugate of `g` by complex conjugation, and `(T / a)^{*c}` is
the Cartier dual of `T / a` with `g` acting through `g^c`. The proof shows that the form
`Ψ(h, h') = ⟨z(h), y(h')⟩ - ⟨z(h'^c), y(h^c)⟩` vanishes on `H × H`.

* `New.Selmer.SelmerDatum.exists_isNewAuxiliaryPrime`: there are new auxiliary primes whose
  Frobenius element is near any element of `γ₀ H`, where `γ₀` is the tame generator at the first
  prime.
* `New.Selmer.SelmerDatum.mirrorForm_self_eq_zero`: first step, `Ψ(h, h) = 0` by reciprocity.
* `New.Selmer.SelmerDatum.mirrorForm_eq_zero`: second step, `Ψ = 0` by conjugation with `γ_*`.
* `New.Selmer.SelmerDatum.exists_linearMap_apply_eq_dualSelmer_conj`: third step, the map `η`.
* `New.Selmer.SelmerDatum.length_dualSelmer_le`: the dual group has length at most `globalTerm(T)`.

Notions from other files:
* `New.Selmer.SelmerDatum`: a lattice `T = O ^ n` with Galois action `T.ρ`, local conditions and an
  inertial element `γ_* = T.γ` that acts by a scalar; `T.tiedSelmer` is its tied Selmer group.
* `New.Selmer.SelmerDatum.reductionKer`, `New.Selmer.SelmerDatum.sahGroup`: the kernel `U` of the
  action on `T / ℓ ^ M` and `μ_{ℓ ^ N}`, and the group `H` generated by all `[g, γ_*]` and
  `[g, γ_*^c]`.
* `New.Selmer.SelmerDatum.dualSelmer`: the dual of the tied Selmer group, formed for a finite set
  `R` of primes. Its members are equivariant homomorphisms from `U` to the characters
  `T / a → ℚ/ℤ`, extended by zero to `Gal(Ω/E)`, that are unramified outside `R \ {P₀, P̄₀}` and
  satisfy reciprocity at split primes outside that set.
* `New.Selmer.IsTiedPrimes`: says that `J` is a set of auxiliary primes with data `x` (place,
  Frobenius element, tame generator, character, slopes). It has a first prime `P₀`, whose Frobenius
  element lies in `W` and whose slopes are `0`, so that tied classes are unramified there.
-/

noncomputable section

namespace New.Selmer

open _root_.Module _root_.Matrix.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.commutatorElement

/-- Let the place `B` of `Ω` lie over the prime `P` of `E`, and let `δ` be a normalised tame
generator at `B`: it is inertial at `B` and multiplies an `m`-th root of a uniformiser by the fixed
primitive `m`-th root of unity. Then `δ^{-c} = (conjGal δ)⁻¹` is a normalised tame generator at the
conjugate place. -/
lemma isTameGeneratorFor_conjGal_inv {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {m : ℕ} [NeZero m]
    {B : ClosurePlace} {P : FinPlace E} (hB : IsPlaceOver B P) {δ : Gal(Ω/E)}
    (hδ : IsTameGeneratorFor (K := E) m B δ) :
    IsTameGeneratorFor (K := E) m (conjPlace B) (conjGal δ)⁻¹ := by
  obtain ⟨hδ_inertia, ϖ, r, hϖ, hr, hδr⟩ : δ ∈ inertiaGroup Gal(Ω/E) B ∧
      ∃ (ϖ : Eˣ) (r : DiscreteUnits Ω), IsUniformiser B (ϖ : E) ∧
        m • r = DiscreteUnits.ofBase Gal(Ω/E) Ω (Additive.ofMul ϖ) ∧
        unitsRep δ r - r = (rootPowHom Ω m).1 1 := hδ
  -- Conjugate the uniformiser `ϖ` and the root `δ r`, which `δ⁻¹` moves back to `r`; conjugation
  -- inverts the root of unity.
  refine ⟨by simpa using hδ_inertia, star ϖ, unitsRep cmConj (unitsRep δ r), ?_, ?_, ?_⟩
  · simpa [hB.conjPlace_star.isUniformiser_iff, hB.isUniformiser_iff] using hϖ
  · simp [← map_nsmul, hr, DiscreteUnits.ext_iff]
  · have h_back : unitsRep (conjGal δ)⁻¹ (unitsRep cmConj (unitsRep δ r)) = unitsRep cmConj r := by
      rw [← map_inv conjGal]
      simp [DiscreteUnits.ext_iff, conjGal]
    have h_inv : unitsRep cmConj ((rootPowHom Ω m).1 1) = -(rootPowHom Ω m).1 1 := by
      simp [← map_cyclotomicCharMod_mul, isComplexConj_cmConj.cyclotomicCharMod_eq_neg_one]
    rw [h_back, ← neg_sub, ← map_sub, hδr, h_inv, neg_neg]

lemma characterModule_add_apply {X : Type*} [AddCommGroup X] (f f' : CharacterModule X) (u : X) :
    (f + f') u = f u + f' u := rfl

lemma characterModule_zero_apply {X : Type*} [AddCommGroup X] (u : X) :
    (0 : CharacterModule X) u = 0 := rfl

/-- A character `f : X → ℚ/ℤ` of an `O`-module `X` that kills all scalar multiples of the members of
a spanning set is zero. -/
lemma characterModule_eq_zero_of_span {O X : Type*} [CommRing O] [AddCommGroup X] [Module O X]
    {s : Set X} (hs : Submodule.span O s = ⊤) {f : CharacterModule X}
    (hf : ∀ t : O, ∀ u ∈ s, f (t • u) = 0) : f = 0 := by
  have h_all (u : X) : ∀ t : O, f (t • u) = 0 := by
    induction Submodule.eq_top_iff'.1 hs u using Submodule.span_induction with
    | mem u hu => exact fun t ↦ hf t u hu
    | zero => simp
    | add u u' _ _ hu hu' => simp [hu, hu']
    | smul r u _ hu => simp [smul_smul, hu]
  exact DFunLike.ext f 0 fun u ↦ by simpa [characterModule_zero_apply] using h_all u 1

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n ι : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) {M N : ℕ} {a : O}

/-! ### New auxiliary primes -/

lemma mem_reductionKerInfConj {g : Gal(Ω/E)} :
    g ∈ T.reductionKerInfConj M N ↔ g ∈ T.reductionKer M N ∧ conjGal g ∈ T.reductionKer M N :=
  Iff.rfl

/-- The group `T.reductionKerInfConj M N = U ∩ U^c` is open. It consists of the `g` such that `g`
and `g^c = conjGal g` lie in `U = T.reductionKer M N`. It is open because `U` is open and
conjugation is continuous. -/
lemma isOpen_reductionKerInfConj : IsOpen (T.reductionKerInfConj M N : Set Gal(Ω/E)) :=
  (T.reductionKer M N).isOpen.inter ((T.reductionKer M N).isOpen.preimage continuous_conjGal)

lemma sahGroup_le_reductionKerInfConj : T.sahGroup ≤ T.reductionKerInfConj M N := fun _ hh ↦
  T.mem_reductionKerInfConj.2
  ⟨T.mem_reductionKer_of_mem_sahGroup hh,
    T.mem_reductionKer_of_mem_sahGroup (conjGal_mem_sahGroup hh)⟩

/-- Let the prime `P` and its conjugate lie outside `S₀`, and let the place `B` of `Ω` lie over `P`.
Then the inertia group of `B` lies in `U ∩ U^c`, where `U = T.reductionKer M N`. -/
lemma mem_reductionKerInfConj_of_mem_inertiaGroup {P : FinPlace E} (hP : P ∉ S₀) (hP' : star P ∉ S₀)
    {B : ClosurePlace} (hB : IsPlaceOver B P) {τ : Gal(Ω/E)} (hτ : τ ∈ inertiaGroup Gal(Ω/E) B) :
    τ ∈ T.reductionKerInfConj M N :=
  T.mem_reductionKerInfConj.2 ⟨T.mem_reductionKer_of_mem_inertiaAbove
    ⟨P, fun h ↦ hP (T.subset h), B, hB, hτ⟩,
    T.mem_reductionKer_of_mem_inertiaAbove
      ⟨star P, fun h ↦ hP' (T.subset h), _, hB.conjPlace_star, hτ.conjPlace_conjGal⟩⟩

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

/-- Let `γ₀ = (x P₀).1.tameGenerator` be the tame generator at the first prime of `J`. Then `γ₀` and
its conjugate lie in `U = T.reductionKer M N`, the kernel of the action on `T / ℓ ^ M` and on the
`ℓ ^ N`-th roots of unity. -/
lemma γ₀_mem_reductionKerInfConj (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) :
    (x P₀).1.tameGenerator ∈ T.reductionKerInfConj M N := by
  obtain ⟨hP₀, -, -, hP₀_star⟩ := hp.auxiliary P₀ hp.first_mem
  have hP₀_data := hp.isAuxPrimeDataAt P₀ hp.first_mem
  exact T.mem_reductionKerInfConj_of_mem_inertiaGroup hP₀ hP₀_star hP₀_data.isPlaceOver
    hP₀_data.tame_gen.1

open scoped _root_.Classical in
/-- Let `T` be a Selmer datum: a lattice `O ^ n` over an `ℓ`-adic ring with Galois action `T.ρ`,
unramified outside `T.places ⊆ S₀`, with an inertial element `γ_* = T.γ` that acts by a scalar. Let
`H = T.sahGroup` be generated by all commutators with `γ_*` and with its complex conjugate, let `R`
contain `P₀`, `S₀` and `S̄₀`, and let `γ₀ = (x P₀).1.tameGenerator`. For `h ∈ H` the element `γ₀ h`
lies in the normal closure of the inertia groups at the places of `R` that are prime to `ℓ` and are
not among the primes of `J` other than `P₀` or their conjugates.

Here `J` is a set of auxiliary primes tied to one another (`IsTiedPrimes`): it lies outside `S₀`,
has a first prime `P₀`, whose Frobenius element lies in `W`, and each `v ∈ J` has data `(x v).1` and
a slope `(x v).2 i` for each datum `i`; `V i` is a condition on the Frobenius elements at primes of
nonzero slope. -/
lemma γ₀_mul_mem_normalClosure_inertiaAbove (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) {R : Set (FinPlace E)} (hP₀R : P₀ ∈ R)
    (hS₀R : ∀ v ∈ S₀, v ∈ R ∧ star v ∈ R) :
    (x P₀).1.tameGenerator * h ∈
      normalClosure (inertiaAbove (R \ (Set.conjClosure (J.erase P₀) ∪ placesDividing E ℓ))) := by
  set Z : Set (FinPlace E) := R \ (Set.conjClosure (J.erase P₀) ∪ placesDividing E ℓ)
  have h_aux (w : FinPlace E) (hw : w ∈ J) : w ∉ S₀ ∧ star w ∉ J ∧ star w ∉ S₀ := by
    grind [hp.auxiliary w hw]
  have hP₀_data := hp.isAuxPrimeDataAt P₀ hp.first_mem
  have hP₀Z : P₀ ∈ Z := by simp [Z, hP₀R, h_aux P₀ hp.first_mem, hP₀_data.notMem]
  have hSZ (v : FinPlace E) (hv : v ∈ T.places) (hvℓ : v ∉ placesDividing E ℓ) :
      v ∈ Z ∧ star v ∈ Z := by
    have hvJ : v ∉ J ∧ star v ∉ J := by grind [T.subset hv, star_star]
    simp [Z, hS₀R v (T.subset hv), hvℓ, hvJ]
  exact mul_mem
    (subset_normalClosure ⟨P₀, hP₀Z, _, hP₀_data.isPlaceOver, hP₀_data.tame_gen.1⟩)
    (sahGroup_le_normalClosure hSZ hh)

/-- Let `T` be a Selmer datum, let `V i g` say that `g` acts trivially on `T / ℓ ^ M`, and let
`γ₀ = (x P₀).1.tameGenerator`. For `h` in the group `H = T.sahGroup` generated by all commutators
with `T.γ` and with its complex conjugate, a finite set `R` and a neighbourhood `X` of `γ₀ h`, some
prime `P` with data `l` is a new auxiliary prime for datum `i`, lies outside `R ∪ R̄`, and has
`l.frob ∈ X`.

So `P` may be added to `J` with a nonzero slope for datum `i`. -/
lemma exists_isNewAuxiliaryPrime (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) (R : Finset (FinPlace E)) {X : Set Gal(Ω/E)}
    (hX : X ∈ nhds ((x P₀).1.tameGenerator * h)) :
    ∃ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l ∧ P ∉ R ∧ star P ∉ R ∧ l.frob ∈ X := by
  classical
  have : NeZero P₀.q := ⟨P₀.one_lt_q.ne_bot⟩
  -- The primes dividing the norm of `P₀` are also avoided.
  let R₀ : Finset (FinPlace E) := (finite_natCast_mem (K := E) P₀.q).toFinset
  let R' : Finset (FinPlace E) := J ∪ (S₀ ∪ (R ∪ (S₀.image star ∪ R₀)))
  -- The target is a product of elements that are inertial at places of the avoided set prime to
  -- `ℓ` and outside the later primes of `J` and their conjugates.
  have h_target : (x P₀).1.tameGenerator * h ∈ normalClosure
      (inertiaAbove (R' \ (Set.conjClosure (J.erase P₀) ∪ placesDividing E ℓ))) :=
    T.γ₀_mul_mem_normalClosure_inertiaAbove hp hh (by simp [R', hp.first_mem])
      fun v hv ↦ by simp [R', hv]
  -- Near the target one stays in `X` and in `U ∩ U^c`, and the characters of the primes of `J`
  -- are constant.
  have h_near_char : ∀ᶠ g' in nhds ((x P₀).1.tameGenerator * h),
      ∀ v ∈ J, (x v).1.character g' = (x v).1.character ((x P₀).1.tameGenerator * h) :=
    J.eventually_all.2 fun v hv ↦ (hp.isAuxPrimeDataAt v hv).isLocallyConstant.eventually_eq _
  obtain ⟨P, hP, h_prime, l, ⟨hφX, hφU, hφ_char⟩, h_self, hl⟩ :=
    exists_isAuxPrimeDataAt N (J.erase P₀) R'.finite_toSet h_target <| Filter.Eventually.and hX <|
      (T.isOpen_reductionKerInfConj.eventually_mem <|
        mul_mem (T.γ₀_mem_reductionKerInfConj hp) (T.sahGroup_le_reductionKerInfConj hh)).and
          h_near_char
  obtain ⟨hPJ, hPS, hPR, hPJ', hPS', hPR'⟩ :
      P ∉ J ∧ P ∉ S₀ ∧ P ∉ R ∧ star P ∉ J ∧ star P ∉ S₀ ∧ star P ∉ R := by grind
  have hP₀ : P ∉ placesDividing E P₀.q := fun h_mem ↦
    hP (Or.inl (by simp [R', show P ∈ R₀ from (finite_natCast_mem P₀.q).mem_toFinset.2 h_mem]))
  -- Characters are trivial on `H`, so their values at the target are those at `γ₀`.
  have h_char (v : FinPlace E) (hv : v ∈ J) :
      (x v).1.character l.frob = if v = P₀ then Multiplicative.ofAdd 1 else 1 := by
    rw [hφ_char v hv, map_mul, map_eq_one_of_mem_sahGroup _ hh, mul_one,
      hp.character_tameGenerator_eq_ite hp.first_mem v hv]
  have h_triv (b : Bool) : V i (idOrConjInv b l.frob) := by
    obtain ⟨hφ, hφ_conj⟩ := T.mem_reductionKerInfConj.1 hφU
    refine (hV _).2 (T.mem_reductionKer (N := N).1 ?_).1
    cases b
    exacts [inv_mem hφ_conj, hφ]
  exact ⟨P, l,
    { prime_norm := h_prime, notMem := hPJ, star_notMem := hPJ', notMem_bad := hPS,
      star_notMem_bad := hPS', notMem_placesDividing := hP₀, anticyclotomic := hl,
      char_frob_eq_one := h_self, char_frob_eq_ite := h_char, apply_idOrConjInv_frob := h_triv },
    hPR, hPR', hφX⟩

/-! ### The form `Ψ` and the dual group -/

/-- Let `T` be a Selmer datum: a lattice `O ^ n` over an `ℓ`-adic ring, with action `T.ρ` of
`Gal(Ω/E)` that is unramified outside a subset of the finite set `S₀` of primes, which contains
those above `ℓ`. Let `a ∣ ℓ ^ M` and `M < N`, let the place `B` lie over a prime `P` with
`P, P̄ ∉ S₀`, let `τ` be inertial at `B`, and let `δ` be a normalised tame generator at `B` for
`ℓ ^ N`. The values of a locally constant cocycle `z` with coefficients in `T / a` at `τ, τ^{-c}`
are the same multiple of its values at `δ, δ^{-c}`. -/
lemma exists_apply_pair_eq_nsmul (hN : M < N) (ha : a ∣ ℓ ^ M) {P : FinPlace E} (hP : P ∉ S₀)
    (hP' : star P ∉ S₀) {B : ClosurePlace} (hB : IsPlaceOver B P) {τ δ : Gal(Ω/E)}
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) B) (hδ : IsTameGeneratorFor (K := E) (ℓ ^ N) B δ)
    {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : ∀ g h : Gal(Ω/E), z (g * h) = z g + T.ρ g • z h) (hz_lc : IsLocallyConstant z) :
    ∃ k : ℕ, z τ = k • z δ ∧ z (conjGal τ)⁻¹ = k • z (conjGal δ)⁻¹ := by
  have h_tors (b : n → QuotSpan a) : ℓ ^ N • b = 0 :=
    funext fun j ↦ nsmul_quot_eq_zero (ha.trans (pow_dvd_pow _ hN.le)) (b j)
  let : Module (ZMod (ℓ ^ N)) (n → QuotSpan a) := AddCommGroup.zmodModule h_tors
  have hℓ : ↑(ℓ ^ N) ∉ P.asIdeal := fun h_mem ↦ hP <| T.subset <| T.placesDividing_subset
    (P.isPrime.mem_of_pow_mem N (by simpa using h_mem))
  -- Inertia acts trivially, so `f` is a homomorphism on it.
  let f (g : Gal(Ω/E)) : (n → QuotSpan a) × (n → QuotSpan a) := (z g, z (conjGal g)⁻¹)
  have hf_lc : IsLocallyConstant f := hz_lc.prodMk (hz_lc.comp_continuous continuous_conjGal.inv)
  have hf_add : ∀ g ∈ inertiaGroup Gal(Ω/E) B, ∀ g' ∈ inertiaGroup Gal(Ω/E) B,
      f (g * g') = f g + f g' := fun g hg g' hg' ↦ by
    obtain ⟨hg_fix, -⟩ : g ∈ T.reductionKerInfConj M N :=
      T.mem_reductionKerInfConj_of_mem_inertiaGroup hP hP' hB hg
    obtain ⟨-, hg'_conj⟩ : g' ∈ T.reductionKerInfConj M N :=
      T.mem_reductionKerInfConj_of_mem_inertiaGroup hP hP' hB hg'
    have hg'_fix : (conjGal g')⁻¹ ∈ T.reductionKer M N := inv_mem hg'_conj
    simp only [f, map_mul, mul_inv_rev, hz, T.smul_eq_self_of_mem_reductionKer ha hg_fix,
      T.smul_eq_self_of_mem_reductionKer ha hg'_fix, add_comm (z (conjGal g')⁻¹), Prod.mk_add_mk]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f τ = k • f δ := hδ.exists_apply_eq_nsmul hB hℓ hτ f hf_lc hf_add
  exact ⟨k, Prod.ext_iff.1 hk⟩

section Steps

variable {T}

/-- A member `y` of the dual Selmer group is equivariant on `U`: `y (g u g⁻¹) = cyc(g) · y(u) ∘ g⁻¹`
for `u ∈ U`, where `g⁻¹` acts on `T / a` by `T.ρ` and `cyc` is the `ℓ`-adic cyclotomic character
with values in `O`, the coefficient ring of the lattice `T = O ^ n`. -/
lemma apply_conj_of_mem_dualSelmer {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (g : Gal(Ω/E)) {u : Gal(Ω/E)} (hu : u ∈ T.reductionKer M N) (m : n → QuotSpan a) :
    y (g * u * g⁻¹) m = y u ((cyclotomicCharIn O Ω ℓ g : O) • T.ρ g⁻¹ • m) := by
  -- On a module killed by `ℓ ^ N` the cyclotomic character acts through its reduction.
  have h_cyc (b : n → QuotSpan a) :
      (cyclotomicCharIn O Ω ℓ g : O) • b = (cyclotomicCharMod Ω (ℓ ^ N) g : ZMod (ℓ ^ N)).val •
        b := by
    simpa using map_cyclotomicChar_smul (σ := g) (Ω := Ω) (AddMonoidHom.id _) N
      (T.tiedSetting hp hV hN ha A).nsmul_eq_zero b
  rw [h_cyc, map_nsmul]
  exact hy.map_conj g u hu m

/-- A member `y` of the dual Selmer group is unramified at the first prime `P₀` of `J` and at its
conjugate, so it vanishes at the tame generator `γ₀ = (x P₀).1.tameGenerator` and at
`γ₀^c = conjGal γ₀`. -/
lemma apply_first_tameGenerator_eq_zero_of_mem_dualSelmer {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R) :
    y (x P₀).1.tameGenerator = 0 ∧ y (conjGal (x P₀).1.tameGenerator) = 0 := by
  have hP₀_data := hp.isAuxPrimeDataAt P₀ hp.first_mem
  exact ⟨hy.unramified _ ⟨P₀, by simp, _, hP₀_data.isPlaceOver, hP₀_data.tame_gen.1⟩,
    hy.unramified _ ⟨star P₀, by simp, _, hP₀_data.isPlaceOver.conjPlace_star,
      hP₀_data.tame_gen.1.conjPlace_conjGal⟩⟩

/-- Sah's argument for the dual module: a member `y` of the dual Selmer group that vanishes on `H`
is zero everywhere. -/
lemma eq_zero_of_mem_dualSelmer_of_forall_sahGroup {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hH : ∀ h ∈ T.sahGroup, y h = 0) : y = 0 := by
  funext g
  by_cases hg : g ∈ T.reductionKer M N
  · -- As `[g, γ_*] · γ_* g γ_*⁻¹ = g`, we get `y(g) = y(γ_* g γ_*⁻¹) = y(g) ∘ γ_*⁻¹`.
    have h_comm : ⁅g, T.γ⁆ ∈ T.sahGroup := T.commutator_γ_mem g
    have h_conj : T.γ * g * T.γ⁻¹ ∈ T.reductionKer M N :=
      (T.reductionKer M N).isNormal'.conj_mem g hg T.γ
    have h_mul : ⁅g, T.γ⁆ * (T.γ * g * T.γ⁻¹) = g := by simp [commutatorElement_def, mul_assoc]
    have h_same : y g = y (T.γ * g * T.γ⁻¹) :=
      calc y g = y ⁅g, T.γ⁆ + y (T.γ * g * T.γ⁻¹) := by
            rw [← hy.map_mul _ (T.mem_reductionKer_of_mem_sahGroup h_comm) _ h_conj, h_mul]
        _ = y (T.γ * g * T.γ⁻¹) := by rw [hH _ h_comm, zero_add]
    have h_val (m : n → QuotSpan a) : y g (T.ρ T.γ • m) = y g m :=
      calc y g (T.ρ T.γ • m) = y (T.γ * g * T.γ⁻¹) (T.ρ T.γ • m) := by rw [← h_same]
        _ = y g ((cyclotomicCharIn O Ω ℓ T.γ : O) • T.ρ T.γ⁻¹ • T.ρ T.γ • m) :=
          apply_conj_of_mem_dualSelmer hy T.γ hg _
        _ = y g m := by
          rw [← mul_smul (T.ρ T.γ⁻¹), ← map_mul, inv_mul_cancel]
          simp [T.cyclotomicChar_γ]
    -- So `y(g)` kills the image of `γ_* - 1`, which is all of `(O / a) ^ n`.
    refine DFunLike.ext _ _ fun b ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m : n → QuotSpan a, T.ρ T.γ • m - m = b :=
      T.bijective_γ_smul_sub.surjective b
    rw [map_sub, h_val, sub_self, Pi.zero_apply, characterModule_zero_apply]
  · exact hy.eq_zero_of_notMem g hg

/-! ### First step: `Ψ(h, h) = 0` -/

open scoped _root_.Classical in
/-- Let `y` lie in the dual Selmer group. Let `P` be a new auxiliary prime for datum `i`, with
`P, P̄ ∉ R`: it has prime norm, lies with `P̄` outside `J ∪ S₀`, and its data `l` (tame generator
`γ`, Frobenius element `φ`, character) meet the conditions `IsNewAuxiliaryPrime` for being added to
`J` with a nonzero slope, among them `V i` at `φ` and `φ^{-c}`. Suppose `φ, φ^c ∈ U`, where
`g^c = conjGal g` is the conjugate of `g` by complex conjugation and `g^{-c} = (g^c)⁻¹`. Every `z`
in the tied Selmer group in which ramification is also allowed at `P, P̄` (with no tie there) has
`y(φ)(t z(γ)) + y(φ^c)(t z(γ^{-c})) = 0` for all `t ∈ O`. -/
lemma dualSelmer_frob_add_conj_frob_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)} (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l)
    (hPR : P ∉ R) (hPR' : star P ∉ R) (hφ : l.frob ∈ T.reductionKer M N)
    (hφ_conj : conjGal l.frob ∈ T.reductionKer M N) {z : Gal(Ω/E) → n → QuotSpan a}
    (hz : z ∈ T.tiedSelmer (insert P J) J x i a) (t : O) :
    y l.frob (t • z l.tameGenerator) + y (conjGal l.frob) (t • z (conjGal l.tameGenerator)⁻¹) =
      0 := by
  have hP_data : IsAuxPrimeDataAt (↑(J.erase P₀) ∪ placesDividing E ℓ) P l :=
    hl.anticyclotomic _ subset_rfl
  obtain ⟨hz_coc, -, -, hz_lc⟩ := mem_selmerModule_iff.1 hz
  -- Reciprocity needs normalised generators `δ` and `δ^{-c}`; pass to a multiple of `z`.
  obtain ⟨δ, hδ⟩ := exists_isTameGeneratorFor Gal(Ω/E) (ℓ ^ N) hP_data.isPlaceOver
  obtain ⟨k, hk, hk'⟩ :
      ∃ k : ℕ, z l.tameGenerator = k • z δ ∧ z (conjGal l.tameGenerator)⁻¹ = k • z (conjGal δ)⁻¹ :=
    T.exists_apply_pair_eq_nsmul hN ha hl.notMem_bad hl.star_notMem_bad hP_data.isPlaceOver
      hP_data.tame_gen.1 hδ hz_coc hz_lc
  let p : SplitPrime (ℓ ^ N) (T.reductionKer M N) :=
    { prime := P, place := l.place, isPlaceOver := hP_data.isPlaceOver, frob := l.frob
      isFrob := hP_data.isFrob, frob_mem := hφ, tameGenerator := δ, isTameGeneratorFor := hδ }
  let p' : SplitPrime (ℓ ^ N) (T.reductionKer M N) :=
    { prime := star P, place := conjPlace l.place, isPlaceOver := hP_data.isPlaceOver.conjPlace_star
      frob := conjGal l.frob, isFrob := by simpa using hP_data.isFrob.conjPlace_conjGal
      frob_mem := hφ_conj, tameGenerator := (conjGal δ)⁻¹
      isTameGeneratorFor := isTameGeneratorFor_conjGal_inv hP_data.isPlaceOver hδ }
  have h_ram : (unionWithConj T.places ((insert P J).erase P₀) : Set (FinPlace E)) ⊆
      unionWithConj T.places (J.erase P₀) ∪ Set.range fun j : Fin 2 ↦ (![p, p'] j).prime := by
    intro v hv
    have hv_cases : v ∈ unionWithConj T.places (J.erase P₀) ∨ v = P ∨ v = star P := by grind
    simpa [p, p', Matrix.range_cons, or_comm, eq_comm] using hv_cases
  have h_mem : t • k • z ∈ (T.tiedSetting hp hV hN ha A).cocycles
      (Set.range fun j : Fin 2 ↦ (![p, p'] j).prime) :=
    T.mem_cocycles_tiedSetting hp hV hN ha A
      (T.mem_selmerModule_erase hp ha (Submodule.smul_mem _ t (nsmul_mem hz k)))
      (Set.union_subset_union_left _ Set.subset_union_left) h_ram
  have h_zero : ∑ j : Fin 2, y (![p, p'] j).frob ((t • k • z) (![p, p'] j).tameGenerator) = 0 :=
    hy.sum_eq_zero ![p, p']
      (by simp [Function.Injective, Fin.forall_fin_two, p, p', hP_data.star_ne,
        hP_data.star_ne.symm])
      (by simp [p, p', hPR, hPR']) _ h_mem
  simpa [p, p', hk, hk'] using h_zero

/-- Let `y` lie in the dual Selmer group and `z` in the tied Selmer group. Suppose that at every new
auxiliary prime `P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of
a member of the tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`);
here `φ` is the Frobenius element and `γ` the tame generator at `P`. Then the form
`Ψ = mirrorForm z y t`, given by `Ψ(h, h') = y(h')(t z(h)) - y(h^c)(t z(h'^c))`, has `Ψ(h, h) = 0`
for `h ∈ H`. -/
lemma mirrorForm_self_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) :
    mirrorForm z y t h h = 0 := by
  classical
  obtain ⟨hz_coc, hz_lc⟩ :
      (∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g') ∧ IsLocallyConstant z :=
    (mem_selmerModule_iff.1 hz).imp_right fun ⟨_, _, h_lc⟩ ↦ h_lc
  -- As `z` and `y` vanish at `γ₀` and `γ₀^c`, the form has the same value at `h` and at `g = γ₀ h`.
  let g : Gal(Ω/E) := (x P₀).1.tameGenerator * h
  obtain ⟨hγ₀, hγ₀_conj⟩ : (x P₀).1.tameGenerator ∈ T.reductionKerInfConj M N :=
    T.γ₀_mem_reductionKerInfConj hp
  obtain ⟨hU, hU_conj⟩ : h ∈ T.reductionKerInfConj M N := T.sahGroup_le_reductionKerInfConj hh
  have hz₀ : z (x P₀).1.tameGenerator = 0 :=
    T.apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer hp hz true
  have hz₀_conj : z (conjGal (x P₀).1.tameGenerator) = 0 :=
    (cocycleKer _ hz_coc).inv_mem_iff.1 (T.apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer hp hz
      false)
  obtain ⟨hy₀, hy₀_conj⟩ : y (x P₀).1.tameGenerator = 0 ∧ y (conjGal (x P₀).1.tameGenerator) = 0 :=
    apply_first_tameGenerator_eq_zero_of_mem_dualSelmer hy
  have h_shift : mirrorForm z y t h h = mirrorForm z y t g g := by
    simp only [mirrorForm, g, map_mul, hz_coc, hz₀, hz₀_conj, hy.map_mul _ hγ₀ _ hU,
      hy.map_mul _ hγ₀_conj _ hU_conj, hy₀, hy₀_conj, zero_add,
      T.smul_eq_self_of_mem_reductionKer ha hγ₀, T.smul_eq_self_of_mem_reductionKer ha hγ₀_conj]
  -- Take a new auxiliary prime with Frobenius element `φ` so near `g` that `Ψ(φ, φ) = Ψ(g, g)`.
  have h_lc : IsLocallyConstant fun u : Gal(Ω/E) ↦ mirrorForm z y t u u :=
    have h_pair := hy.isLocallyConstant.comp₂ hz_lc fun f b ↦ f (t • b)
    h_pair.sub (h_pair.comp_continuous continuous_conjGal)
  have h_near : ∀ᶠ u in nhds g,
      mirrorForm z y t u u = mirrorForm z y t g g ∧ u ∈ T.reductionKerInfConj M N :=
    (h_lc.eventually_eq g).and <| T.isOpen_reductionKerInfConj.eventually_mem <|
      mul_mem (T.γ₀_mem_reductionKerInfConj hp) (T.sahGroup_le_reductionKerInfConj hh)
  obtain ⟨P, l, hl, hPR, hPR', h_same, hφ, hφ_conj⟩ :
      ∃ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
        IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l ∧ P ∉ R ∧ star P ∉ R ∧
          mirrorForm z y t l.frob l.frob = mirrorForm z y t g g ∧
            l.frob ∈ T.reductionKerInfConj M N :=
    T.exists_isNewAuxiliaryPrime hp hV hh R h_near
  -- By hypothesis some `z'` has `z'(γ) = z(φ)` and `z'(γ^{-c}) = z(φ^{-c}) = -z(φ^c)`.
  obtain ⟨z', hz', h_ev⟩ : ∃ z' ∈ T.tiedSelmer (insert P J) J x i a,
      evalConjPair (O := O) l.tameGenerator z' = evalConjPair (O := O) l.frob z :=
    hz_frobInTameImage P l hl
  have h_val (b : Bool) : z' (idOrConjInv b l.tameGenerator) = z (idOrConjInv b l.frob) :=
    funext fun j ↦ by simpa only [evalConjPair_apply] using congrFun h_ev (b, j)
  have h_γ : z' l.tameGenerator = z l.frob := h_val true
  have h_γ_conj : z' (conjGal l.tameGenerator)⁻¹ = -z (conjGal l.frob) :=
    calc z' (conjGal l.tameGenerator)⁻¹ = z (conjGal l.frob)⁻¹ := h_val false
      _ = -(T.ρ (conjGal l.frob)⁻¹ • z (conjGal l.frob)) := cocycle_apply_inv hz_coc _
      _ = -z (conjGal l.frob) := by rw [T.smul_eq_self_of_mem_reductionKer ha (inv_mem hφ_conj)]
  calc mirrorForm z y t h h = mirrorForm z y t l.frob l.frob := h_shift.trans h_same.symm
    _ = y l.frob (t • z' l.tameGenerator) + y (conjGal l.frob)
      (t • z' (conjGal l.tameGenerator)⁻¹) := by
      rw [h_γ, h_γ_conj, smul_neg, map_neg, mirrorForm, sub_eq_add_neg]
    _ = 0 := dualSelmer_frob_add_conj_frob_eq_zero hy hl hPR hPR' hφ hφ_conj hz' t

/-! ### Second step: `Ψ = 0` -/

/-- Let `y` lie in the dual Selmer group and `z` in the tied Selmer group. Suppose that at every new
auxiliary prime `P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of
a member of the tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`);
here `φ` is the Frobenius element and `γ` the tame generator at `P`. Then the form
`Ψ(h, h') = y(h')(t z(h)) - y(h^c)(t z(h'^c))` has `Ψ(h, h') + Ψ(h', h) = 0` on `H`. -/
lemma mirrorForm_add_swap_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h h' : Gal(Ω/E)} (hh : h ∈ T.sahGroup) (hh' : h' ∈ T.sahGroup) :
    mirrorForm z y t h h' + mirrorForm z y t h' h = 0 := by
  have hz_mul {g : Gal(Ω/E)} (hg : g ∈ T.reductionKer M N) (g' : Gal(Ω/E)) :
      z (g * g') = z g + z g' := by
    rw [(mem_selmerModule_iff.1 hz).1, T.smul_eq_self_of_mem_reductionKer ha hg]
  obtain ⟨hU, hU_conj⟩ := T.sahGroup_le_reductionKerInfConj (M := M) (N := N) hh
  obtain ⟨hU', hU'_conj⟩ := T.sahGroup_le_reductionKerInfConj (M := M) (N := N) hh'
  -- `Ψ` is biadditive on `H` and vanishes on the diagonal.
  have h_expand : mirrorForm z y t (h * h') (h * h') =
      mirrorForm z y t h h + mirrorForm z y t h' h' +
        (mirrorForm z y t h h' + mirrorForm z y t h' h) := by
    simp only [mirrorForm, map_mul, hz_mul hU, hz_mul hU_conj, hy.map_mul _ hU _ hU',
      hy.map_mul _ hU_conj _ hU'_conj, smul_add, map_add, characterModule_add_apply]
    abel
  simpa [mirrorForm_self_eq_zero hy hz hz_frobInTameImage t, hh, hh', mul_mem] using h_expand.symm

/-- Let `y` lie in the dual Selmer group, let `z` be a cocycle with values in `T / a`, and let
`h, h^c` lie in `U`. In the form `Ψ_t(h, h') = y(h')(t z(h)) - y(h^c)(t z(h'^c))`, conjugating the
first argument `h` by `γ_* = T.γ` multiplies the parameter `t` by `ζ_* = T.ζ`. The element `T.γ` is
the inertial element of the datum: both `T.γ` and `(conjGal T.γ)⁻¹` act on `T` by the scalar
`T.ζ`. -/
lemma mirrorForm_conj_γ_left {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g') (t : O) {h : Gal(Ω/E)}
    (hh : h ∈ T.reductionKer M N) (hh_conj : conjGal h ∈ T.reductionKer M N) (h' : Gal(Ω/E)) :
    mirrorForm z y t (T.γ * h * T.γ⁻¹) h' = mirrorForm z y (T.ζ * t) h h' := by
  have hz_conj : z (T.γ * h * T.γ⁻¹) = T.ζ • z h := by
    rw [cocycle_conj_of_fixed hz _ (T.smul_eq_self_of_mem_reductionKer ha hh), T.ρ_γ, smul_one_smul]
  have hy_conj (b : n → QuotSpan a) :
      y (conjGal (T.γ * h * T.γ⁻¹)) b = y (conjGal h) (T.ζ • b) := by
    simp [apply_conj_of_mem_dualSelmer hy _ hh_conj, T.ρ_conjGal_γ_inv, T.cyclotomicChar_γ]
  simp only [mirrorForm, hz_conj, hy_conj, smul_smul, mul_comm t]

/-- Let `y` lie in the dual Selmer group, let `z` be a cocycle with values in `T / a`, and let
`h, h^c` lie in `U = T.reductionKer M N`. In the form
`Ψ_t(h', h) = y(h)(t z(h')) - y(h'^c)(t z(h^c))`, conjugating the
second argument `h` by `γ_* = T.γ` removes a factor `ζ_* = T.ζ` from the parameter. -/
lemma mirrorForm_conj_γ_right {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g') (t : O) {h : Gal(Ω/E)}
    (hh : h ∈ T.reductionKer M N) (hh_conj : conjGal h ∈ T.reductionKer M N) (h' : Gal(Ω/E)) :
    mirrorForm z y (T.ζ * t) h' (T.γ * h * T.γ⁻¹) = mirrorForm z y t h' h := by
  have h_inv {g : Gal(Ω/E)} (hg : T.ρ g = T.ζ • 1) (b : n → QuotSpan a) :
      T.ρ g⁻¹ • T.ζ • b = b := by
    rw [← smul_one_smul (Matrix n n O) T.ζ b, ← hg, ← mul_smul, ← map_mul, inv_mul_cancel,
      map_one, one_smul]
  have hy_conj (b : n → QuotSpan a) : y (T.γ * h * T.γ⁻¹) (T.ζ • b) = y h b := by
    calc y (T.γ * h * T.γ⁻¹) (T.ζ • b)
        = y h ((cyclotomicCharIn O Ω ℓ T.γ : O) • T.ρ T.γ⁻¹ • T.ζ • b) :=
          apply_conj_of_mem_dualSelmer hy _ hh _
      _ = y h b := by simp [h_inv T.ρ_γ, T.cyclotomicChar_γ]
  have hz_conj : T.ζ • z (conjGal (T.γ * h * T.γ⁻¹)) = z (conjGal h) :=
    calc T.ζ • z (conjGal (T.γ * h * T.γ⁻¹)) = T.ζ • T.ρ (conjGal T.γ) • z (conjGal h) := by
          rw [map_mul, map_mul, map_inv,
            cocycle_conj_of_fixed hz _ (T.smul_eq_self_of_mem_reductionKer ha hh_conj)]
      _ = T.ρ (conjGal T.γ)⁻¹⁻¹ • T.ζ • z (conjGal h) := by rw [inv_inv, smul_comm]
      _ = z (conjGal h) := h_inv T.ρ_conjGal_γ_inv _
  calc mirrorForm z y (T.ζ * t) h' (T.γ * h * T.γ⁻¹)
      = y (T.γ * h * T.γ⁻¹) (T.ζ • t • z h') -
          y (conjGal h') (t • T.ζ • z (conjGal (T.γ * h * T.γ⁻¹))) := by
        rw [mirrorForm, mul_smul, mul_comm T.ζ, mul_smul]
    _ = mirrorForm z y t h' h := by rw [hy_conj, hz_conj, mirrorForm]

/-- Let `y` lie in the dual Selmer group and `z` in the tied Selmer group. Suppose that at every new
auxiliary prime `P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of
a member of the tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`);
here `φ` is the Frobenius element and `γ` the tame generator at `P`. Then the form
`Ψ(h, h') = y(h')(t z(h)) - y(h^c)(t z(h'^c))` vanishes on `H × H`. -/
lemma mirrorForm_eq_zero {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (t : O) {h h' : Gal(Ω/E)} (hh : h ∈ T.sahGroup) (hh' : h' ∈ T.sahGroup) :
    mirrorForm z y t h h' = 0 := by
  have hz_coc := (mem_selmerModule_iff.1 hz).1
  obtain ⟨hU, hU_conj⟩ := T.sahGroup_le_reductionKerInfConj (M := M) (N := N) hh
  -- Subtract antisymmetry at `h, h'` from antisymmetry at `γ_* h γ_*⁻¹, h'`, where `γ_* = T.γ`
  -- acts by the scalar `ζ_* = T.ζ`; this suffices as `ζ_* ^ 2 - 1` is a unit.
  obtain ⟨s, rfl⟩ : T.ζ ^ 2 - 1 ∣ t := T.isUnit_sq_sub_one.dvd
  have h_swap : mirrorForm z y s h h' + mirrorForm z y s h' h = 0 :=
    mirrorForm_add_swap_eq_zero hy hz hz_frobInTameImage s hh hh'
  have h_swap_conj : mirrorForm z y (T.ζ * (T.ζ * s)) h h' + mirrorForm z y s h' h = 0 := by
    simpa [mirrorForm_conj_γ_left hy hz_coc _ hU hU_conj,
      mirrorForm_conj_γ_right hy hz_coc s hU hU_conj] using
      mirrorForm_add_swap_eq_zero hy hz hz_frobInTameImage (T.ζ * s)
        (Normal.conj_mem inferInstance h hh T.γ) hh'
  calc mirrorForm z y ((T.ζ ^ 2 - 1) * s) h h'
      = mirrorForm z y (T.ζ * (T.ζ * s)) h h' - mirrorForm z y s h h' := by
        simp only [mirrorForm, sub_mul, one_mul, sub_smul, map_sub, sq, mul_assoc]
        abel
    _ = 0 := by linear_combination (norm := abel) h_swap_conj - h_swap

/-! ### Third step: the map `η` -/

/-- Let `y` lie in the dual Selmer group and `z` in the tied Selmer group. Suppose that at every new
auxiliary prime `P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of
a member of the tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`);
here `φ` is the Frobenius element and `γ` the tame generator at `P`. Suppose also that `z(H)` spans
`(O / a) ^ n`. Then there is a linear map `η` from `(O / a) ^ n` to its character module with
`η(z(h)) = y(h^c)` for `h ∈ H`. -/
lemma exists_linearMap_apply_eq_dualSelmer_conj {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R) (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l)
    (hz_span : Submodule.span O (z '' T.sahGroup) = ⊤) :
    ∃ η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a),
      ∀ h ∈ T.sahGroup, η (z h) = y (conjGal h) := by
  let π : (T.sahGroup →₀ O) →ₗ[O] n → QuotSpan a :=
    Finsupp.linearCombination O fun h : T.sahGroup ↦ z h
  let θ : (T.sahGroup →₀ O) →ₗ[O] CharacterModule (n → QuotSpan a) :=
    Finsupp.linearCombination O fun h : T.sahGroup ↦ y (conjGal h)
  have hπ : Function.Surjective π := by
    simpa [← LinearMap.range_eq_top, π, Finsupp.range_linearCombination, Set.image_eq_range] using
      hz_span
  -- The vanishing of `mirrorForm` on `H × H`, extended linearly in the first argument.
  have h_pair (α : T.sahGroup →₀ O) (t : O) {h' : Gal(Ω/E)} (hh' : h' ∈ T.sahGroup) :
      θ α (t • z (conjGal h')) = y h' (t • π α) := by
    induction α using Finsupp.induction_linear with
    | zero => simp [characterModule_zero_apply]
    | add α β hα hβ => simp [characterModule_add_apply, hα, hβ]
    | single h s =>
      have h_form := mirrorForm_eq_zero hy hz hz_frobInTameImage (t * s) h.property hh'
      rw [mirrorForm, sub_eq_zero] at h_form
      simpa [π, θ, smul_smul, mul_comm s] using h_form.symm
  -- If `π α = 0`, then `θ α` kills all multiples of the `z(h'^c)`, and these span.
  have h_ker : LinearMap.ker π ≤ LinearMap.ker θ := by
    intro α hα
    refine characterModule_eq_zero_of_span hz_span ?_
    rintro t _ ⟨h', hh', rfl⟩
    simpa [LinearMap.mem_ker.1 hα] using h_pair α t (conjGal_mem_sahGroup hh')
  -- So `θ` factors through the surjection `π`.
  let η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a) :=
    (LinearMap.ker π).liftQ θ h_ker ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hη (α : T.sahGroup →₀ O) : η (π α) = θ α := by simp [η]
  exact ⟨η, fun h hh ↦ by simpa [π, θ] using hη (Finsupp.single ⟨h, hh⟩ 1)⟩

/-- Let `y` lie in the dual Selmer group, let `z` be a cocycle such that `z(H)` spans `(O / a) ^ n`,
and let `η` be linear with `η(z(h)) = y(h^c)` on `H`. Then `η` lies in `conjDualHom ℓ T.ρ a`: it
satisfies `η(g u)(m) = η(u)(cyc(g^c) • (g^c)⁻¹ m)` for all `g, u, m`, where `g` acts by `T.ρ` and
`cyc` is the `ℓ`-adic cyclotomic character. -/
lemma mem_conjDualHom_of_apply_eq {hp : IsTiedPrimes ℓ S₀ V W N P₀ J x}
    {hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1} {hN : M < N} {ha : a ∣ ℓ ^ M}
    {A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}} {R : Finset (FinPlace E)}
    {y : Gal(Ω/E) → CharacterModule (n → QuotSpan a)} {z : Gal(Ω/E) → n → QuotSpan a}
    (hy : y ∈ T.dualSelmer hp hV hN ha A R)
    (hz : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g')
    (hz_span : Submodule.span O (z '' T.sahGroup) = ⊤)
    {η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a)}
    (hη : ∀ h ∈ T.sahGroup, η (z h) = y (conjGal h)) : η ∈ conjDualHom ℓ T.ρ a := by
  intro g u
  induction Submodule.eq_top_iff'.1 hz_span u using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, hh, rfl⟩ := hu
    intro m
    have h_fix (b : n → QuotSpan a) : T.ρ h • b = b := by simp [ρ_eq_one_of_mem_sahGroup hh]
    calc η (T.ρ g • z h) m = η (z (g * h * g⁻¹)) m := by rw [cocycle_conj_of_fixed hz g h_fix]
      _ = y (conjGal g * conjGal h * (conjGal g)⁻¹) m := by
        rw [hη _ (Normal.conj_mem inferInstance h hh g), map_mul, map_mul, map_inv]
      _ = η (z h) ((cyclotomicCharIn O Ω ℓ (conjGal g) : O) • T.ρ (conjGal g)⁻¹ • m) := by
        rw [apply_conj_of_mem_dualSelmer hy _
          (T.mem_reductionKer_of_mem_sahGroup (conjGal_mem_sahGroup hh)),
          hη h hh]
  | zero => simp [characterModule_zero_apply]
  | add u u' _ _ hu hu' => simp [characterModule_add_apply, hu, hu']
  | smul t u _ hu => simp [smul_comm _ t, hu]

end Steps

/-- The dual Selmer group has length at most the global term of the Selmer datum `T`, the supremum
over `b ≠ 0` of the lengths of the modules of Galois equivariant maps from `(O / b) ^ n` to its dual
twisted by complex conjugation (`globalTerm`). The hypotheses concern a member `z` of the tied
Selmer group, some value of which has a unit coordinate, and ask that at every new auxiliary prime
`P` for datum `i` the values of `z` at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of a member of the
tied Selmer group with ramification also allowed at `P, P̄` (`frobInTameImage`); here `φ` is the
Frobenius element and `γ` the tame generator at `P`, and `g^{-c} = (conjGal g)⁻¹` is the inverse of
the conjugate of `g` by complex conjugation. -/
theorem length_dualSelmer_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E))
    {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer J J x i a)
    (hz_unit : ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j))
    (hz_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      z ∈ T.frobInTameImage J x i a P l) :
    length O (T.dualSelmer hp hV hN ha A R) ≤ T.globalTerm := by
  have hz_coc : ∀ g g' : Gal(Ω/E), z (g * g') = z g + T.ρ g • z g' :=
    (mem_selmerModule_iff.1 hz).1
  have h_span : Submodule.span O (z '' T.sahGroup) = ⊤ :=
    span_image_sahGroup_eq_top hz_coc (T.apply_γ_eq_zero hz) hz_unit
  have h_map (y : T.dualSelmer hp hV hN ha A R) :
      ∃ η : (n → QuotSpan a) →ₗ[O] CharacterModule (n → QuotSpan a),
        ∀ h ∈ T.sahGroup, η (z h) = y.val (conjGal h) :=
    exists_linearMap_apply_eq_dualSelmer_conj y.property hz hz_frobInTameImage h_span
  choose η hη using h_map
  let Φ : T.dualSelmer hp hV hN ha A R →ₗ[O] conjDualHom ℓ T.ρ a :=
    { toFun y := ⟨η y, mem_conjDualHom_of_apply_eq y.property hz_coc h_span (hη y)⟩
      map_add' y y' := Subtype.ext <| LinearMap.ext_on h_span <|
        Set.forall_mem_image.2 fun h hh ↦ by simp [hη _ h hh]
      map_smul' t y := Subtype.ext <| LinearMap.ext_on h_span <|
        Set.forall_mem_image.2 fun h hh ↦ by simp [hη _ h hh] }
  -- If `η y = 0`, then `y` vanishes on `T.sahGroup`, so `y = 0`.
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun y hy ↦
      Subtype.ext (eq_zero_of_mem_dualSelmer_of_forall_sahGroup y.property fun h hh ↦ ?_)
    rw [← conjGal_conjGal h, ← hη y _ (conjGal_mem_sahGroup hh),
      show η y = 0 from congrArg Subtype.val hy, LinearMap.zero_apply]
  calc length O (T.dualSelmer hp hV hN ha A R) ≤ length O (conjDualHom ℓ T.ρ a) :=
        length_le_of_injective Φ hΦ
    _ ≤ ⨆ (b : O) (_ : b ≠ 0), length O (conjDualHom ℓ T.ρ b) :=
        le_iSup₂_of_le a (ne_zero_of_dvd_ne_zero (NeZero.ne _) ha) le_rfl
    _ = T.globalTerm := rfl

end SelmerDatum

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.OneSystem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The universal twist and one system of equations for all twists

For homomorphisms `h_j : G → ℤ / q` let `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)`, and let `Sel(x)` be the
Selmer module of the twist of a representation by the value `ψ_x` at a point `x`. The members of all
`Sel(x)` are functions on one finite quotient of the Galois group, and the cocycle rule and the
other conditions are linear equations over `O[X]` for their values.

* `New.Selmer.universalChar`, `New.Selmer.IsTiedPrimes.universalChar_frob`,
  `New.Selmer.IsTiedPrimes.universalChar_tame_gen`: the polynomial `ψ_X` and its values at the
  auxiliary primes.
* `New.Selmer.finite_selmerModule`: for finite `S` and `ρ` locally constant modulo `ℓ ^ M`, the
  Selmer module with coefficients in a finite `O / a`, `a ∣ ℓ ^ M`, is finite.
* `New.Selmer.exists_matrix_selmerAtPoint_equiv`: there is one matrix `A` over `O[X]` such that each
  `Sel(x)` is isomorphic to the kernel of `A(x)` on a power of `O' / ℓ ^ M`.
* `New.Selmer.exists_isLeast_length_selmerAtPoint`, `New.Selmer.exists_sharp_polynomial`: the
  valuations of a set of polynomials (in the proof, maximal minors) bound the lengths of `Sel(x)` at
  all points over discrete valuation rings of characteristic zero, and one is sharp at a given
  point.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles for `ρ` with values in `B ^ n` that are
  unramified outside `S` and obey the relations `L`.
* `New.obeying`, `New.mapRel`: a relation is a finitely supported `f : Γ →₀ Matrix n n O`; a
  function `c` obeys it if `∑ γ, f γ • c γ = 0`, and `mapRel e f` applies `e` to all entries of `f`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J d`: a finite set `J` of primes that, with their
  conjugates, avoid `S₀`, and a first prime `P₀ ∈ J`. At `v ∈ J`, `(d v).1` holds a place, a
  Frobenius element `φ`, a tame generator `γ` and a character to `ℤ / ℓ ^ N`, and `(d v).2 i ∈ O` is
  the slope for the index `i : ι`. The Frobenius element of `P₀` lies in `W`, and where the slope
  for `i` is not zero, the condition `V i` holds at `φ` and at `(c φ c)⁻¹` for the complex
  conjugation `c`.
* `New.QuotSpan a`, `New.Selmer.reduceModPow ℓ M ρ`: the ring `O / a`, and `ρ` modulo `ℓ ^ M`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.Module _root_.MvPolynomial _root_.Matrix.Module

section Finite

variable {E n O : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [CommRing O]
  {ℓ M : ℕ} {ρ : Gal(Ω/E) →* Matrix n n O} {S : Set (FinPlace E)}

/-- Let `E` be a number field embedded in the algebraic closure `Ω` of `ℚ`, let `ρ` be a
representation of `Gal(Ω/E)` by matrices over `O` that is locally constant modulo `ℓ ^ M`, and let
`S` be a finite set of primes of `E`. Let `a ∣ ℓ ^ M` with `QuotSpan a = O / a` finite, and let `L`
be a set of relations `∑ γ, f γ • c γ = 0` on functions `c`. Then the Selmer module of `ρ` with
coefficients in `O / a` is finite. -/
theorem finite_selmerModule {a : O} [Finite (QuotSpan a)] (ha : a ∣ ℓ ^ M)
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) : Finite (selmerModule ρ S L (QuotSpan a)) := by
  let : TopologicalSpace (QuotSpan a) := ⊥
  have : DiscreteTopology (QuotSpan a) := ⟨rfl⟩
  -- The ring `O / ℓ ^ M` acts on `O / a`, so `ρ` acts through its reduction, hence continuously.
  let : Module (QuotSpan (ℓ ^ M : O)) (QuotSpan a) :=
    Module.IsTorsionBy.module (smul_quot_eq_zero_of_dvd ha)
  have h_cont (b : n → QuotSpan a) : IsLocallyConstant fun g : Gal(Ω/E) ↦ ρ g • b :=
    hρ.comp fun m : Matrix n n (QuotSpan (ℓ ^ M : O)) ↦ m • b
  let V : DiscreteModule O Gal(Ω/E) := .of (actionRep O (n → QuotSpan a) ρ)
    (continuous_prod_of_discrete_right.2 fun b ↦ (h_cont b).continuous)
  -- The Selmer module lies in the finite set of cocycles in `V` unramified outside `S`.
  change (selmerModule ρ S L (QuotSpan a) : Set (Gal(Ω/E) → n → QuotSpan a)).Finite
  refine (finite_cocycles_unramified_outside V hS).subset fun z hz ↦ ?_
  obtain ⟨h_cocycle, h_unr, -, h_const⟩ := mem_selmerModule_iff.1 hz
  exact ⟨⟨h_const.continuous, h_cocycle⟩, fun v hv A hA g hg ↦ h_unr g ⟨v, hv, A, hA, hg⟩⟩

end Finite

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Descent
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The descent

Primes are added as long as this makes the tied Selmer groups modulo `ϖ ^ k`, `1 ≤ k ≤ e`, shorter.
When no prime does, reciprocity bounds the dual Selmer group at the level given by the exponent of
the tied group, and the comparison of the lengths of the two groups gives the bound for the tied
group. All data are treated at once: a prime that is added for one datum has slope `0` for the
others, which means that their classes stay unramified there. Lengths count composition factors, so
that each step lowers the sum of the lengths by at least `1`.

* `New.Selmer.tilting`: off few residues of `a`, the kernel of `a • evγ - evφ` is short.
* `New.Selmer.exists_slope_totalTiedLength_lt`: one step of the descent.
* `New.Selmer.SelmerDatum.length_tiedSelmer_pow_le`: the bound when no step is possible.
* `New.Selmer.exists_isTiedPrimes_card_le_and_length_le`: boundedly many new primes with slopes make
  the tied Selmer groups of finitely many data short.

Throughout, `E` is a number field with a chosen embedding into the algebraic closure `Ω` of `ℚ`
(`New.EmbeddedNumberField`). From the first prime on, `E` is a CM field, `ℓ` is a prime
(`New.ThePrime`) and `S₀` is a finite set of finite places of `E`; for the Selmer data, `O` is the
integer ring of a finite extension of `ℚ_ℓ` (`New.PadicIntegerRing`).

Notions from other files:
* `New.selmerModule ρ S K B`: locally constant cocycles for `ρ` with values in `Bⁿ`, unramified
  outside `S` and obeying the linear relations `K`; `New.QuotSpan a` is the ring `O / a`.
* `New.Selmer.SelmerDatum ℓ S₀ g₀ O n`: a Galois lattice `T = Oⁿ` with local conditions, unramified
  outside a set `T.places ⊆ S₀`, on which `det(g - 1) ≠ 0` for `g = g₀, g₀^{-c}`.
  `T.tiedSelmer R J x i a` is its Selmer group modulo `a`, unramified outside `T.places ∪ R ∪ R̄`,
  with the ties `z(γ) = s • z(φ)` at the primes of `J` and their conjugates, `s` the slope of datum
  `i`. It is `Sel(J)` for `R = J` and `Sel^𝔮(J)` for `R = J ∪ {𝔮}`. The global term `T.globalTerm`
  is the supremum over `a ≠ 0` of the lengths of `Hom_G(T / a, (T / a)^{*c})`, and `T.placesTerm` is
  the sum `lt_S(T)` of the local terms at the places of `T.places` prime to `ℓ`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J x`: a set `J` of primes outside `S₀ ∪ S̄₀` with places,
  Frobenius elements `φ`, tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, all recorded in
  `x`. The first prime `P₀ ∈ J` has slope `0` and its Frobenius element in the set `W`, and `V i`
  holds at `φ` and `φ^{-c}` where the slope for datum `i` is not zero.
* `New.Selmer.IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l`: the prime `P` with data `l` may be added to
  `J` with any slope for datum `i`. In particular `P` and `P̄` lie outside `S₀ ∪ J`, and `V i` holds
  at `φ = l.frob` and `φ^{-c}`.
* `New.Selmer.evalConjPair g`: the evaluation `ev_g` of a function at `g` and at `g^{-c}`, the
  inverse of the complex conjugate of `g`.

## Relation to the literature

Lowering Selmer groups mod ℓ^n by new local conditions at Chebotarev primes with trivial Frobenius
is known in the literature. Related work: Fakhruddin–Khare–Patrikis, Relative deformation theory,
relative Selmer groups, and lifting irreducible Galois representations, 2021; Mazur–Rubin,
Diophantine stability, 2018; Darmon–Diamond–Taylor, Fermat's Last Theorem, 1995.
-/

noncomputable section

namespace New.Selmer

open _root_.Module _root_.IsLocalRing _root_.Module.IsLocalRing _root_.LinearMap

/-! ### Tilting -/

open _root_.Fintype _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Submodule in
/-- Tilting. Let `evγ, evφ` be linear maps to `(O / I) ^ m`, of finite length, and let `C` be a
submodule of their source. For `a` outside at most `card m` residue classes, the kernel of
`a • evγ - evφ` on `C` is no longer than the part of the kernel of `evγ` on `C` that `evφ` maps into
`evγ C`. -/
lemma tilting {O m B : Type*} [CommRing O] [DVR O] [Fintype m] [AddCommGroup B]
    [Module O B] {I : Ideal O} [IsArtinian O (O ⧸ I)] (evγ evφ : B →ₗ[O] m → O ⧸ I)
    (C : Submodule O B) :
    ∃ bad : List (ResidueField O),
      bad.length ≤ card m ∧
      ∀ a : O, residue O a ∉ bad →
        length O ↥(C ⊓ (a • evγ - evφ).ker) ≤ length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) := by
  -- Let `C'` be the sum of all the kernels in `C`; then `evφ C' ≤ evγ C'`. Write `evγ C'` as the
  -- image of a map `π` on a free module `Λ`, and choose `σ : Λ → C'` with `evγ ∘ σ = π` and an
  -- endomorphism `U` of `Λ` with `π ∘ U = evφ ∘ σ`. When `a` is no eigenvalue of `U` modulo the
  -- maximal ideal, `a • evγ - evφ` has no smaller image on `C'` than `evγ`, hence no longer kernel.
  let C' : Submodule O B := ⨆ a : O, C ⊓ (a • evγ - evφ).ker
  have hC' : C' ≤ C := by simp [C']
  have h_image : C' ≤ (C'.map evγ).comap evφ := by
    refine iSup_le fun a z ⟨hzC, hz_ker⟩ ↦ ?_
    have h_val : evγ (a • z) = evφ z := by simpa [sub_eq_zero] using hz_ker
    exact ⟨a • z, C'.smul_mem a (mem_iSup_of_mem a ⟨hzC, hz_ker⟩), h_val⟩
  -- The preimage `Λ` of `evγ C'` in `O ^ m` is free of rank at most `card m`.
  let Λ : Submodule O (m → O) := (C'.map evγ).comap (I.mkQ.compLeft m)
  let π : Λ →ₗ[O] C'.map evγ := (I.mkQ.compLeft m).submoduleComap (C'.map evγ)
  have hπ : Function.Surjective π :=
    submoduleComap_surjective_of_surjective _ _ I.mkQ_surjective.comp_left
  obtain ⟨σ, hσ⟩ : ∃ σ : Λ →ₗ[O] C', evγ.submoduleMap C' ∘ₗ σ = π :=
    projective_lifting_property _ _ (evγ.submoduleMap_surjective C')
  obtain ⟨U, hU⟩ : ∃ U : Λ →ₗ[O] Λ, π ∘ₗ U = evφ.restrict h_image ∘ₗ σ :=
    projective_lifting_property _ _ hπ
  have hσ_apply (u : Λ) : evγ (σ u) = π u := congrArg Subtype.val (LinearMap.congr_fun hσ u)
  have hU_apply (u : Λ) : π (U u) = evφ (σ u) := congrArg Subtype.val (LinearMap.congr_fun hU u)
  refine ⟨(U.charpoly.aroots (ResidueField O)).toList, ?_, fun a ha ↦ ?_⟩
  · grw [Multiset.length_toList, card_roots_map_le_natDegree, charpoly_natDegree, finrank_le,
      finrank_pi]
  -- Off the residual roots of the characteristic polynomial, `det (a - U)` is a unit.
  have h_bij : Function.Bijective (algebraMap O (Λ →ₗ[O] Λ) a - U) := by
    have h_unit : IsUnit (U.charpoly.eval a) := by
      simpa [map_monic_ne_zero, charpoly_monic] using ha
    rwa [eval_charpoly, ← isUnit_iff_isUnit_det, End.isUnit_iff] at h_unit
  -- The map `(a • evγ - evφ) ∘ σ = π ∘ (a - U)` is onto `evγ C'`.
  have h_map : C'.map evγ ≤ C'.map (a • evγ - evφ) := by
    intro x hx
    obtain ⟨u, hu⟩ := hπ.comp h_bij.surjective ⟨x, hx⟩
    refine ⟨σ u, (σ u).property, ?_⟩
    simpa [hσ_apply, hU_apply] using congrArg Subtype.val hu
  have h_ker : C' ⊓ evγ.ker ≤ C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ :=
    le_inf (inf_le_inf_right _ hC')
      (inf_le_left.trans (h_image.trans (comap_mono (map_mono hC'))))
  -- Every map splits the length of `C'` into the lengths of image and kernel.
  have h_split (Φ : B →ₗ[O] m → O ⧸ I) :
      length O (C'.map Φ) + length O ↥(C' ⊓ Φ.ker) = length O C' := by
    rw [← relLength_ker C' Φ, relLength_add_length_inf]
  have h_le : C ⊓ (a • evγ - evφ).ker ≤ C' ⊓ (a • evγ - evφ).ker :=
    le_inf (le_iSup (fun t : O ↦ C ⊓ (t • evγ - evφ).ker) a) inf_le_right
  -- The image has finite length, so it cancels.
  refine (ENat.add_le_add_iff_left (k := length O (C'.map (a • evγ - evφ))) length_ne_top).1 ?_
  calc length O (C'.map (a • evγ - evφ)) + length O ↥(C ⊓ (a • evγ - evφ).ker)
    _ ≤ length O (C'.map (a • evγ - evφ)) + length O ↥(C' ⊓ (a • evγ - evφ).ker) :=
      add_le_add_right (length_mono h_le) _
    _ = length O (C'.map evγ) + length O ↥(C' ⊓ evγ.ker) := by rw [h_split, h_split]
    _ ≤ length O (C'.map (a • evγ - evφ)) + length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) :=
      add_le_add (length_mono h_map) (length_mono h_ker)

/-! ### Levels and the exponent of a Selmer group -/

section Levels

open _root_.Submodule _root_.GRHReadable.Ideal _root_.Ideal

variable {O : Type} [CommRing O] [DVR O]

/-- Let `b = a c` with `a, c ≠ 0`. Multiplication by `c` identifies `O / a` with the `a`-torsion of
`O / b`. -/
lemma exists_injective_quotSpan_onto_torsion {a b c : O} (ha : a ≠ 0) (hc : c ≠ 0)
    (hb : b = a * c) : ∃ f : QuotSpan a →ₗ[O] QuotSpan b,
      Function.Injective f ∧ ∀ y : QuotSpan b, a • y = 0 → ∃ x : QuotSpan a, f x = y := by
  subst hb
  have h_ker : Ideal.span {a} = ker ((Ideal.span {a * c}).mkQ ∘ₗ (c • 1 : O →ₗ[O] O)) :=
    Ideal.ext (by simp [ker_comp, Ideal.mem_span_singleton, mul_comm c, mul_dvd_mul_iff_right hc])
  refine ⟨(Ideal.span {a}).liftQ _ h_ker.le,
    ker_eq_bot.1 ((Ideal.span {a}).ker_liftQ_eq_bot' _ h_ker), fun y hy ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h_dvd : a * c ∣ a * s := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 hy
  obtain ⟨t, rfl⟩ : c ∣ s := (mul_dvd_mul_iff_left ha).1 h_dvd
  exact ⟨Ideal.Quotient.mk _ t, rfl⟩

/-- Let `ϖ` be a uniformizer of `O`. An element of `O / ϖ ^ (i + 1)` that `ϖ ^ i` does not kill is a
unit. -/
lemma isUnit_of_pow_smul_ne_zero {ϖ : O} (hϖ : Irreducible ϖ) {i : ℕ}
    {y : QuotSpan (ϖ ^ (i + 1))} (hy : ϖ ^ i • y ≠ 0) : IsUnit y := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  by_contra h_nonunit
  have h_mem : s ∈ maximalIdeal O := fun h ↦ h_nonunit (h.map _)
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h_mem
  have h_dvd : ϖ ^ (i + 1) ∣ ϖ ^ i * s := by simpa [pow_succ] using mul_dvd_mul_left (ϖ ^ i) h_mem
  exact hy ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 h_dvd)

end Levels

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

/-- Passage to the exponent. Let `E` be a number field embedded in the algebraic closure `Ω` of `ℚ`,
and let `ϖ` be a uniformizer of `O`. The Selmer module modulo `ϖ ^ k` consists of the locally
constant cocycles `z` for `ρ` with values in `(O / ϖ ^ k) ^ n` that are unramified outside `S` and
obey the relations `K`: for each finite family of matrices `f ∈ K` indexed by `Gal(Ω/E)`, the sum
`∑ g, f g • z g` is zero. For some `i ≤ k` this module is no longer than the module modulo `ϖ ^ i`,
and if `i ≠ 0` the latter has a member with a value with a unit coordinate, that is, a member of
order `ϖ ^ i`. -/
lemma exists_length_selmerModule_pow_le {E O n : Type} [Field E] [EmbeddedNumberField E]
    [CommRing O] [DVR O] [Fintype n] [DecidableEq n] (ρ : Gal(Ω/E) → Matrix n n O) {ϖ : O}
    (hϖ : Irreducible ϖ) (S : Set (FinPlace E)) (K : Set (Gal(Ω/E) →₀ Matrix n n O)) (k : ℕ) :
    ∃ i ≤ k,
      length O (selmerModule ρ S K (QuotSpan (ϖ ^ k))) ≤
        length O (selmerModule ρ S K (QuotSpan (ϖ ^ i))) ∧
      (i ≠ 0 → ∃ z ∈ selmerModule ρ S K (QuotSpan (ϖ ^ i)),
        ∃ (g : Gal(Ω/E)) (j : n), IsUnit (z g j)) := by
  classical
  -- Let `ϖ ^ i` be the exponent of the module modulo `ϖ ^ k`.
  let Sel : Submodule O (Gal(Ω/E) → n → QuotSpan (ϖ ^ k)) := selmerModule ρ S K (QuotSpan (ϖ ^ k))
  have hk (z : Sel) : ϖ ^ k • z = 0 :=
    Subtype.ext (funext₂ fun _ _ ↦ smul_quot_eq_zero_of_dvd dvd_rfl _)
  obtain ⟨i, hik, hi, h_min⟩ : ∃ i ≤ k, (∀ z : Sel, ϖ ^ i • z = 0) ∧
      ∀ m < i, ¬∀ z : Sel, ϖ ^ m • z = 0 :=
    have h_ex : ∃ i : ℕ, ∀ z : Sel, ϖ ^ i • z = 0 := ⟨k, hk⟩
    ⟨Nat.find h_ex, Nat.find_min' h_ex hk, Nat.find_spec h_ex, fun _ ↦ Nat.find_min h_ex⟩
  have h_top : Submodule.torsionBy O Sel (ϖ ^ i) = ⊤ := Submodule.eq_top_iff'.2 hi
  -- The module modulo `ϖ ^ i` is the `ϖ ^ i`-torsion of the module modulo `ϖ ^ k`, so all of it.
  obtain ⟨f, hf, h_onto⟩ : ∃ f : QuotSpan (ϖ ^ i) →ₗ[O] QuotSpan (ϖ ^ k), Injective f ∧
      ∀ y : QuotSpan (ϖ ^ k), ϖ ^ i • y = 0 → ∃ x : QuotSpan (ϖ ^ i), f x = y :=
    exists_injective_quotSpan_onto_torsion (pow_ne_zero i hϖ.ne_zero)
      (pow_ne_zero (k - i) hϖ.ne_zero) (pow_mul_pow_sub ϖ hik).symm
  refine ⟨i, hik, ?_, fun hi₀ ↦ ?_⟩
  · rw [← length_torsionBy_selmerModule ρ S K hf h_onto, h_top, length_top]
  -- A member that `ϖ ^ (i - 1)` does not kill has a value with a unit coordinate.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi₀
  obtain ⟨z, hz⟩ : ∃ z : Sel, ϖ ^ m • z ≠ 0 := not_forall.1 (h_min m m.lt_succ_self)
  obtain ⟨z', rfl⟩ : z ∈ (selmerModuleMapOfInjective ρ S K hf).range :=
    Submodule.eq_top_iff'.1 ((range_selmerModuleMapOfInjective ρ S K hf h_onto).trans h_top) z
  have hz' : ϖ ^ m • z' ≠ 0 := fun h ↦ hz (by rw [← map_smul, h, map_zero])
  obtain ⟨g, j, h_val⟩ : ∃ (g : Gal(Ω/E)) (j : n), ϖ ^ m • z'.val g j ≠ 0 := by
    by_contra! h_zero
    exact hz' (Subtype.ext (funext₂ h_zero))
  exact ⟨z', z'.property, g, j, isUnit_of_pow_smul_ne_zero hϖ h_val⟩

/-! ### Room for slopes -/

/-- In a local ring whose residue field has `q` elements, a set of fewer than `q - 1` residues
misses the residue of some unit. -/
lemma exists_unit_residue_notMem {O : Type} [CommRing O] [IsLocalRing O]
    {bad : Finset (ResidueField O)} (h_room : #bad + 1 < Nat.card (ResidueField O)) :
    ∃ s : Oˣ, residue O s ∉ bad := by
  classical
  have : Finite (ResidueField O) := Nat.finite_of_card_ne_zero (by lia)
  have := Fintype.ofFinite (ResidueField O)
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card (t := (univ : Finset (ResidueField O)))
    ((card_insert_le 0 bad).trans_lt (by simpa using h_room))
  obtain ⟨s, rfl⟩ := residue_surjective r
  obtain ⟨hs_unit, hs_bad⟩ : IsUnit s ∧ residue O s ∉ bad := by simpa using hr
  exact ⟨hs_unit.unit, hs_bad⟩

/-- Strict monotonicity of finite sums in `ℕ∞`: if `f ≤ g` on `s`, the terms of `g` are finite and
`f b < g b` for some `b ∈ s`, then the sum of `f` is smaller than the sum of `g`. -/
lemma sum_lt_sum_of_ne_top {α : Type} {s : Finset α} {f g : α → ℕ∞} (h_le : ∀ a ∈ s, f a ≤ g a)
    (h_fin : ∀ a ∈ s, g a ≠ ⊤) {b : α} (hb : b ∈ s) (h_lt : f b < g b) :
    ∑ a ∈ s, f a < ∑ a ∈ s, g a := by
  classical
  have h_rest : ∑ a ∈ s.erase b, f a ≤ ∑ a ∈ s.erase b, g a :=
    sum_le_sum fun a ha ↦ h_le a (mem_of_mem_erase ha)
  rw [← add_sum_erase s f hb, ← add_sum_erase s g hb]
  refine WithTop.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ?_ h_rest) h_lt h_rest
  exact ENat.sum_ne_top.2 fun a ha ↦ h_fin a (mem_of_mem_erase ha)

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

/-! ### The first prime -/

/-- Let `g₀` be inertial at a place of `S₀` prime to `ℓ`, and let `W` be a neighbourhood of `g₀`.
Then there is a prime `P₀` with data `l`, whose norm no prime of `S₀` divides, such that `{P₀}`,
with all slopes `0`, satisfies `IsTiedPrimes`. That is, `P₀` has prime norm, differs from its
complex conjugate `P̄₀`, both lie outside `S₀`, and the conditions on later primes are empty. The
condition on the norm lets the Greenberg–Wiles count keep its extra primes away from `P₀` and
`P̄₀`. -/
lemma exists_isTiedPrimes_singleton {O ι : Type} [CommRing O] {W : Set Gal(Ω/E)}
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) (hW : W ∈ nhds g₀)
    (V : ι → Gal(Ω/E) → Prop) (N : ℕ) :
    ∃ (P₀ : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsTiedPrimes ℓ S₀ V W N P₀ {P₀} fun _ : FinPlace E ↦ (l, (0 : ι → O)) := by
  -- Avoid the primes that divide the norm of a prime of `S₀`; these include `S₀`.
  let R : Set (FinPlace E) := ⋃ v ∈ S₀, placesDividing E v.q
  have hR : R.Finite := S₀.finite_toSet.biUnion fun v _ ↦
    have : NeZero v.q := ⟨v.one_lt_q.ne_bot⟩
    finite_natCast_mem v.q
  have hS₀ (v : FinPlace E) (hv : v ∈ S₀) : v ∈ R := Set.mem_biUnion hv v.1.absNorm_mem
  have hg₀R : g₀ ∈ inertiaAbove (R \ (.conjClosure (∅ : Finset (FinPlace E)) ∪
      placesDividing E ℓ)) := by
    obtain ⟨v, ⟨hvS, hvℓ⟩, hv⟩ := hg₀
    exact ⟨v, ⟨hS₀ v hvS, by simpa using hvℓ⟩, hv⟩
  obtain ⟨P₀, hP₀, h_prime, l, hl_near, -, hl_anti⟩ :=
    exists_isAuxPrimeDataAt N ∅ hR (Subgroup.subset_normalClosure hg₀R) hW
  obtain ⟨hP₀R, hP₀R'⟩ : P₀ ∉ R ∧ star P₀ ∉ R := not_or.1 hP₀
  -- If `v ∈ S₀` divided the prime number `P₀.q`, then `P₀.q ∣ v.q` and `P₀` would divide `v.q`.
  have h_norm (v : FinPlace E) (hv : v ∈ S₀) : v ∉ placesDividing E P₀.q := fun hvP ↦ by
    obtain h_coprime | h_dvd := Nat.coprime_or_dvd_of_prime h_prime v.q
    · exact natCast_notMem_of_coprime h_coprime hvP v.1.absNorm_mem
    · exact hP₀R (Set.mem_biUnion hv (P₀.1.mem_of_dvd (Nat.cast_dvd_cast h_dvd) P₀.1.absNorm_mem))
  have h_split : star P₀ ≠ P₀ := (hl_anti _ Set.subset_union_right).star_ne
  have h_notMem : P₀ ∉ S₀ ∧ star P₀ ∉ S₀ := ⟨mt (hS₀ P₀) hP₀R, mt (hS₀ (star P₀)) hP₀R'⟩
  have h_aux : IsAuxiliary S₀ {P₀} := by simpa [IsAuxiliary, h_prime, h_split] using h_notMem
  exact ⟨P₀, l,
    { auxiliary := h_aux
      first_mem := mem_singleton_self P₀
      isAuxPrimeDataAt := by simpa using hl_anti _ Set.subset_union_right
      char_frob_eq_ite := by simp +contextual
      first_frob_mem := hl_near
      first_slope := rfl
      notMem_placesDividing := by simpa using h_norm
      frob_of_slope_ne_zero := by simp }⟩

variable {O ι : Type} [CommRing O] [PadicIntegerRing O ℓ]

namespace SelmerDatum

variable {M N : ℕ} {a : O} {n : Type} [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

/-! ### Adding a prime -/

/-- Let `T` be a Selmer datum over `O`, the integer ring of a finite extension of `ℚ_ℓ`. A tied
Selmer group of `T` modulo a divisor `a` of `ℓ ^ M` is finite. -/
lemma finite_tiedSelmer (ha : a ∣ ℓ ^ M) (R J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) (i : ι) :
    Finite (T.tiedSelmer R J x i a) :=
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) ha⟩
  finite_selmerModule ha (T.isLocallyConstant M) (Finset.finite_toSet _) _

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i j : ι}

open scoped _root_.Classical in
/-- Let `J` satisfy `IsTiedPrimes ℓ S₀ V W N P₀ J x`: its primes lie outside `S₀ ∪ S̄₀` and come
with a place, a Frobenius element, the tame generator `γ_v = (x v).1.tameGenerator`, a character to
`ℤ / ℓ ^ N` and slopes. Let `a ∣ ℓ ^ M`, let `R` be any finite set of places and `K` any set of
linear relations between the values of a function on `Gal(Ω/E)`. If a locally constant cocycle with
values in `(O / a) ^ n` satisfies the relations `K`, is unramified outside `T.places ∪ J ∪ J̄` and
vanishes at `γ_v` and `γ_v^{-c} = (conjGal γ_v)⁻¹` for all `v ∈ J \ R`, then it is unramified
outside `T.places ∪ R ∪ R̄`. -/
lemma selmerModule_inf_ker_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    (R : Finset (FinPlace E)) (K : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    selmerModule T.ρ (unionWithConj T.places J) K (QuotSpan a) ⊓
        ker (pi fun v : ↥(J \ R) ↦ evalConjPair (x v).1.tameGenerator) ≤
      selmerModule T.ρ (unionWithConj T.places R) K (QuotSpan a) := by
  rintro c ⟨hc, hc_zero⟩
  refine mem_selmerModule_of_eq_zero_on_inertiaAbove hc .rfl fun v hv ↦ ?_
  obtain ⟨hvS, w, hw, hvw⟩ : v ∉ T.places ∧ ∃ w ∈ J \ R, v = w ∨ v = star w := by
    grind only [unionWithConj, = mem_union, = mem_image, = mem_sdiff, = Set.mem_sdiff, = mem_coe]
  have h_anti := hp.isAuxPrimeDataAt w (sdiff_subset hw)
  obtain ⟨-, -, hγ : h_anti.isPlaceOver.tameGenerator = (x w).1.tameGenerator⟩ := h_anti.tame_gen
  have h_unr : ∀ g ∈ inertiaAbove {v}, T.ρ g = 1 := by
    rintro g ⟨u, rfl, hu⟩
    exact T.unramified g ⟨u, hvS, hu⟩
  have h_zero (b : Bool) : c (idOrConjInv b (x w).1.tameGenerator) = 0 :=
    funext fun k ↦ congrFun₂ hc_zero ⟨w, hw⟩ (b, k)
  -- A cocycle that vanishes at the tame generator on the side of `v` is unramified at `v`.
  obtain ⟨b, _, -, h_side⟩ := exists_conj_side_detects (nsmul_quot_eq_zero ha)
    h_anti.isPlaceOver h_anti.notMem h_unr hvw
  rw [hγ] at h_side
  obtain ⟨h_inertia, -⟩ := h_side c hc (h_zero b)
  exact h_inertia

/-- Slope `0` means unramified. Let `T` be a Selmer datum: a lattice `O ^ n` with Galois action
`T.ρ`, unramified outside `T.places`. The relations `T.classRelations` are its local conditions
above `ℓ` and vanishing at `T.γ`, a fixed inertia element acting by a scalar, which picks one
cocycle in each class. Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: `J` is a set of auxiliary primes
outside `S₀` with first prime `P₀`. For each `v ∈ J`, `x v` gives a tame generator `γ_v`, a
Frobenius element `φ_v`, a character to `ℤ / ℓ ^ N` and slopes `(x v).2 i`. Let `a ∣ ℓ ^ M`. The
group `T.tiedSelmer J J x i a` consists of the cocycles `z` modulo `a` that obey `T.classRelations`,
are unramified outside `T.places ∪ J ∪ J̄` (first `J`) and satisfy the ties
`z(γ_v) = slope • z(φ_v)` at the primes `v ∈ J` and their conjugates (second `J`). If the slopes
`(x v).2 i` of datum `i` are all `0`, so that the ties read `z(γ_v) = 0`, then these cocycles are
unramified outside `T.places`: they lie in `selmerModule T.ρ T.places T.classRelations (QuotSpan
a)`, the Selmer group without auxiliary primes. -/
lemma tiedSelmer_le_of_slope_eq_zero (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    (h_slope : ∀ v ∈ J, (x v).2 i = 0) :
    T.tiedSelmer J J x i a ≤ selmerModule T.ρ T.places T.classRelations (QuotSpan a) := by
  classical
  intro c hc
  obtain ⟨-, -, h_ties : c ∈ obeying (tieRelations J x i) (QuotSpan a), -⟩ :=
    mem_selmerModule_iff.1 (mem_selmerModule_of_subset hc Set.subset_union_right .rfl)
  -- The ties at `v` and at its conjugate have slope `0`.
  have h_zero (v : FinPlace E) (hv : v ∈ J) (b : Bool) :
      c (idOrConjInv b (x v).1.tameGenerator) = 0 := by
    rw [mem_obeying_tieRelations_iff.1 h_ties v hv b, h_slope v hv, zero_smul]
  have h_ker : c ∈ ker (pi fun v : ↥(J \ ∅) ↦ evalConjPair (O := O) (x v).1.tameGenerator) := by
    ext ⟨v, hv⟩ ⟨b, k⟩
    exact congrFun (h_zero v (sdiff_subset hv) b) k
  exact mem_selmerModule_of_subset (T.selmerModule_inf_ker_le hp ha ∅ _ ⟨hc, h_ker⟩)
    Set.subset_union_left (by simp [unionWithConj])

open scoped _root_.Classical in
/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: `J` is a set of primes outside `S₀` with data and
slopes `x` to level `ℓ ^ N`, first prime `P₀` of slope `0` with Frobenius element in `W`, and `V j`
true at Frobenius elements where the slope for `j` is not zero. Let `P` with data `l` be a new
auxiliary prime for a datum `i`: it may be added to `J` with any slope for `i`. Let `a ∣ ℓ ^ M` and
`γ = l.tameGenerator`. Consider a cocycle modulo `a` with the local conditions of `T` and the ties
`z(γ_v) = slope • z(φ_v)` of datum `j` at `v ∈ J` and `v̄`, unramified outside
`T.places ∪ J ∪ J̄ ∪ {P, P̄}`. If it vanishes at `γ` and at `γ^{-c} = (conjGal γ)⁻¹`, then it is
unramified at `P` and `P̄`, hence lies in the tied Selmer group of `J`. -/
lemma tiedSelmer_insert_inf_ker_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) {P : FinPlace E}
    {l : AuxPrimeData E (ℓ ^ N)} (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (ha : a ∣ ℓ ^ M) :
    T.tiedSelmer (insert P J) J x j a ⊓ ker (evalConjPair l.tameGenerator) ≤
      T.tiedSelmer J J x j a := by
  -- Add `P` with slope `0` to the set of tied primes; it is the only member of `insert P J \ J`.
  have h_ker : ker (pi fun v : ↥(insert P J \ J) ↦
        evalConjPair (update x P (l, Pi.single i 0) v).1.tameGenerator) =
      (ker (evalConjPair l.tameGenerator) : Submodule O (Gal(Ω/E) → n → QuotSpan a)) := by
    simp [hl.notMem, ker_pi, iInf_subtype]
  rw [tiedSelmer, tiedSelmer, ← h_ker]
  exact T.selmerModule_inf_ker_le (hp.insert_of_isNewAuxiliaryPrime hl 0) ha J
    (T.classRelations ∪ tieRelations J x j)

open scoped _root_.Classical in
/-- Add a prime `𝔮 = P` outside `J`, with Frobenius element `l.frob`, tame generator
`l.tameGenerator` and slopes `s`. The tied Selmer group `Sel(J)` of the Selmer datum `T` modulo
`a` for the index `j` consists of the cocycles with the local conditions of `T`, unramified outside
`T.places ∪ J ∪ J̄`, with `z(γ_v) = slope • z(φ_v)` at `v ∈ J` and `v̄`. A member `z` of the new
group `Sel(J ∪ {𝔮})` lies in `Sel^𝔮(J)` (ties only at `J`, ramification allowed also at `𝔮` and
`𝔮̄`) and satisfies the tie `ev_γ z = s j • ev_φ z`, where `ev_g = evalConjPair g` evaluates at `g`
and at `g^{-c} = (conjGal g)⁻¹`, the inverse of its complex conjugate. -/
lemma tiedSelmer_update_le {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)} (hP : P ∉ J) (s : ι → O) :
    T.tiedSelmer (insert P J) (insert P J) (update x P (l, s)) j a ≤
      T.tiedSelmer (insert P J) J x j a ⊓
        ker (evalConjPair l.tameGenerator - s j • evalConjPair l.frob) := by
  intro c hc
  have h_old : tieRelations (n := n) J x j ⊆ tieRelations (insert P J) (update x P (l, s)) j := by
    rintro r ⟨⟨⟨v, hv⟩, b⟩, rfl⟩
    exact ⟨(⟨v, mem_insert_of_mem hv⟩, b), by simp [ne_of_mem_of_not_mem hv hP]⟩
  have h_new (b : Bool) : c (idOrConjInv b l.tameGenerator) = s j • c (idOrConjInv b l.frob) := by
    have h_rel : Finsupp.single (idOrConjInv b l.tameGenerator) 1 -
        Finsupp.single (idOrConjInv b l.frob) (s j • 1) ∈
          tieRelations (n := n) (insert P J) (update x P (l, s)) j :=
      ⟨(⟨P, mem_insert_self P J⟩, b), by simp⟩
    obtain ⟨-, -, h_obey, -⟩ := mem_selmerModule_iff.1 hc
    simpa [sub_eq_zero, funext_iff, Matrix.one_apply] using mem_obeying.1 h_obey _ (.inr h_rel)
  refine ⟨mem_selmerModule_of_subset hc (Set.union_subset_union_right _ h_old) .rfl, ?_⟩
  ext ⟨b, k⟩
  simp [evalConjPair_apply, h_new b]

open scoped _root_.Classical in
/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold. Let `𝔮 = P` with data `l` be a new auxiliary prime
for datum `i`: it can be added to `J` with any slope for `i`. Let `φ = l.frob`,
`γ = l.tameGenerator`, `g^{-c}` the inverse of the complex conjugate of `g`, and `a ∣ ℓ ^ M`. For
units `u` outside at most `2 · rank T` (`= 2 · card n`) residue classes, adding `𝔮` with slope `u⁻¹`
gives a tied Selmer group no longer than the part of the old group `Sel(J)` in `T.frobInTameImage`:
the `z` whose values at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of a class with the ties of `J`
that may ramify also at `𝔮` and `𝔮̄`. -/
lemma exists_length_tiedSelmer_insert_le [DecidableEq ι] (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (ha : a ∣ ℓ ^ M) :
    ∃ bad : Finset (ResidueField O), #bad ≤ 2 * Fintype.card n ∧
      ∀ u : Oˣ, residue O u ∉ bad →
        length O (T.tiedSelmer (insert P J) (insert P J) (update x P (l, Pi.single i ↑u⁻¹)) i a) ≤
          length O ↥(T.tiedSelmer J J x i a ⊓ T.frobInTameImage J x i a P l) := by
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) ha⟩
  let C : Submodule O (Gal(Ω/E) → n → QuotSpan a) := T.tiedSelmer (insert P J) J x i a
  obtain ⟨bad, h_card, h_bad⟩ := tilting (m := Bool × n) (I := Ideal.span {a})
    (evalConjPair l.tameGenerator) (evalConjPair l.frob) C
  refine ⟨bad.toFinset, bad.toFinset_card_le.trans (by simpa using h_card), fun u hu ↦ ?_⟩
  -- The tie with slope `u⁻¹` says that `u • ev_γ = ev_φ`.
  calc
    _ ≤ length O ↥(C ⊓ ker ((u : O) • evalConjPair l.tameGenerator - evalConjPair l.frob)) := by
      refine length_mono ((T.tiedSelmer_update_le hl.notMem _).trans (inf_le_inf_left C ?_))
      simp +contextual [smul_smul, SetLike.le_def, sub_eq_zero]
    _ ≤ length O ↥(C ⊓ ker (evalConjPair l.tameGenerator) ⊓ T.frobInTameImage J x i a P l) :=
      h_bad u (mt List.mem_toFinset.2 hu)
    _ ≤ length O ↥(T.tiedSelmer J J x i a ⊓ T.frobInTameImage J x i a P l) :=
      length_mono (inf_le_inf_right _ (T.tiedSelmer_insert_inf_ker_le hp hl ha))

/-! ### The end of the descent -/

/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: primes outside `S₀` with data and slopes to level
`ℓ ^ N`, the first one `P₀` with slope `0` and Frobenius element in `W`, and `V i` at Frobenius
elements with nonzero slope for `i`; here `V i g` says that `g` acts trivially on `T / ℓ ^ M`. Let
`M < N` and `a ∣ ℓ ^ M`. The tied Selmer group `Sel(J)` consists of the cocycles modulo `a` with the
local conditions of `T`, unramified outside `T.places ∪ J ∪ J̄`, with the ties
`z(γ_v) = slope • z(φ_v)` at `v ∈ J` and `v̄`. Suppose that some member has a value with a unit
coordinate, and that for every new auxiliary prime `P` (one that can be added to `J` with any slope
for `i`), with Frobenius element `φ` and tame generator `γ`, each member lies in
`T.frobInTameImage`: its values at `φ, φ^{-c}` are the values at `γ, γ^{-c}` of a class with the
ties of `J` that may ramify also at `P` and `P̄`. Then `Sel(J)` has length at most `T.globalTerm`
plus `T.placesTerm`. -/
lemma length_tiedSelmer_le_of_isUnit (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (h_unit : ∃ z ∈ T.tiedSelmer J J x i a, ∃ (g : Gal(Ω/E)) (k : n), IsUnit (z g k))
    (h_le_frobInTameImage : ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
      T.tiedSelmer J J x i a ≤ T.frobInTameImage J x i a P l) :
    length O (T.tiedSelmer J J x i a) ≤ T.globalTerm + T.placesTerm := by
  obtain ⟨z, hz, hz_unit⟩ := h_unit
  -- Counting compares `Sel(J)` with its dual, and reciprocity bounds the dual.
  obtain ⟨A, R, h_count⟩ := T.exists_length_tiedSelmer_le hJ hV hN ha
  calc length O (T.tiedSelmer J J x i a)
    _ ≤ length O (T.dualSelmer hJ hV hN ha A R) + T.placesTerm := h_count
    _ ≤ T.globalTerm + T.placesTerm := add_le_add_left
      (T.length_dualSelmer_le hJ hV hN ha A R hz hz_unit
        fun P l hl ↦ h_le_frobInTameImage P l hl hz) _

/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: primes outside `S₀` with data and slopes to level
`ℓ ^ N`, the first one `P₀` with slope `0` and Frobenius element in `W`, and `V i` at Frobenius
elements with nonzero slope for `i`; here `V i g` says that `g` acts trivially on `T / ℓ ^ M`. Let
`M < N` and let `ϖ` be a uniformizer with `ϖ ^ e ∣ ℓ ^ M`. The tied Selmer group `Sel(J)` consists
of the cocycles with the local conditions of `T`, unramified outside `T.places ∪ J ∪ J̄`, with the
ties `z(γ_v) = slope • z(φ_v)` at `v ∈ J` and `v̄`. Suppose that modulo `ϖ ^ k`, for all `1 ≤ k ≤ e`
and all new auxiliary primes `P` (those that can be added to `J` with any slope for `i`), each
member lies in `T.frobInTameImage`: its values at the Frobenius element `φ` and at `φ^{-c}` are the
values at the tame generator `γ` and at `γ^{-c}` of a class with the ties of `J` that may ramify
also at `P` and `P̄`. Then `Sel(J)` modulo `ϖ ^ e` has length at most `T.globalTerm` plus
`T.placesTerm`. -/
lemma length_tiedSelmer_pow_le {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ}
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1)
    (hN : M < N) (he : ϖ ^ e ∣ ℓ ^ M)
    (h_le_frobInTameImage : ∀ k ∈ Icc 1 e, ∀ (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)),
      IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l →
        T.tiedSelmer J J x i (ϖ ^ k) ≤ T.frobInTameImage J x i (ϖ ^ k) P l) :
    length O (T.tiedSelmer J J x i (ϖ ^ e)) ≤ T.globalTerm + T.placesTerm := by
  -- Pass to a level `ϖ ^ k` where the group is no shorter and, unless `k = 0`, has a unit value.
  obtain ⟨k, hk, h_le, h_unit⟩ := exists_length_selmerModule_pow_le T.ρ hϖ
    (unionWithConj T.places J) (T.classRelations ∪ tieRelations J x i) e
  refine h_le.trans ?_
  obtain rfl | hk₀ := eq_or_ne k 0
  · have : Subsingleton (QuotSpan (ϖ ^ 0)) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact length_eq_zero.trans_le zero_le
  · exact T.length_tiedSelmer_le_of_isUnit hJ hV hN ((pow_dvd_pow ϖ hk).trans he) (h_unit hk₀)
      (h_le_frobInTameImage k (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk₀, hk⟩))

end SelmerDatum

variable {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O (n i))

/-! ### The loop over all data and levels -/

section Steps

variable {M N : ℕ} {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E}
  {J : Finset (FinPlace E)} {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped _root_.Classical in
/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: primes outside `S₀`, the first one `P₀` with
Frobenius element in `W`, with slopes and with data in `AuxPrimeData E (ℓ ^ N)`. Let `P` with data
`l` be a new auxiliary prime for `i`: one that can be added to `J` with any slope for `i`, so
`P, P̄ ∉ S₀ ∪ J` and `V i` holds at `l.frob`. Let `ϖ ^ e ∣ ℓ ^ M` and let the residue field be
finite with more than `2 · card (n i) · e + 1` elements. Suppose that, for some `1 ≤ k ≤ e`, some
member of the tied Selmer group of `T i` modulo `ϖ ^ k` does not lie in `frobInTameImage`: its
values at `φ, φ^{-c}` (`φ = l.frob`) are not the values at `γ, γ^{-c}` (`γ = l.tameGenerator`) of a
class with the ties of `J` that may ramify also at `P` and `P̄`. Then `P` can be added, with a unit
slope for datum `i` and slope `0` for the others, so that `totalTiedLength`, the sum over all data
and all levels `ϖ ^ m`, `1 ≤ m ≤ e`, of the lengths of the tied Selmer groups, drops. -/
lemma exists_slope_totalTiedLength_lt [Fintype ι] [DecidableEq ι] {ϖ : O} {e k : ℕ} {i : ι}
    (h_room : 2 * Fintype.card (n i) * e + 1 < Nat.card (ResidueField O))
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) {P : FinPlace E} {l : AuxPrimeData E (ℓ ^ N)}
    (hl : IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l) (he : ϖ ^ e ∣ ℓ ^ M) (hk : k ∈ Icc 1 e)
    (h_fail : ¬(T i).tiedSelmer J J x i (ϖ ^ k) ≤ (T i).frobInTameImage J x i (ϖ ^ k) P l) :
    ∃ s : Oˣ, totalTiedLength T ϖ e (insert P J) (update x P (l, Pi.single i ↑s)) <
      totalTiedLength T ϖ e J x := by
  have h_dvd (m : ℕ) (hm : m ∈ Icc 1 e) : ϖ ^ m ∣ ℓ ^ M :=
    (pow_dvd_pow ϖ (mem_Icc.1 hm).2).trans he
  let x' (u : Oˣ) : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O) :=
    update x P (l, Pi.single i ↑u⁻¹)
  -- At each level `m`, at most `2 · card (n i)` residues in `bad m` are to be avoided, so some unit
  -- `u` is good for all levels.
  choose! bad h_card h_bad using fun (m : ℕ) (hm : m ∈ Icc 1 e) ↦
    (T i).exists_length_tiedSelmer_insert_le hJ hl (h_dvd m hm)
  have h_all : #((Icc 1 e).biUnion bad) ≤ 2 * Fintype.card (n i) * e := by
    simpa [mul_comm] using card_biUnion_le_card_mul (Icc 1 e) bad _ h_card
  obtain ⟨u, hu⟩ := exists_unit_residue_notMem ((Nat.add_le_add_right h_all 1).trans_lt h_room)
  have h_row (m : ℕ) (hm : m ∈ Icc 1 e) :
      length O ((T i).tiedSelmer (insert P J) (insert P J) (x' u) i (ϖ ^ m)) ≤
        length O ↥((T i).tiedSelmer J J x i (ϖ ^ m) ⊓ (T i).frobInTameImage J x i (ϖ ^ m) P l) :=
    h_bad m hm u fun h ↦ hu (mem_biUnion.2 ⟨m, hm, h⟩)
  -- No group grows: for the other data the slope is `0`, so the new group lies in the old one.
  have h_le (j : ι) (m : ℕ) (hm : m ∈ Icc 1 e) :
      length O ((T j).tiedSelmer (insert P J) (insert P J) (x' u) j (ϖ ^ m)) ≤
        length O ((T j).tiedSelmer J J x j (ϖ ^ m)) := by
    obtain rfl | hj := eq_or_ne j i
    · exact (h_row m hm).trans (length_mono inf_le_left)
    · refine length_mono (((T j).tiedSelmer_update_le hl.notMem _).trans ?_)
      simpa [hj] using (T j).tiedSelmer_insert_inf_ker_le hJ hl (h_dvd m hm)
  have h_fin (j : ι) (m : ℕ) (hm : m ∈ Icc 1 e) :
      length O ((T j).tiedSelmer J J x j (ϖ ^ m)) ≠ ⊤ :=
    have := (T j).finite_tiedSelmer (h_dvd m hm) J J x j
    length_ne_top
  -- Where the inclusion fails, the group gets shorter.
  have h_lt : length O ((T i).tiedSelmer (insert P J) (insert P J) (x' u) i (ϖ ^ k)) <
      length O ((T i).tiedSelmer J J x i (ϖ ^ k)) := by
    refine (h_row k hk).trans_lt ?_
    rw [← relLength_add_length_inf ((T i).tiedSelmer J J x i (ϖ ^ k))
      ((T i).frobInTameImage J x i (ϖ ^ k) P l)]
    exact ENat.lt_add_left (ne_top_of_le_ne_top (h_fin i k hk) (length_mono inf_le_left))
      (pos_iff_ne_zero.2 (mt relLength_eq_zero.1 h_fail))
  exact ⟨u⁻¹, sum_lt_sum_of_ne_top (fun (j, m) h_mem ↦ h_le j m (mem_product.1 h_mem).2)
    (fun (j, m) h_mem ↦ h_fin j m (mem_product.1 h_mem).2) (mk_mem_product (mem_univ i) hk) h_lt⟩

/-- Let `IsTiedPrimes ℓ S₀ V W N P₀ J x` hold: primes outside `S₀` with data and slopes to level
`ℓ ^ N`, the first one `P₀` with slope `0` and Frobenius element in `W`, and `V i` at Frobenius
elements with nonzero slope for `i`; here `V i g` says that `g` acts trivially on `T i / ℓ ^ M`. Let
`M < N`, let `ϖ` be a uniformizer with `ϖ ^ e ∣ ℓ ^ M`, and let the residue field be finite with
more than `2 · card (n i) · e + 1` elements for all `i`. Then there are tied primes `J'` with data
`x'` and the same `P₀` whose number is at most `#J + totalTiedLength`, the latter summing the
lengths of the tied Selmer groups for `J` over all data and all levels `ϖ ^ k`, `1 ≤ k ≤ e`, and
whose tied Selmer groups modulo `ϖ ^ e` have length at most `globalTerm` plus `placesTerm`. -/
lemma exists_isTiedPrimes_length_tiedSelmer_le [Fintype ι] {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ}
    (h_room : ∀ i : ι, 2 * Fintype.card (n i) * e + 1 < Nat.card (ResidueField O))
    (hV : ∀ (i : ι) (g : Gal(Ω/E)), V i g ↔ reduceModPow ℓ M (T i).ρ g = 1) (hN : M < N)
    (he : ϖ ^ e ∣ ℓ ^ M) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J x) :
    ∃ (J' : Finset (FinPlace E)) (x' : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)),
      IsTiedPrimes ℓ S₀ V W N P₀ J' x' ∧
      (#J' : ℕ∞) ≤ #J + totalTiedLength T ϖ e J x ∧
      ∀ i : ι,
        length O ((T i).tiedSelmer J' J' x' i (ϖ ^ e)) ≤ (T i).globalTerm + (T i).placesTerm := by
  classical
  -- Among the sets of tied primes whose size plus sum of lengths is at most that of `(J, x)`, take
  -- one with the least sum of lengths.
  let Good : Set (Finset (FinPlace E) × (FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O))) :=
    {p | IsTiedPrimes ℓ S₀ V W N P₀ p.1 p.2 ∧
      #p.1 + totalTiedLength T ϖ e p.1 p.2 ≤ #J + totalTiedLength T ϖ e J x}
  obtain ⟨⟨J', x'⟩, ⟨hJ', h_total⟩, h_min⟩ :=
    (InvImage.wf (fun p ↦ totalTiedLength T ϖ e p.1 p.2) wellFounded_lt).has_min Good
      ⟨(J, x), hJ, le_rfl⟩
  refine ⟨J', x', hJ', le_of_add_le_left h_total, fun i ↦
    (T i).length_tiedSelmer_pow_le hϖ hJ' (hV i) hN he fun k hk P l hl ↦ ?_⟩
  -- If an inclusion failed, a further step would be possible.
  by_contra h_fail
  obtain ⟨s, h_lt⟩ := exists_slope_totalTiedLength_lt T (h_room i) hJ' hl he hk h_fail
  let x'' : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O) := update x' P (l, Pi.single i ↑s)
  -- One more prime is paid for by the drop of the sum.
  have h_total' : #(insert P J') + totalTiedLength T ϖ e (insert P J') x'' ≤
      #J' + totalTiedLength T ϖ e J' x' := by
    rw [card_insert_of_notMem hl.notMem, Nat.cast_succ, add_assoc, add_comm 1]
    exact add_le_add_right (Order.add_one_le_of_lt h_lt) _
  exact h_min (insert P J', x'') ⟨hJ'.insert_of_isNewAuxiliaryPrime hl s, h_total'.trans h_total⟩
    h_lt

end Steps

/-- Let `ϖ ^ e ∣ ℓ ^ M`, and fix any `V` and `W`. `IsTiedPrimes ℓ S₀ V W N P₀ J x` says that the
primes of `J` lie outside `S₀` and carry slopes `(x v).2` and data in `AuxPrimeData E (ℓ ^ N)`
(place, Frobenius element `φ_v`, tame generator `γ_v`, character to `ℤ / ℓ ^ N`), with `φ_v ∈ W`
for `v = P₀` and `V i` at `φ_v` where the slope for `i` is not zero. A tied Selmer group consists of
the cocycles with the local conditions of its datum, unramified outside its places, `J` and `J̄`,
with `z(γ_v) = slope • z(φ_v)` at `v ∈ J` and `v̄`. If all slopes are `0`, the sum
`totalTiedLength` of the lengths of these groups for all data `T i` modulo `ϖ ^ k`, `1 ≤ k ≤ e`,
has a finite bound `b` that depends neither on `N` nor on `P₀`, `J` and `x`. The proof takes the
sum of the lengths of the groups `Sel(∅)` without auxiliary primes. -/
lemma exists_totalTiedLength_le [Fintype ι] (V : ι → Gal(Ω/E) → Prop) (W : Set Gal(Ω/E)) {ϖ : O}
    {e M : ℕ} (he : ϖ ^ e ∣ ℓ ^ M) :
    ∃ b : ℕ, ∀ {N : ℕ} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
      {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)},
      IsTiedPrimes ℓ S₀ V W N P₀ J x → (∀ v ∈ J, (x v).2 = 0) → totalTiedLength T ϖ e J x ≤ b := by
  have h_dvd (k : ℕ) (hk : k ∈ Icc 1 e) : ϖ ^ k ∣ ℓ ^ M :=
    (pow_dvd_pow ϖ (mem_Icc.1 hk).2).trans he
  -- The groups `Sel(∅)` are finite.
  have h_fin (i : ι) (k : ℕ) (hk : k ∈ Icc 1 e) :
      length O (selmerModule (T i).ρ (T i).places (T i).classRelations (QuotSpan (ϖ ^ k))) ≠ ⊤ :=
    have : NeZero (ϖ ^ k) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) (h_dvd k hk)⟩
    have := finite_selmerModule (h_dvd k hk) ((T i).isLocallyConstant M) (T i).places.finite_toSet
      (T i).classRelations
    length_ne_top
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ∑ p ∈ (univ : Finset ι) ×ˢ Icc 1 e,
      length O (selmerModule (T p.1).ρ (T p.1).places (T p.1).classRelations
        (QuotSpan (ϖ ^ p.2))) :=
    ENat.ne_top_iff_exists.1
      (ENat.sum_ne_top.2 fun (i, k) h_mem ↦ h_fin i k (mem_product.1 h_mem).2)
  refine ⟨b, fun hJ h_slope ↦ ?_⟩
  rw [totalTiedLength, hb]
  exact sum_le_sum fun (i, k) h_mem ↦ length_mono <| (T i).tiedSelmer_le_of_slope_eq_zero hJ
    (h_dvd k (mem_product.1 h_mem).2) fun v hv ↦ congrFun (h_slope v hv) i

open _root_.IsDiscreteValuationRing in
/-- Descent. Let `E` be a CM field, `Gal(Ω/E)` the Galois group of the algebraic closure `Ω` of
`ℚ` over it, `ℓ` a prime, `O` the integer ring of a finite extension of `ℚ_ℓ`, and `T i` finitely
many Selmer data: Galois lattices `O ^ (n i)` of rank `card (n i)` with local conditions, unramified
outside the finite set `S₀` of places, on which `det(g - 1) ≠ 0` for `g = g₀, g₀^{-c}`, where
`g^{-c}` is the inverse of the complex conjugate of `g`. Let `g₀` be inertial at a place of `S₀`
prime to `ℓ`, let `W` be a neighbourhood of `g₀`, and let the residue field have more than
`2 · card (n i) · v(ℓ ^ M) + 1` elements for all `i`. There is an integer `s` such that for every
`N > M` there is a set `J` of at most `s` primes that satisfies `IsTiedPrimes` and whose tied
Selmer groups modulo `ℓ ^ M` have length at most `globalTerm + placesTerm`.

`IsTiedPrimes` says that the primes `v ∈ J` have prime norm, that they and their conjugates are
distinct and outside `S₀`, and that each carries slopes `(x v).2` and data `(x v).1` (place,
Frobenius element `φ_v`, tame generator `γ_v`, character to `ℤ / ℓ ^ N`); the first prime `P₀` has
slope `0` and `φ_v ∈ W`, no other prime of `J` or `S₀` divides its norm, the characters take
prescribed values at the Frobenius elements of the later primes, and `φ_v` and `φ_v^{-c}` act
trivially on `T i / ℓ ^ M` where the slope for `i` is not zero.

The tied Selmer group `(T i).tiedSelmer J J x i (ℓ ^ M)` consists of the classes `z` modulo `ℓ ^ M`
that satisfy the local conditions, are unramified outside `(T i).places ∪ J ∪ J̄`, and satisfy the
ties `z(γ_v) = (x v).2 i • z(φ_v)` between tame generator and Frobenius element at the primes
`v ∈ J` and their conjugates. For a datum `T`, `T.globalTerm` is the supremum over `a ≠ 0` of the
lengths of `Hom_G(T / a, (T / a)^{*c})`, with `*c` the dual twisted by complex conjugation, and
`T.placesTerm` is the sum, over the places of `T.places` prime to `ℓ`, of the supremum over
`a ≠ 0` of the excess length of the local cocycles over `T / a`. -/
theorem exists_isTiedPrimes_card_le_and_length_le_oai [Finite ι]
    (hg₀ : g₀ ∈ inertiaAbove (S₀ \ placesDividing E ℓ)) (M : ℕ)
    (h_room : ∀ i : ι,
      2 * Fintype.card (n i) * addVal O (ℓ ^ M) + 1 < Nat.card (ResidueField O))
    {W : Set Gal(Ω/E)} (hW : W ∈ nhds g₀) :
    ∃ s : ℕ, ∀ N > M, ∃ (P₀ : FinPlace E) (J : Finset (FinPlace E))
      (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)),
      IsTiedPrimes ℓ S₀ (fun (i : ι) (g : Gal(Ω/E)) ↦ reduceModPow ℓ M (T i).ρ g = 1) W N P₀ J x ∧
      #J ≤ s ∧
      ∀ i : ι,
        length O ((T i).tiedSelmer J J x i (ℓ ^ M)) ≤ (T i).globalTerm + (T i).placesTerm := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  obtain ⟨e, he⟩ : ∃ e : ℕ, Associated ((ℓ : O) ^ M) (ϖ ^ e) :=
    associated_pow_irreducible (NeZero.ne _) hϖ
  rw [(addVal_eq_iff_associated _ _).2 he, hϖ.addVal_pow] at h_room
  let V (i : ι) (g : Gal(Ω/E)) : Prop := reduceModPow ℓ M (T i).ρ g = 1
  obtain ⟨b, hb⟩ := exists_totalTiedLength_le T V W he.symm.dvd
  refine ⟨1 + b, fun N hN ↦ ?_⟩
  -- Start from the first prime alone, with slopes `0`, and descend.
  obtain ⟨P₀, l, hJ⟩ := exists_isTiedPrimes_singleton (O := O) hg₀ hW V N
  obtain ⟨J, x, hJ', h_card, h_short⟩ := exists_isTiedPrimes_length_tiedSelmer_le T hϖ
    (fun i ↦ mod_cast h_room i) (fun _ _ ↦ Iff.rfl) hN he.symm.dvd hJ
  refine ⟨P₀, J, x, hJ', ?_, fun i ↦ ?_⟩
  · exact_mod_cast h_card.trans (add_le_add_right (hb hJ fun _ _ ↦ rfl) _)
  · -- The ideals `(ℓ ^ M)` and `(ϖ ^ e)` are equal.
    refine le_of_eq_of_le ?_ (h_short i)
    unfold SelmerDatum.tiedSelmer QuotSpan
    rw [Ideal.span_singleton_eq_span_singleton.2 he]

end New.Selmer

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.exists_isTiedPrimes_card_le_and_length_le_oai := @GRHReadable.New.Selmer.exists_isTiedPrimes_card_le_and_length_le_oai
