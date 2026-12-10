-- Prove2me | solution 1 for GRHReadable.New.Selmer.crystallineColength_le_sum_dualDefect
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:01.971268+00:00
-- url     : https://prove2.me/submissions/87917ad1-8054-486c-b057-1df3c0c1c922

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176
import Theorems.hex_61.hex_b4.Thm_GRHReadable_New_Period_IsPotentiallyCrystalline_card_pairingAnnihilator_mul_card_dvd

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCyclotomic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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

lemma relLength_comap : relLength S (Submodule.comap f T') = relLength (S.map f) T' := by
  rw [← T'.ker_mkQ, ← f.ker_comp, relLength_ker, map_comp, relLength_ker]

/-- The length of `S` modulo an intersection is at most the sum of its lengths modulo each of the
finitely many submodules intersected. -/
lemma relLength_iInf_le (T : m → Submodule A M) :
    relLength S (⨅ i : m, T i) ≤ ∑ i : m, relLength S (T i) := by
  -- `S ⧸ ⨅ i, T i` embeds in the product of the `S ⧸ T i`.
  let π : S →ₗ[A] ∀ i : m, S ⧸ (T i).submoduleOf S := pi fun i ↦ mkQ _
  have h_ker : (⨅ i : m, T i).submoduleOf S = ker π := by
    rw [ker_pi, submoduleOf, Submodule.comap_iInf]
    exact iInf_congr fun i ↦ (ker_mkQ _).symm
  calc relLength S (⨅ i : m, T i) ≤ length A (∀ i : m, S ⧸ (T i).submoduleOf S) :=
      length_le_of_injective _ (ker_eq_bot.1 (ker_liftQ_eq_bot' _ π h_ker))
    _ = ∑ i : m, relLength S (T i) := by simp [relLength, length_pi_of_fintype]

@[simp]
lemma relLength_bot : relLength S ⊥ = length A S := by rw [← ker_id, relLength_ker, S.map_id]

variable {R B S T Z}

/-! ### Maps and monotonicity of relative lengths -/

/-- If a linear map `f` maps `S` into `S'` and every point of `S` mapped into `T'` lies in `T`,
then the length of `S` modulo `T` is at most that of `S'` modulo `T'`. -/
lemma relLength_le_of_mapsTo (h_maps : ∀ x ∈ S, f x ∈ S') (h_back : ∀ x ∈ S, f x ∈ T' → x ∈ T) :
    relLength S T ≤ relLength S' T' := by
  -- `S ⧸ f⁻¹ T'` surjects onto `S ⧸ T` and injects into `S' ⧸ T'`.
  let K : Submodule A S := (T'.submoduleOf S').comap (f.restrict h_maps)
  have hK : K ≤ T.submoduleOf S := fun x ↦ h_back x x.2
  calc relLength S T ≤ length A (S ⧸ K) := length_le_of_surjective _ (factor_surjective hK)
    _ ≤ relLength S' T' :=
      length_le_of_injective (mapQ K (T'.submoduleOf S') (f.restrict h_maps) le_rfl)
        (by simp [K, ← ker_eq_bot, ker_mapQ])

lemma relLength_mono {S' T' : Submodule A M} (hS : S ≤ S') (hT : T' ≤ T) :
    relLength S T ≤ relLength S' T' :=
  relLength_le_of_mapsTo .id (fun _ hx ↦ hS hx) fun _ _ hx ↦ hT hx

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
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CoefficientRings
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraAinfWittCFlat _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instAlgebraWittVector_solutions _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharPResidueFieldOFlat _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfWittCFlat _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgClosedCFlat _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instMulSemiringActionCFlat _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHReadable.New.Period.instSMulCommClassPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instSMulDistribClassAinfWittCFlat _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.epsPow_one _root_.GRHReadable.New.Period.frobEnd_algebraMap _root_.GRHReadable.New.Period.frobEnd_tau _root_.GRHReadable.New.Period.frobEnd_teichmuller _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Period.not_p_dvd_xi _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.smul_frobEnd _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules

The coefficient rings over which ℓ-adic lattices are taken, and, for modules over an ℓ-adic
integer ring, a comparison of length with cardinality.

* `New.card_eq_pow_length`: over an ℓ-adic integer ring R with residue field k, a module of finite
  length has #k ^ length elements.
* `New.length_le_of_card_le`, `New.length_le_of_card_dvd`: an inequality of cardinalities (the
  smaller module being finite) or a divisibility of cardinalities gives an inequality of lengths.
* `New.CoeffRing ℓ`: the rings of integers O of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ. Each is
  a finite ℤ_ℓ-module, compact, and a discrete valuation ring with divisibility read from the norm
  (`New.CoeffRing.dvd_iff_norm_le`).
* `New.CoeffRing.eventually_mem`: an element of norm at most 1 lies in all sufficiently large
  coefficient rings. That the rings are directed by inclusion is an instance.

Three imported notions occur in the statements:

* `New.ThePrime ℓ`: the class saying that ℓ is prime, which fixes the prime ℓ in scope;
* `New.DVR O`: O is an integral domain and a discrete valuation ring;
* `New.PadicIntegerRing R ℓ`: R is a discrete valuation ring of characteristic 0, finite and free
  over ℤ_ℓ, with finite quotients by nonzero ideals.
-/

-- These instances on subalgebras get priority 10, so that other instances are tried first.
open _root_.Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open _root_.PadicInt _root_.IsDiscreteValuationRing _root_.NeZero _root_.IsLocalRing _root_.Module _root_.IntermediateField _root_.minpoly _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.Nat _root_.Nat

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type} [CommRing R]

/-- Let R be an ℓ-adic integer ring (`New.PadicIntegerRing R ℓ`: a discrete valuation ring of
characteristic 0, finite and free over ℤ_ℓ, with finite quotients by nonzero ideals) with residue
field k. An R-module X of finite length has #k ^ length X elements. -/
lemma card_eq_pow_length [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    (hX : length R X < ⊤) :
    Nat.card X = Nat.card (ResidueField R) ^ (length R X).lift hX := by
  -- induction on a composition series: each simple quotient is a copy of the residue field
  induction length_ne_top_iff.1 hX.ne with
  | of_subsingleton => simp [card_unique]
  | @of_simple_quotient M _ _ N h_simple hN ih =>
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 h_simple
    obtain rfl : I = IsLocalRing.maximalIdeal R := eq_maximalIdeal hI
    have h_card : Nat.card (M ⧸ N) = Nat.card (ResidueField R) := card_congr e.toEquiv
    have h_length : length R M = length R N + 1 := by
      rw [length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N), length_eq_one R (M ⧸ N)]
    -- #M = #(M ⧸ N) * #N, and the induction hypothesis gives #N
    rw [N.card_eq_card_quotient_mul_card, h_card, ih (length_ne_top_iff.2 hN).lt_top]
    simp [h_length, pow_succ, mul_comm]

/-- The residue field of an ℓ-adic integer ring R is finite: it is the quotient of R by a nonzero
ideal. -/
lemma PadicIntegerRing.finite_residueField [PadicIntegerRing R ℓ] : Finite (ResidueField R) :=
  Ring.HasFiniteQuotients.finiteQuotient (not_a_field R)

/-- Over an ℓ-adic integer ring R (`New.PadicIntegerRing R ℓ`), an infinite module Y has infinite
length. -/
lemma length_eq_top_of_infinite [PadicIntegerRing R ℓ] [AddCommGroup Y] [Module R Y]
    [Infinite Y] : length R Y = ⊤ := by
  have : Finite (ResidueField R) := PadicIntegerRing.finite_residueField ℓ
  by_contra h_length
  -- the cardinality of `Y` would be a power of the size of the residue field, hence not `0`
  have h_card : Nat.card Y ≠ 0 := by
    rw [card_eq_pow_length ℓ (lt_top_iff_ne_top.2 h_length)]
    exact pow_ne_zero _ Nat.card_pos.ne'
  exact h_card Nat.card_eq_zero_of_infinite

/-- Let R be an ℓ-adic integer ring, and let X and Y be R-modules. If X is finite and #X ≤ #Y, then
length X ≤ length Y. The inequality forces Y to be finite too, since `Nat.card X` is positive and
`Nat.card` is 0 for an infinite type. -/
lemma length_le_of_card_le [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [Finite X] (h_card : Nat.card X ≤ Nat.card Y) :
    length R X ≤ length R Y := by
  have : Finite (ResidueField R) := PadicIntegerRing.finite_residueField ℓ
  have : Finite Y := Nat.finite_of_card_ne_zero (Nat.card_pos.trans_le h_card).ne'
  have hX : length R X < ⊤ := length_ne_top.lt_top
  have hY : length R Y < ⊤ := length_ne_top.lt_top
  -- both cardinalities are powers of the size of the residue field: compare the exponents
  have h_exponent : (length R X).lift hX ≤ (length R Y).lift hY := by
    rwa [card_eq_pow_length ℓ hX, card_eq_pow_length ℓ hY,
      pow_le_pow_iff_right₀ Finite.one_lt_card] at h_card
  simpa using h_exponent

/-- Let R be an ℓ-adic integer ring, and let X and Y be R-modules. If `Nat.card X` divides
`Nat.card Y`, then length X ≤ length Y. Since `Nat.card` is 0 for an infinite type, the hypothesis
says that either Y is infinite, or both modules are finite and #X divides #Y. -/
lemma length_le_of_card_dvd [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (h_card : Nat.card X ∣ Nat.card Y) : length R X ≤ length R Y := by
  cases finite_or_infinite Y
  · have : Finite X := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' h_card)
    exact length_le_of_card_le ℓ (Nat.le_of_dvd Nat.card_pos h_card)
  · simp [length_eq_top_of_infinite ℓ (Y := Y)]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateJumps
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge frames and Hodge–Tate jumps under operations on representations

This file works with the period ring B_dR⁺, its uniformiser `t` and its residue map θ to ℂ_p. An
invertible matrix `U` of de Rham periods with `N g · g U = U` for `g` near 1 is brought into the
form `New.Period.hodgeMatrix W k` by an algebraic change of basis, and the columns of θ(W) are then
Hodge–Tate vectors. From this the file builds Hodge–Tate frames of potentially crystalline
representations, counts their jumps, and computes the jumps under base change, restriction of
scalars, twists, duals and submodules of products.

## Main definitions and results

* `New.Period.exists_isHodgeFrame`: an invertible `U` over B_dR with `N g · g U = U` becomes
  `hodgeMatrix W k`, with `W` invertible over B_dR⁺, after an algebraic change of basis of
  determinant 1.
* `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame`: there is an invertible `P` over
  `ℂ_[p]` whose columns are Hodge–Tate vectors of weights `k` (`New.Period.IsHodgeTateFrame`); the
  `k i` are the jumps, and the rows of `P⁻¹` form a basis of Hodge–Tate maps
  (`New.Period.hodgeTateMaps`).
* `New.Period.IsPotentiallyCrystalline.exists_hasJumps`: the number of jumps is the rank.
* `New.Period.jump_baseChange`, `New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`:
  extension, restriction of scalars.
* `New.Period.jump_twist_of_period`, `New.Period.jump_twist_cyclotomicGp`,
  `New.Period.hasJumps_of_cyclotomicGp_zpow`: twists shift jumps.
* `New.Period.exists_jump_of_jointly_injective`: a jump of a submodule of ∏ S_i is a jump of some
  S_i.

Notions from other files:
* `New.Period.BdRPlus`, `New.Period.BdR` (built for the prime p fixed by the instance `ThePrime p`,
  hence written without `p`): the discrete valuation ring B_dR⁺, with uniformiser `t`
  (`New.Period.tPeriod`) and residue map θ to ℂ_p (`New.Period.thetaBdR`), and its fraction field
  B_dR.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`);
  `New.Period.χ` is its composite with `toGp : Γ → G_p`, the map supplied by the class `OverGp Γ p`;
  the "open image" of `toGp` assumed in the lemmas comes with this class.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp` of the filter of
  neighbourhoods of the identity.
* `New.Period.IsPotentiallyCrystalline`: ρ is potentially crystalline: the vectors of Bmax ⊗ T (Bmax
  the crystalline period ring B_max, a ℤ_p-algebra on which G_p acts) fixed by `toGp g ⊗ ρ g` for
  `g` near 1 span Bmax ⊗ T.
* `New.Period.hodgeTateMaps`, `New.Period.jump`: the space of γ-semilinear forms f on T with f(g
  x) = χ(g)^(−u) · g f(x) for g near 1, and its dimension, the multiplicity of the jump u.
* `New.Period.overZp`: A representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.HasJumps`: The property of a multiset J of integers that for every integer u the
  multiplicity of the jump u of T at γ equals its count in J.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

noncomputable section

namespace New.Period

/-!
## The Hodge frame of a Galois-invariant matrix of de Rham periods

`New.Period.BdRPlus` is the discrete valuation ring B_dR⁺ with uniformiser `t`
(`New.Period.tPeriod`; `New.Period.tUnit` as a unit of the field B_dR) and residue map
`New.Period.thetaBdR` to ℂ_p. Galois acts on `t` by the cyclotomic character.

* `New.Period.hodgeMatrix W k`: the matrix `W · diag (t ^ k i)`.

Group elements are `toGp g` with `g` along a filter `F` coarser than `New.Period.nearOne Γ`.
-/

/-!
## Hodge–Tate frames and jumps of potentially crystalline modules

For `ρ` potentially crystalline (`New.Period.IsPotentiallyCrystalline`) on a free `R`-module with
basis `e`, with `R` algebraic over `ℤ_[p]` and `toGp` of open image, the Hodge–Tate decomposition is
written in matrices.

The frame is the image under θ (`New.Period.thetaBdR`) of a basis adapted to the Hodge filtration
(`New.Period.exists_isHodgeFrame`).
-/

/-!
## Hodge–Tate jumps under operations on representations

Here Γ maps to G_p by `toGp`, with open image, and acts on an R-module T; γ : R → ℂ_p is a
ℤ_p-algebra map. `New.Period.hodgeTateMaps ρ γ u` is the Q̄_p-space of γ-semilinear forms f on T
with f(g x) = χ(g)^(−u) · g f(x) for g near 1 (`New.Period.nearOne`), and `New.Period.jump ρ γ u`,
its dimension, is the multiplicity of the jump u; so χ^c has the jump −c.

* `New.Period.jump_baseChange`, `New.Period.jump_twist_of_period`: extension of scalars, twists.
* `New.Period.exists_jump_bound`: the jumps at γ are bounded.
* `New.Period.jump_eq_of_pairing`: duals.
-/

section Jumps

open _root_.LinearEquiv _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period.hodgeTateMaps _root_.Algebra _root_.RingHomClass _root_.Fintype _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.IsAlgebraic _root_.Algebra.IsAlgebraic _root_.GRHReadable.Matrix _root_.Matrix

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]} [Module.Finite R T]
  [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] [IsDomain R] [Fintype κ]
  {S : ι → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)] [∀ i, Free R (S i)] [∀ i, Module.Finite R (S i)]
  {τ : ∀ i : ι, Representation R Γ (S i)} (h_potCrys : ∀ i : ι, IsPotentiallyCrystalline (τ i))
  (e : Basis κ R' T') {δ : ι → R →ₐ[ℤ_[p]] ℂ_[p]} [∀ i, RingHomCompTriple φ (toRingHom (δ i)) γ']
  (f : ∀ i : ι, T' →ₛₗ[φ] S i)
  (h_equiv : ∀ i : ι, ∀ᶠ g : Γ in nearOne Γ, ∀ x : T', f i (σ g x) = τ i g (f i x))
  (h_indep :
    LinearIndependent ℂ_[p] fun (a : κ) (l : Σ i : ι, Fin (finrank R (S i))) ↦
      δ l.fst ((finBasis R (S l.fst)).coord l.snd (f l.fst (e a))))

/-! ### Modules that map to a family S_i -/

include h_potCrys in
/-- Let R be a domain algebraic over Z_p, `toGp` of open image, and T finite free with jointly
injective (`h_inj`) equivariant (`hf`) R-linear maps f_i to finitely many finite free potentially
crystalline S_i (`h_potCrys`). Then every jump of T at γ is a jump of some S_i at γ.

This is a weak form, without multiplicities, of the additivity of Hodge–Tate weights in exact
sequences. -/
lemma exists_jump_of_jointly_injective [Fintype ι] (f : ∀ i : ι, T →ₗ[R] S i)
    (hf : ∀ (i : ι) (g : Γ) (x : T), f i (ρ g x) = τ i g (f i x))
    (h_inj : ∀ x : T, (∀ i : ι, f i x = 0) → x = 0) :
    jump ρ γ u ≠ 0 → ∃ i : ι, jump (τ i) γ u ≠ 0 := by
  let := γ.toAlgebra
  have : FaithfulSMul R ℂ_[p] := faithfulSMul_tower_top ℤ_[p] R ℂ_[p]
  -- The coordinates of the `f i` on a basis of `T` are independent over `R`, so over `ℂ_[p]`.
  let coords : T →ₗ[R] (Σ i : ι, Fin (finrank R (S i))) → R :=
    (Pi.basis fun i ↦ finBasis R (S i)).equivFun.toLinearMap ∘ₗ pi f
  have h_ker : ker coords = ⊥ := by simpa [coords, ker_eq_bot', funext_iff]
  exact exists_jump_of_linearIndependent h_potCrys (finBasis R T) f (fun i ↦ .of_forall (hf i))
    (linearIndependent_algebraMap_comp_iff.2 ((finBasis R T).linearIndependent.map' coords h_ker))

/-! ### Restriction of scalars from R to ℤ_p -/

end

end Jumps

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.BlochKato
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bloch–Kato crystalline cocycles: reduction modulo p^m, rank and vanishing

Let `T` be a finite free `ℤ_[p]`-module of rank d with an action `ρ` of a group Γ, and let
j = `𝒥.toGp`, given by the structure `𝒥 : New.Period.OverGp Γ p`, map Γ with open image of index n
to the absolute Galois group `New.Gp` of ℚ_p. The Bloch–Kato cocycles
Z_f(T) = `New.Period.crysCocycles ρ` are the maps Γ → T that become coboundaries over the period
ring B = `New.Period.Bmax`. χ = `New.Period.χ` is the cyclotomic character `New.cyclotomicGp`
composed with j. The file proves basic properties of Z_f(T), builds admissible extensions from
crystalline cocycles of potentially crystalline representations, studies reduction modulo p^m, and
computes the rank of Z_f(T) and its vanishing.

## Main definitions and results

* `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`: for potentially crystalline T, in a
  ℤ_p-basis of T, an automorphism of B_dR^ι that makes the action of Γ coordinatewise and carries
  (B_dR^+)^ι to the lattice given by the jumps of T.
* `New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`: the extension of a trivial
  module by T given by cocycles in `New.Period.crysCocycles` is admissible along the same filter as
  T (`New.Period.IsAdmissible`).
* `New.Period.IsPotentiallyCrystalline.reducedCocycle`: for an equivariant additive map `q` from `T`
  to a discrete module `V` with kernel `p ^ m T`, the map sending a crystalline cocycle `c` to the
  continuous cocycle `q ∘ c`.
* `New.Period.crysCocycles.finrank_eq`: for potentially crystalline T, Z_f(T) is finitely generated
  over ℤ_p of rank d + n·(number of negative Hodge–Tate jumps).
* `New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`: for potentially crystalline T
  with positive jumps, Z_f(T) is torsion modulo coboundaries.
* `New.Period.crysCocycles.apply_eq_zero_of_cyclotomicGp`: let Γ act through χ^(−a) with a ≥ 0. Then
  crystalline cocycles vanish where the action is trivial. When a = 0 we also need j(s) to lie in
  inertia.

Notions from other files:
* `New.Period.IsPotentiallyCrystalline`: the elements of Bmax ⊗ T fixed by all g with j(g) near 1
  span Bmax ⊗ T over Bmax.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.DiscreteModule.HoldsCorestrictions`: for a discrete Γ-module V, an open subgroup U of Γ and
  groups of cocycles Y′ ≤ Z¹(U, V) and Y ≤ Z¹(Γ, V), the group Y contains every coboundary and a
  corestriction of each y in Y′: there is a cocycle F with values in the functions Γ/U → V whose
  Shapiro image is y and whose sum over Γ/U lies in Y.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over Q̄_p (zero
  if infinite) of the γ-semilinear f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.

## Relation to the literature

Known result: Bloch–Kato finite local condition, rank formula. Here it is treated on cocycles of a
lattice in a potentially crystalline representation. The rank is counted from the fundamental exact
sequence. Local duality is not treated in this file, only the reduction of crystalline cocycles
modulo p^m. Source: S. Bloch, K. Kato, L-functions and Tamagawa numbers of motives, Grothendieck
Festschrift I (1990), Prop. 3.8, Cor. 3.8.4; J. Bellaïche, An introduction to the conjecture of
Bloch and Kato, Clay Summer School notes (2009), Prop. 2.8, Thm 2.1.
-/

noncomputable section

/-!
## Crystalline cocycles: functoriality, coboundaries and saturation

* `New.Period.crysCocycles.comp_mem`: an equivariant map carries crystalline cocycles to crystalline
  cocycles.
* `New.Period.crysCocycles.coboundary_mem`, `New.Period.crysCocycles.apply_mul`: `crysCocycles ρ`
  contains the coboundaries and, for `T` free over `ℤ_p`, consists of cocycles.
* `New.Period.crysCocycles.mem_of_smul_mem`: `crysCocycles ρ` is saturated in the maps Γ → T.
-/

namespace New.Period.crysCocycles

open _root_.Module _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {p : ℕ} {Γ R R' T T' : Type*}
  {c : Γ → T} [ThePrime p] [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T']
  [Module R' T'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [OverGp Γ p]
  {ρ : Representation R Γ T} {σ : Representation R' Γ T'}

/-- The coboundary `g ↦ g x - x` of an element `x` of T is a crystalline cocycle. -/
lemma coboundary_mem (x : T) : (fun g : Γ ↦ ρ g x - x) ∈ crysCocycles ρ :=
  ⟨1 ⊗ₜ x, by simp [tensorAction, tmul_sub]⟩

/-- Saturation of Z_f(T) = `crysCocycles ρ`, the maps c : Γ → T that become coboundaries in Bmax ⊗ T
(1 ⊗ c g = (j(g) ⊗ ρ(g)) y − y for some y and all g, j : Γ → Gal(Q̄_p/Q_p) from `OverGp`): if a is a
non-zero element of ℤ_p and a·c lies in Z_f(T), then c lies in Z_f(T). -/
lemma mem_of_smul_mem {a : ℤ_[p]} (ha : a ≠ 0) : a • c ∈ crysCocycles ρ → c ∈ crysCocycles ρ := by
  -- `a` is invertible in `Bmax` and its inverse is Galois invariant: divide the witness by `a`.
  intro h_smul_mem
  obtain ⟨y, hy⟩ :
      ∃ y : Bmax ⊗[ℤ_[p]] T, ∀ g : Γ, 1 ⊗ₜ (a • c) g = tensorAction Bmax (toGp g) (ρ g) y - y :=
    h_smul_mem
  refine ⟨algebraMap ℚ_[p] Bmax a⁻¹ • y, fun g ↦ ?_⟩
  calc (1 : Bmax) ⊗ₜ[ℤ_[p]] c g
      = algebraMap ℚ_[p] Bmax (a : ℚ_[p])⁻¹ • (1 ⊗ₜ[ℤ_[p]] (a • c) g) := by
        simp [← algebraMap_smul ℚ_[p] a, ha]
    _ = algebraMap ℚ_[p] Bmax (a : ℚ_[p])⁻¹ • (tensorAction Bmax (toGp g) (ρ g) y - y) := by
        rw [hy g]
    _ = tensorAction Bmax (toGp g) (ρ g) (algebraMap ℚ_[p] Bmax (a : ℚ_[p])⁻¹ • y) -
          algebraMap ℚ_[p] Bmax (a : ℚ_[p])⁻¹ • y := by
        rw [tensorAction_smul, smul_algebraMap, smul_sub]

end New.Period.crysCocycles

namespace New.Period

/-!
## Hodge bases and cocycle extensions of potentially crystalline representations

* `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`: a basis of B_dR ⊗ T adapted to the Hodge
  filtration in which the action of Γ is coordinatewise.
* `New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`,
  `New.Period.jump_extensionRep_le`: the extension of a trivial module by T given by crystalline
  cocycles is admissible, and its Hodge–Tate jumps u ≠ 0 are at most those of T.
* `New.Period.crysCocycles.eventually_eq_pow_smul`: a crystalline cocycle is divisible by p^m near
  1, for every m.
-/

/-!
## Crystalline cocycles modulo p^m: continuity and corestriction

In the main results of this section, `𝒥.toGp` is an open embedding and `T` is potentially
crystalline.
-/

section CocycleReduction

open _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.Period.crysCocycles _root_.PadicInt _root_.LinearMap _root_.LE _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Topology
variable {p : ℕ} [ThePrime p]
  {Γ R T μ : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup μ] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (hj : IsOpenEmbedding 𝒥.toGp)

/-- An additive map `f` from a `ℤ_[p]`-module to the `p ^ n`-th roots of unity turns multiplication
by the cyclotomic character of `g` into the Galois action of `g`. -/
lemma map_cyclotomicGp_smul [Module ℤ_[p] μ] (f : μ →+ DiscreteUnits (PadicAlgCl p)) {n : ℕ}
    (h : ∀ x : μ, p ^ n • f x = 0) (x : μ) (g : Gp p) :
    f ((cyclotomicGp g).val • x) = unitsRep g (f x) := by
  -- On `p ^ n`-torsion both sides are multiplication by the cyclotomic character modulo `p ^ n`.
  calc _ = (cyclotomicCharMod (PadicAlgCl p) (p ^ n) g).1.val • f x :=
         map_cyclotomicChar_smul f n h x
    _ = unitsRep g (f x) := (cyclotomicCharMod_eq_iff_unitsRep.1 zmod_eq_natCast_val (h x)).symm

variable (h : IsPotentiallyCrystalline ρ) {S : Type} [CommRing S] {V : DiscreteModule S Γ}
  {q : T →+ V} {m : ℕ}

lemma nsmul_zmodPowToUnits (x : QuotSpan ((p : ℤ_[p]) ^ m)) : p ^ m • zmodPowToUnits m x = 0 := by
  rw [← map_nsmul, Selmer.nsmul_quot_eq_zero, map_zero]
  exact dvd_rfl

include hj h

variable (e : ∀ (g : Γ) (x : T), q (ρ g x) = V.ρ g (q x))
  (k : q.ker = pPowMultiples T m)

/-- The kernel of `New.Period.IsPotentiallyCrystalline.reducedCocycle` is `p ^ m` times the
crystalline cocycles: a crystalline cocycle that is `p ^ m` times a function is `p ^ m` times a
crystalline cocycle. Here `ρ` is the action of `Γ` on `T`, `q : T →+ V` maps to a discrete
`Γ`-module `V` over `S`, and it is equivariant (`e`) with kernel `p ^ m T` (`k`), `hj` says that
`𝒥.toGp` is an open embedding and `h` that `T` is potentially crystalline. -/
lemma IsPotentiallyCrystalline.ker_reducedCocycle :
    (h.reducedCocycle hj e k).ker = pPowMultiples ↥(crysCocycles ρ) m := by
  ext ⟨c, hc⟩
  -- `q ∘ c = 0` says that `c` is `p ^ m` times a function `b`, which lies in `crysCocycles ρ` by
  -- saturation.
  suffices h_iff : (∃ b : Γ → T, ∀ g : Γ, (p ^ m : ℤ_[p]) • b g = c g) ↔
      ∃ b ∈ crysCocycles ρ, ∀ g : Γ, (p ^ m : ℤ_[p]) • b g = c g by
    simpa [funext_iff, ← q.mem_ker, k, Classical.skolem] using h_iff
  constructor
  · rintro ⟨b, hb⟩
    have h_smul_eq : (p ^ m : ℤ_[p]) • b = c := funext hb
    have h_smul_mem : (p ^ m : ℤ_[p]) • b ∈ crysCocycles ρ := by rwa [h_smul_eq]
    have h_ne : (p ^ m : ℤ_[p]) ≠ 0 := NeZero.out
    exact ⟨b, mem_of_smul_mem h_ne h_smul_mem, hb⟩
  · exact fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩

end CocycleReduction

end New.Period

/-!
## Bloch–Kato cocycles: rank, finiteness and vanishing

The rank comes from the fundamental exact sequence of p-adic periods.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.IsLocalGalois end GRHReadable.New.IsLocalGalois
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Classes of Galois lattices, pairings and local duality for crystalline cocycles

The file studies classes of Galois lattices given by admissibility, allowed Hodge–Tate jumps and
polynomials that kill inertia. It shows how a class changes under twisted duals, tensor products and
jointly injective maps. It also defines pairings `Y × L → ℤ/p^m(1)` and the extensions of `O` by
`(Y ⊗ L)^∨(1)` that they give. At `ℓ`, it proves local duality statements for potentially
crystalline lattices: a perfect `ℤ_[ℓ]`-pairing of a lattice with its dual, the sizes of the
crystalline cocycles modulo `ℓ ^ m` and a divisibility of indices. Here Z_f denotes the crystalline
cocycles `New.Period.crysCocycles`.

## Main definitions and results

* `New.Lift.InClass`: the class of lattices given by admissibility, allowed jumps and polynomials
  that kill inertia.
* `New.Lift.Pairing`: an `O(1)`-valued form on `Y ⊗ L` whose coboundary is `p ^ m` times a
  crystalline cocycle.
* `New.Lift.cupOrthogonal`: the functions `Γ → L` whose cup products with crystalline cocycles of
  the lattices of a class are coboundaries.
* `New.Lift.dualDefect`: the length of the crystalline cocycles of `L` modulo those in
  `New.Lift.cupOrthogonal`.
* `New.Period.IsPotentiallyCrystalline.index_mul_index_dual`: the sizes of Z_f(L) and Z_f(L') modulo
  `ℓ ^ m`.
* `New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal`: a divisibility of indices from
  local Tate duality, which bounds the cocycles of `L / ℓ ^ m` orthogonal to a subgroup of Z_f(L').

Notions from other files, for a representation `ρ` of `Γ` on an `O`-module `T`:
* `New.Period.IsAdmissible ρ F`: the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span
  `Bmax ⊗ T` over `Bmax`; `New.Period.nearOne Γ` is the pull-back to `Γ` of the neighbourhoods of
  `1` in `G_p`.
* `New.Period.IsPotentiallyCrystalline ρ`: `ρ` is admissible along `New.Period.nearOne Γ`.
* `New.Period.IsKilledBy ρ s m Q`: `ρ` is potentially crystalline and `Q` evaluated at the linear
  Frobenius `New.Period.linearFrob ρ s m` is zero.
* `New.Period.IsWeilPair s 0`: `s` lies in the inertia group of `G_p`.
* `New.Period.jump ρ γ u`: the multiplicity of the Hodge–Tate jump `u : ℤ` of `ρ` at the
  `ℤ_[p]`-algebra map `γ : O → ℂ_[p]`. It is the dimension over Q̄_p (zero if infinite) of the space
  of `γ`-semilinear maps f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.HasJumps ρ γ J`: for every integer `u`, the multiplicity `jump ρ γ u` equals the
  number of times `u` occurs in the multiset `J`.

## Relation to the literature

Known result: Local Tate duality in degree 1 as an upper bound for orthogonal cocycle groups. Only
an inequality is proved. The bound is proved by Kummer theory and dévissage when `Γ` acts by
elements of `ℓ`-power order. For a general finite module `M`,
`New.DiscreteModule.local_duality_card_dvd` gives only a divisibility, by descent from an open
subgroup `U` of index prime to `#M`. It takes as a hypothesis a largest orthogonal pair of cocycle
groups over `U`, and this file supplies that pair for the reductions of crystalline cocycles
(`h_orth`, `h_max` in `card_pairingAnnihilator_mul_card_dvd`). Perfectness of the duality and the
Euler characteristic formula are outside the scope of this file, and no result in it uses them.
Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic
Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.ArtinSchreierSequence`.
-/

noncomputable section

/-!
## Classes of Galois lattices under duals and tensor products; pairings

The group `Γ` acts on periods through the map `toGp : Γ → G_p` given by `[OverGp Γ p]`. The results
on twisted duals, tensor products and jointly injective maps assume that `O` is a domain, finite
over `ℤ_[p]`.
-/

namespace New.Lift

section

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ] [OverGp Γ p]
  {F : Filter Γ} {K : Γ → O[X] → Prop} {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y L : GalLattice O Γ}
  [Module.Finite ℤ_[p] O] {K' : Γ → O[X] → Prop}
  {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}

/-- A lattice `Y` with jointly injective equivariant `O`-linear maps to finitely many lattices of a
class lies in that class. -/
lemma InClass.of_jointly_injective [IsDomain O] {ι : Type*} [Fintype ι] {M : ι → GalLattice O Γ}
    (h : ∀ a : ι, InClass F K U (M a)) (f : ∀ a : ι, Y →ₗ[O] M a)
    (hf : ∀ (a : ι) (g : Γ) (x : Y), f a (Y.ρ g x) = (M a).ρ g (f a x))
    (h_inj : ∀ x : Y, (∀ a : ι, f a x = 0) → x = 0) : InClass F K U Y := by
  refine ⟨?_, fun g u hu ↦ ?_, fun s Q hK hs ↦ ?_⟩
  · exact .of_jointly_injective le_sup_left (fun a ↦ (h a).isAdmissible) (fun a ↦ f a)
      (fun a ↦ .of_forall (hf a)) h_inj
  · -- a jump of `Y` is a jump of some `M a`
    obtain ⟨a, ha⟩ : ∃ a : ι, jump (M a).ρ g u ≠ 0 :=
      exists_jump_of_jointly_injective (fun a ↦ (h a).isPotentiallyCrystalline) f hf h_inj hu
    exact (h a).mem_of_jump_ne_zero ha
  · -- `Q` kills `s` on every `M a`, hence on `Y`
    exact .of_jointly_injective hs (fun a ↦ (f a).restrictScalars ℤ_[p])
      (fun a ↦ .of_forall (hf a)) h_inj le_rfl (fun a ↦ (h a).isKilledBy_of_isWeilPair hK hs) map_id
        (by simp)

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

section CrystallineDuality

namespace New

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.Module _root_.LE _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period.crysCocycles _root_.NeZero _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Multiset _root_.Topology _root_.GRHReadable.Nat _root_.Nat _root_.Multiset.Nat _root_.Algebra _root_.LinearMap _root_.IsDiscreteValuationRing _root_.PadicInt _root_.MulAction _root_.Equiv _root_.DFunLike _root_.GRHReadable.New.IsLocalGalois _root_.GRHReadable.New.Selmer

variable {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type} [CommRing R] [PadicIntegerRing R ℓ] [Group Γ]
  {L L' : GalLattice R Γ}

/-- There is a `ℤ_[ℓ]`-linear form `f` on `R` such that `(φ, x) ↦ f (φ x)` is a perfect pairing
over `ℤ_[ℓ]` between the `R`-dual of the lattice `L` and `L`. -/
lemma Selmer.exists_perfect_pairing :
    ∃ f : Dual ℤ_[ℓ] R, Bijective ((restrictScalarsₗ ℤ_[ℓ] R L R ℤ_[ℓ]).compr₂ f) := by
  -- The `ℤ_[ℓ]`-dual `D` of `R` is a free `R`-module of rank one; take a generator for `f`.
  let D : Type := Dual ℤ_[ℓ] R
  let instModuleD : Module R D := compHom (R := Rᵈᵐᵃ) D (algebraMap R Rᵐᵒᵖ)
  have smul_apply (o : R) (y : D) (x : R) : (o • y) x = y (o * x) := rfl
  have h_tower : IsScalarTower ℤ_[ℓ] R D := ⟨by aesop⟩
  have h_finite : Module.Finite R D := Finite.right ℤ_[ℓ] R D
  -- a nonzero `o` divides a nonzero `k` of `ℤ_[ℓ]`, and `k` acts injectively on `D`
  have h_torsion_free : IsTorsionFree R D := ⟨fun o ho ↦ by
    obtain ⟨c, k, hk, hc⟩ : ∃ (c : R) (k : ℤ_[ℓ]), k ≠ 0 ∧ k • (1 : R) = o * c :=
      Algebra.IsAlgebraic.exists_smul_eq_mul ℤ_[ℓ] 1 ho.ne_zero
    exact .of_mul (a := c) fun y ↦ by simp [mul_comm, ← hc, hk]⟩
  have h_rank : finrank R D = finrank R R := by
    simpa [finrank_linearMap, finrank_pos.ne', D] using finrank_mul_finrank ℤ_[ℓ] R D
  let t : D ≃ₗ[R] R := .ofFinrankEq D R h_rank
  -- `ψ ↦ f ∘ ψ` has the inverse `l ↦ (x ↦ t (o ↦ l (o • x)))`
  let inv (l : L →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) : L →ₗ[R] R := t.toLinearMap ∘ₗ
    { toFun x := l ∘ₗ .smulRight LinearMap.id x
      map_add' := by simp [DFunLike.ext_iff, D]
      map_smul' := by simp [DFunLike.ext_iff, D, smul_apply, smul_smul, mul_comm, -smul_eq_mul] }
  -- `t.symm o` is `o` times the generator `t.symm 1`
  have h_gen (o x : R) : t.symm o x = t.symm 1 (o * x) := by simp [← smul_apply, ← map_smul]
  refine ⟨t.symm 1, bijective_iff_has_inverse.2 ⟨inv, fun ψ ↦ ?_, fun l ↦ LinearMap.ext fun x ↦ ?_⟩⟩
  · simp [inv, D, ← t.eq_symm_apply, DFunLike.ext_iff, h_gen (ψ _), mul_comm]
  · simpa [inv, D] using (h_gen (t (l ∘ₗ .smulRight LinearMap.id x)) 1).symm

/-- The crystalline cocycles Z_f(L), Z_f(L') (`crysCocycles`) of two potentially crystalline
lattices in duality `b` have complementary sizes: the orders of Z_f(L) / ℓᵐ Z_f(L) and Z_f(L') / ℓᵐ
Z_f(L') multiply to `(ℓ ^ m) ^ (d (n + 2))`. Here `d` is the rank of `L` over `ℤ_[ℓ]`, and `n` is
the index of the image of `𝒥.toGp`.

The proof uses only the duality of Hodge–Tate jumps (`jump_eq_of_pairing`) and the rank formula
`crysCocycles.finrank_eq`. Classically the same count follows from Bloch–Kato duality for
crystalline classes and Tate's Euler characteristic formula, but neither is used here; only the
product of the orders is stated, not mutual annihilation. -/
lemma Period.IsPotentiallyCrystalline.index_mul_index_dual [𝒥 : OverGp Γ ℓ]
    (hL : IsPotentiallyCrystalline L.ρ)
    (hL' : IsPotentiallyCrystalline L'.ρ) (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y) (m : ℕ) :
    (pPowMultiples (crysCocycles L.ρ) m).index * (pPowMultiples (crysCocycles L'.ρ) m).index =
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by
  -- The jumps of `L'` are the `-u - 1` for the jumps `u` of `L`, so the numbers of negative jumps
  -- of the two lattices add up to the rank `d`. By `crysCocycles.finrank_eq` the ranks of the two
  -- modules of cocycles add up to `2 d + n d`, with `n` the index of the image of `toGp`.
  obtain ⟨J, hJ_card, hJ⟩ : ∃ J : Multiset ℤ, J.card = finrank ℤ_[ℓ] L ∧
      HasJumps (overZp L.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) J :=
    hL.exists_hasJumps (ρ := overZp _) (ofId ℤ_[ℓ] ℂ_[ℓ])
  have hJ' : HasJumps (overZp L'.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) (J.map fun u ↦ -u - 1) := by
    intro u
    have h_inj : Injective fun u : ℤ ↦ -u - 1 := fun u₁ u₂ h_eq ↦ by lia
    have h_dual : jump (overZp L'.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) u =
        jump (overZp L.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) (-u - 1) :=
      jump_eq_of_pairing (ρ := overZp _) hL b 1 (by simpa [Units.smul_def] using hb)
    simpa [← J.count_map_eq_count' (fun u ↦ -u - 1) h_inj] using h_dual.trans (hJ _)
  have h_count : J.countP (· < 0) + (J.map fun u ↦ -u - 1).countP (· < 0) = finrank ℤ_[ℓ] L := by
    grind [countP_map, countP_eq_card_filter, card_eq_countP_add_countP]
  obtain ⟨h_fin, h_rank⟩ : Module.Finite ℤ_[ℓ] (crysCocycles L.ρ) ∧
      finrank ℤ_[ℓ] (crysCocycles L.ρ) =
        finrank ℤ_[ℓ] L + 𝒥.toGp.range.index * J.countP (· < 0) :=
    finrank_eq hL hJ
  obtain ⟨h_fin', h_rank'⟩ : Module.Finite ℤ_[ℓ] (crysCocycles L'.ρ) ∧
      finrank ℤ_[ℓ] (crysCocycles L'.ρ) =
        finrank ℤ_[ℓ] L' + 𝒥.toGp.range.index * (J.map fun u ↦ -u - 1).countP (· < 0) :=
    finrank_eq hL' hJ'
  have h_sum : finrank ℤ_[ℓ] (crysCocycles L.ρ) + finrank ℤ_[ℓ] (crysCocycles L'.ρ) =
      finrank ℤ_[ℓ] L * (2 + 𝒥.toGp.range.index) := by
    grind [b.finrank_eq, finrank_linearMap_self]
  -- Each index is `ℓᵐ` to the power of the rank.
  simp [← pow_add, ← pow_mul, ← mul_add, h_sum, mul_assoc]

/-- The pairing `b` reduced modulo `ℓᵐ` gives a map from `L'` onto the dual `Hom(V, Q̄_ℓ^×)` of
`V = L / ℓᵐ L`, with kernel `ℓᵐ L'`. -/
lemma Period.exists_dual_reduction (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) {m : ℕ} {V : Type}
    [AddCommGroup V] [Finite V] {q : L →+ V} (hq_surj : Surjective q)
    (hq_ker : q.ker = pPowMultiples L m) :
    ∃ r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ),
      (∀ (x : L') (y : L), r x (q y) =
        zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y))) ∧
      r.ker = pPowMultiples L' m ∧
      Surjective r := by
  let u : ℤ_[ℓ] →+ DiscreteUnits (PadicAlgCl ℓ) := (zmodPowToUnits m).comp (mkQ _).toAddMonoidHom
  obtain ⟨r, hr⟩ : ∃ r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ),
      ∀ (x : L') (y : L), r x (q y) = u (b x y) := by
    let β : L →+ L' →+ DiscreteUnits (PadicAlgCl ℓ) :=
      (toAddMonoidHom'.comp b.flip.toAddMonoidHom).compr₂ u
    have hβ_ker : q.ker ≤ β.ker := by simp [β, hq_ker, le, u, ext_iff]
    exact ⟨(q.liftOfSurjective hq_surj ⟨β, hβ_ker⟩).flip, by simp [β]⟩
  have hr_ker : r.ker = pPowMultiples L' m := by
    ext x
    -- `x` is in the kernel when all values `b x y` are divisible by `ℓᵐ`, and a linear form all
    -- of whose values are divisible by `ℓᵐ` is `ℓᵐ` times a linear form
    have h_ker_iff : x ∈ r.ker ↔ ∀ y : L, ∃ a : ℤ_[ℓ], a * (ℓ : ℤ_[ℓ]) ^ m = b x y := by
      simp [u, ext_iff, hq_surj.forall, hr, zmodPowToUnits, (rootPowHom ..).property,
        map_eq_zero_iff, ← RingHom.mem_ker, ker_toZModPow, mem_span_singleton]
    have h_mult_iff : x ∈ pPowMultiples L' m ↔
        ∃ f : Dual ℤ_[ℓ] L, ∀ y : L, f y * (ℓ : ℤ_[ℓ]) ^ m = b x y := by
      simp [b.symm.surjective.exists, ← b.injective.eq_iff, ext_iff, mul_comm (_ ^ m)]
    rw [h_ker_iff, h_mult_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨f, hf⟩ y ↦ ⟨f y, hf y⟩⟩
    -- divide `b x` by `ℓᵐ`: multiplication by `ℓᵐ ≠ 0` is injective on `ℤ_[ℓ]`
    have h_inj : Injective (mulRight ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ m)) := mul_left_injective₀ out
    exact ⟨(b x).codRestrictOfInjective _ h_inj hx, codRestrictOfInjective_comp_apply _ _ h_inj hx⟩
  refine ⟨r, hr, hr_ker, r.range_eq_top.mp (eq_top_of_card_eq _ ?_)⟩
  -- `L' / ℓᵐ` and the dual of `V` both have the order of `V`
  have h_card : Nat.card V = (ℓ ^ m) ^ finrank ℤ_[ℓ] L := by
    simpa [hq_ker] using (index_comap_of_surjective ⊥ hq_surj).symm
  rw [← index_ker, hr_ker, index_pPowMultiples, b.finrank_eq, finrank_linearMap_self,
    card_congr (β := _ →* _ˣ) AddMonoidHom.toMultiplicativeLeft,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, Nat.card_congr Multiplicative.toAdd, h_card]

variable [TopologicalSpace Γ] [𝒥 : OverGp Γ ℓ]

/-- Suppose `𝒥.toGp` is an open embedding, `L` and `L'` are potentially crystalline, and `b`
identifies `L'` with the `ℤ_[ℓ]`-dual of `L` so that `b (g x) (g y) = χ g • b x y`. Let `q : L → V`
and `r : L' → V'` be `Γ`-equivariant additive maps into discrete modules, with kernels `ℓ^m L` and
`ℓ^m L'`. Then the number of cocycles `q ∘ c` (for `c` a crystalline cocycle of `L`) times the
number of cocycles `r ∘ c'` (for `c'` a crystalline cocycle of `L'`) equals `((ℓ^m)^n)^(2 + i)`,
where `n` is the `ℤ_[ℓ]`-rank of `L` and `i` is the index of the range of `𝒥.toGp`. -/
lemma Period.IsPotentiallyCrystalline.card_range_reducedCocycle_mul [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding 𝒥.toGp)
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {S S' : Type} [CommRing S] [CommRing S'] {V : DiscreteModule S Γ}
    {V' : DiscreteModule S' Γ} {q : L →+ V} {r : L' →+ V'}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_ker : q.ker = pPowMultiples L m)
    (hr_equivariant : ∀ (g : Γ) (x : L'), r (L'.ρ g x) = V'.ρ g (r x))
    (hr_ker : r.ker = pPowMultiples L' m) :
    Nat.card (hL.reducedCocycle hj hq_equivariant hq_ker).range *
        Nat.card (hL'.reducedCocycle hj hr_equivariant hr_ker).range =
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by
  rw [← index_ker, ker_reducedCocycle, ← index_ker, ker_reducedCocycle,
    hL.index_mul_index_dual hL' b hb]

/-- For an additive map `f` and a subgroup `H` of its source, the size of the range of `f` divides
the size of the image of `H` times the index of `H`. -/
lemma Period.card_range_dvd_card_map_mul_index {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (H : AddSubgroup A) : Nat.card f.range ∣ Nat.card (H.map f) * H.index := by
  calc Nat.card f.range = f.ker.index := (index_ker f).symm
    _ ∣ (f.ker ⊓ H).index := index_dvd_of_le inf_le_left
    _ = (f.ker ⊓ H).relIndex H * H.index := (relIndex_mul_index inf_le_right).symm
    _ = Nat.card (H.map f) * H.index := by rw [inf_relIndex_right, relIndex_ker]

attribute [local instance] GRHReadable.New.instMulSemiringActionPadicAlgCl
/-- The reduction `r` of the pairing `b` modulo `ℓᵐ` is an equivariant map from `L'` to the dual
`Hom(V, Q̄_ℓ^×)` of `V`. Here `Γ` acts on `Q̄_ℓ` through `𝒥.toGp`. -/
lemma Period.dual_reduction_equivariant [IsLocalGalois Γ (fixedFieldOf 𝒥.toGp.range) (intQpBar ℓ)]
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) {r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ)}
    (hr : ∀ (x : L') (y : L),
      r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y)))
    (g : Γ) (x : L') : r (L'.ρ g x) = V.cartierDual.ρ g (r x) := by
  let u : ℤ_[ℓ] →+ DiscreteUnits (PadicAlgCl ℓ) := (zmodPowToUnits m).comp (mkQ _).toAddMonoidHom
  have hru (x : L') (y : L) : r x (q y) = u (b x y) := hr x y
  -- Test on `q (g y)`: both sides are `g` applied to the class of `b x y`.
  refine AddMonoidHom.ext ((hq_surj.comp (L.ρ.apply_bijective g).surjective).forall.mpr fun y ↦ ?_)
  calc r (L'.ρ g x) (q (L.ρ g y)) = u (χ g • b x y) := by rw [hru, hb]
    _ = unitsRep (𝒥.toGp g) (u (b x y)) :=
        map_cyclotomicGp_smul u (fun _ ↦ nsmul_zmodPowToUnits _) (b x y) (𝒥.toGp g)
    _ = unitsRep (𝒥.toGp g) (r x (V.ρ g⁻¹ (q (L.ρ g y)))) := by simp [← hq_equivariant, hru]

/-- The inequality of local duality. Suppose `𝒥.toGp` is an open embedding of `Γ` into the Galois
group of `ℚ_ℓ`, `L` and `L'` are potentially crystalline lattices in perfect equivariant duality `b`
into `ℤ_ℓ(1)`, and `q` presents the finite module `V = L / ℓᵐ L` as a `Γ`-module. Let `A` be the
image under `q` of the crystalline cocycles `Z_f(L)` (`crysCocycles`), as maps `Γ → V`; if the
elements of `A` and of `S` are continuous cocycles orthogonal to `H` under the cup product built
from `b` modulo `ℓᵐ`, then `[S : S ∩ A]` divides `[Z_f(L') : H ∩ Z_f(L')]`.

One divisibility in Bloch–Kato duality for crystalline classes. -/
lemma Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding 𝒥.toGp)
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) (hq_ker : q.toAddMonoidHom.ker = pPowMultiples L m)
    {H : AddSubgroup (Γ → L')} {S : AddSubgroup (Γ → V)}
    (h_crys_orth : ∀ z ∈ crysCocycles L.ρ, IsCupOrthogonal b m q H (q ∘ z))
    (hS_orth : ∀ s ∈ S, IsCupOrthogonal b m q H s) :
    ((crysCocycles L.ρ).toAddSubgroup.map (q.toAddMonoidHom.compLeft Γ)).relIndex S ∣
      H.relIndex (crysCocycles L'.ρ).toAddSubgroup := by
  -- Reduce `b` modulo `ℓᵐ` to identify `L' / ℓᵐ` with the dual of `V`. Local duality bounds
  -- `#Y^⊥ · #Y` for `Y` the reduction of `H ⊓ crysCocycles L'.ρ`, and `Y^⊥` contains `A ⊔ S`.
  have h_localGalois := isLocalGalois_of_isOpenEmbedding hj
  obtain ⟨r, hr, hr_ker, hr_surj⟩ : ∃ r : L' →+ V.cartierDual,
      (∀ (x : L') (y : L), r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk _ (b x y))) ∧
        r.ker = pPowMultiples L' m ∧ Surjective r :=
    exists_dual_reduction b hq_surj hq_ker
  have hrL : ∀ (g : Γ) (x : L'), r (L'.ρ g x) = V.cartierDual.ρ g (r x) :=
    dual_reduction_equivariant b hb hq_equivariant hq_surj hr
  set A : AddSubgroup (Γ → V) :=
    (crysCocycles L.ρ).toAddSubgroup.map (q.toAddMonoidHom.compLeft Γ)
  let H' := H.addSubgroupOf (crysCocycles L'.ρ).toAddSubgroup
  let Y : AddSubgroup (Z1 V.cartierDual.ρ) := H'.map (hL'.reducedCocycle hj hrL hr_ker)
  -- The elements of `A ⊔ S` are cocycles that annihilate `Y`.
  have h_mem_annih {s : Γ → V} (hs : IsCupOrthogonal b m q H s) :
      s ∈ (pairingAnnihilator V.evalCup Y).map (Z1 V.ρ).toAddSubgroup.subtype := by
    obtain ⟨hs_mem, a, rfl, h_cup⟩ := hs
    refine ⟨⟨q ∘ a, hs_mem⟩, ?_, rfl⟩
    rintro _ ⟨c, hc, rfl⟩
    -- Up to sign, the cup product of `r ∘ c` and `q ∘ a` is the class of `cupModPow b m a c`.
    have h_mem : (fun x : Γ × Γ ↦ V.cartierDual.ρ x.fst (r (c.val x.snd)) (q (a x.fst))) ∈
        B2 (unitsRep.comp 𝒥.toGp) := by
      simp only [← hrL, hr]
      exact h_cup c hc
    exact neg_eq_zero.mp ((cupProduct_flip ..).symm.trans ((ker_mkQ _).ge h_mem))
  have h_sub : A ⊔ S ≤ (pairingAnnihilator V.evalCup Y).map (Z1 V.ρ).toAddSubgroup.subtype := by
    refine sup_le ?_ fun s hs ↦ h_mem_annih (hS_orth s hs)
    rintro _ ⟨z, hz, rfl⟩
    exact h_mem_annih (h_crys_orth z hz)
  have hA : Nat.card A = Nat.card (hL.reducedCocycle hj hq_equivariant hq_ker).range := by
    rw [← relIndex_ker, ← index_ker, AddMonoidHom.ker_codRestrict]
    rfl
  have h_sup : Nat.card ↥(A ⊔ S) = Nat.card A * A.relIndex S := by
    simp [← relIndex_bot_left, ← relIndex_mul_relIndex _ A _ bot_le le_sup_left]
  set N : ℕ := ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) with hN
  have h_key : Nat.card A * Nat.card Y * A.relIndex S ∣ N :=
    calc _ = Nat.card ↥(A ⊔ S) * Nat.card Y := by rw [h_sup, mul_right_comm]
      _ ∣ Nat.card (pairingAnnihilator V.evalCup Y) * Nat.card Y :=
          mul_dvd_mul_right ((card_dvd_of_le h_sub).trans (card_map_dvd ..)) _
      _ ∣ N := hL.card_pairingAnnihilator_mul_card_dvd hj hL' b hb hq_equivariant hq_surj hq_ker hr
          hr_surj hr_ker Y
  -- The same number counts the reductions of the crystalline cocycles of `L` and `L'`.
  have h_count : N ∣ Nat.card A * Nat.card Y * H'.index := by
    rw [hN, ← hL.card_range_reducedCocycle_mul hj hL' b hb hq_equivariant hq_ker hrL hr_ker, ← hA,
      mul_assoc]
    exact mul_dvd_mul_left _ (card_range_dvd_card_map_mul_index _ H')
  have h_ne : Nat.card A * Nat.card Y ≠ 0 :=
    left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (NeZero.ne N) h_key)
  exact (mul_dvd_mul_iff_left h_ne).mp (h_key.trans h_count)

end New

end CrystallineDuality

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.Basic
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local loss above ℓ: main summand weights, b-places, crystalline relations and crystalline colength

This file provides the data for the bound on the loss of a lift at the places of `E` above `ℓ`
(`New.Selmer.eventually_exists_inClass_sum_dualDefect_le`). It defines the conditions on the weights
of a main summand and the unit of that bound, and studies the signs of the embeddings in a Galois
orbit that define b-places. Fix `ι : ℂ ≃ ℚ̄_ℓ` through `New.PadicIso`. For `e : E → ℚ̄_ℓ` and `g` in
`New.Gp ℓ`,
`New.Selmer.complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`. `New.Selmer.cmSign σ` is `1` if `σ` belongs to
the CM type and `-1` if not.

## Main definitions and results

* `New.Selmer.crystallineLoss`, `New.Selmer.defectBound`: the crystalline loss, and the unit of the
  bound on the total loss of a lift.
* `New.Selmer.ribetCocycles.exists_graph_subrepresentation`: for an element `a` of a noetherian ring
  `O` and finitely many matrix representations `u x` of a group, a cocycle with values in `(O/aO)^d`
  that obeys every linear relation among the families `(u x g - 1)_x` comes from an equivariant map
  on a subrepresentation, given by its graph. Its domain contains the families `(u x g - 1)_x` and
  all multiples of a power of `a` (Artin–Rees).
* `New.Selmer.SummandCoordIndex`, `New.Selmer.summandRep`: the summands of a lift, namely the main
  summand and `t` powers of the inverse cyclotomic character (`New.Selmer.tateTwist`).
* `New.Selmer.crysCocyclesAt`, `New.Selmer.crysRelations`: the crystalline cocycles at `v`, and the
  union over the places `v` above `ℓ` of the linear relations that hold on them, read as relations
  on functions on the global Galois group.
* `New.Selmer.crystallineColength`: the length by which cocycles in `New.Selmer.ribetCocycles`, with
  values in `(O/ℓ^M O)^n`, can miss these relations.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`. For these, `P.E s = K(ζ)`, where `K = ℚ(√-d)` and `P.ζ s` is
  a root of unity of order `P.q₁ s = 3^c 2^s q₀`, `c = ⌊log₃ s⌋ + 5`. The group `P.Φ s` of infinite
  places of `P.E s` is identified with `(ℤ/q₁)ˣ`, and `P.placeClass` reduces it modulo a divisor of
  `q₁`.
* `New.Data`: The admissible data `D`. Among them are the ranks `m`, `r`, `k = r + 1 - m`, the
  length `t = 5r`, the weight `natB` and the set `D.bPlaces` of b-places of `D.E = P.E D.towerExp`,
  which lies in the cyclotomic field of order `D.cyclotomicConductor = q₁ d`.
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.crysCocycles`: Z_f(T), the module of maps c: Γ → T such that some y in B⊗T, B = B_max,
  has 1⊗c(g) = gy − y for all g.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.

## Relation to the literature

See `Lib.PadicHodge.BlochKato` and `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

namespace New.Selmer

/-!
## Signs of embeddings, jump conditions of a main summand and the defect bound

* `New.Selmer.IsMainSummandWeights`: where the jumps of a main summand lie and how many are small or
  negative.

The numbers `D.k = D.r + 1 - D.m`, `D.halfGap = D.r ^ 8` (half the gap) and `D.natB` are read off
the data.
-/

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_ℓ`, each `g` gives a complex embedding `New.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `New.Parameters.ζ`.

The results use two properties of the set `D.bPlaces` of b-places: its members have class `-1`
modulo `q₀` (`New.Data.placeClass_of_mem_bPlaces`) and it is sparse (`New.Data.sparse`).
-/

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

section CocyclesAndSummands

open _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap _root_.Module _root_.Matrix.Module _root_.Submodule _root_.Finsupp _root_.GRHReadable.Ideal _root_.Ideal

open scoped _root_.Pointwise

section Cocycles

variable {O X G σ d : Type*} [CommRing O] [Group G] [Fintype σ] [DecidableEq σ] [Fintype d]
  [DecidableEq d] (u : X → G →* Matrix σ σ O) (ρ : G →* Matrix d d O)

variable {u ρ} in
lemma mem_ribetCocycles {a : O} {c : G → d → QuotSpan a} :
    c ∈ ribetCocycles u ρ a ↔
      (∀ g h : G, c (g * h) = c g + ρ g • c h) ∧
      ∀ θ : G →₀ O,
        linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0 :=
  and_congr_left' mem_obeying_cocycleRelations

/-- For finite `X` and noetherian `O`, a cocycle `c : G → (O/a)^d` in `ribetCocycles u ρ a` extends
to an equivariant map on a submodule: for some `k` there is a subrepresentation `Y` of (families of
matrices) × `(O/a)^d`, with `g` acting by left multiplication with `(u x g)_x` and through `ρ`
(`actionRep`), whose points are determined by their first component and which contains
`((u x g - 1)_x + a ^ k • v, c g)` for all `g` and all families `v`.

This is a consequence of the Artin–Rees lemma for the principal ideal `(a)`: with `I` the span of
the families `(u x g - 1)_x`, the elements of `I` divisible by `a ^ k` lie in `a • I` for some
`k`. -/
lemma ribetCocycles.exists_graph_subrepresentation [Finite X] [IsNoetherianRing O] {a : O}
    {c : G → d → QuotSpan a} (hc : c ∈ ribetCocycles u ρ a) :
    ∃ (k : ℕ) (Y : Subrepresentation ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod
      (actionRep O (d → QuotSpan a) ρ))),
      Function.Injective (fun y : Y.toSubmodule ↦ y.val.fst) ∧
      ∀ (g : G) (v : X → Matrix σ σ O), ((fun x : X ↦ u x g - 1) + a ^ k • v, c g) ∈ Y := by
  -- `Y` is the graph of the map that sends `u g - 1` to `c g`, extended by zero to `a ^ (k + 1)`
  -- times everything. By Artin–Rees, for a suitable `k` the span of the `u g - 1` meets these
  -- multiples inside `a` times the span, where the map vanishes as `a` kills its values.
  let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
  let C : (G →₀ O) →ₗ[O] d → QuotSpan a := linearCombination O c
  obtain ⟨h_coc, h_ker : ∀ θ : G →₀ O, L θ = 0 → C θ = 0⟩ := mem_ribetCocycles.1 hc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ n ≥ k, a ^ n • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range =
      a ^ (n - k) • (a ^ k • ⊤ ⊓ L.range) := by
    simpa only [span_singleton_pow, ideal_span_singleton_smul] using
      (span {a}).exists_pow_inf_eq_pow_smul L.range
  -- `N (θ, v) = (L θ + a ^ (k + 1) • v, C θ)`, and `Y` is its range
  let N : (G →₀ O) × (X → Matrix σ σ O) →ₗ[O] (X → Matrix σ σ O) × (d → QuotSpan a) :=
    (L.prod C).coprod (a ^ (k + 1) • inl O (X → Matrix σ σ O) (d → QuotSpan a))
  -- the action of `g` on the target of `N` is induced by a linear map `shift g` of the source
  let shift (g : G) : End O ((G →₀ O) × (X → Matrix σ σ O)) :=
    prodMap (lsum O fun h ↦ lsingle (g * h) - lsingle g) (mulLeft O fun x ↦ u x g)
  have h_shift (g : G) :
      ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod (actionRep O (d → QuotSpan a) ρ)) g
        ∘ₗ N = N ∘ₗ shift g := by
    -- both components are checked on the generators, by the cocycle rule and `mul_sub`
    ext <;> simp [N, L, C, shift, h_coc, mul_sub]
  refine ⟨k + 1, ⟨N.range, ?_⟩, ?_, fun g v ↦ ?_⟩
  · rintro g _ ⟨z, rfl⟩
    exact ⟨shift g z, (LinearMap.congr_fun (h_shift g) z).symm⟩
  · -- a point `N (θ, v)` of `Y` with first component zero is zero
    refine (injective_iff_map_eq_zero
      (domRestrict (fst O (X → Matrix σ σ O) (d → QuotSpan a)) N.range)).2 ?_
    rintro ⟨_, ⟨θ, v⟩, rfl⟩ (h_fst : (N (θ, v)).fst = 0)
    have hv : L θ = a ^ (k + 1) • -v := by simpa [N, add_eq_zero_iff_eq_neg] using h_fst
    -- by `hk`, `L θ = L (a • η)` for some `η`; so `C θ = a • C η = 0`
    have h_mem : L θ ∈ a ^ (k + 1) • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range :=
      ⟨⟨-v, Submodule.mem_top, hv.symm⟩, L.mem_range_self θ⟩
    rw [hk (k + 1) k.le_succ] at h_mem
    obtain ⟨w, ⟨-, η, hw : L η = w⟩, hη : a ^ (k + 1 - k) • w = L θ⟩ := h_mem
    have h_aη : a • C η = 0 := funext fun i : d ↦ smul_quot_eq_zero_of_dvd dvd_rfl (C η i)
    have h_snd : C θ = 0 := by simpa [h_aη] using h_ker (a • η - θ) (by simp [← hη, hw])
    exact Subtype.ext (Prod.ext h_fst (by simpa [N] using h_snd))
  · exact ⟨(.single g 1, v), by simp [N, L, C]⟩

end Cocycles

end CocyclesAndSummands

/-!
## Crystalline conditions above ℓ as relations on cocycles, and crystalline colength

* `New.Selmer.localChart`: a chosen identification of the decomposition group at `v` with a subgroup
  of `Gal(ℚ̄_ℓ / ℚ_ℓ)`.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`New.relationsOn Z` is the set of relations that hold on `Z`, `New.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `New.relLength S T` the length of
`S / (S ⊓ T)`.
-/

section CrystallineConditions

variable (ℓ : ℕ) [ThePrime ℓ] {n : Type*} [Fintype n] [DecidableEq n]
  (E : Type) [Field E] [CMFieldWithRoot5040 E] (v : placesDividing E ℓ) {O : CoeffRing ℓ}

variable {ℓ E} (u : Gal(Ω/E) →* Matrix n n O)

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` with a primitive `5040`-th root of
unity, `O` the ring of integers of a finite Galois extension of `ℚ_ℓ` in `ℚ̄_ℓ`, and `u` a matrix
representation of `Gal(Ω/E)` over `O`. A function `c : Gal(Ω/E) → (O/a)^n` obeys the relations
`New.Selmer.crysRelations u` if and only if, for every place `v` of `E` above `ℓ`, its restriction
to the decomposition group of the chosen place over `v` obeys every linear relation
(`New.relationsOn`) that holds on the crystalline cocycles `New.Selmer.crysCocyclesAt v u`. -/
lemma obeying_crysRelations (u : Gal(Ω/E) →* Matrix n n O) {a : ↑O} :
    obeying (crysRelations u) (QuotSpan a) =
      ⨅ v : placesDividing E ℓ, (obeying (relationsOn (crysCocyclesAt v u)) (QuotSpan a)).comap
        (LinearMap.funLeft O (n → QuotSpan a) (↑)) := by
  ext c
  -- A relation pushed forward by `Finsupp.mapDomain` is evaluated on the restriction of `c`.
  simp [crysRelations, obeying, forall_comm (α := _ →₀ _), LinearMap.funLeft, Function.comp_def]

end CrystallineConditions

/-!
## Embeddings at a place above ℓ, local degree and Tate twists

`New.Selmer.IsCompletionGroup e j` says that `j` is an open embedding onto the elements that fix
`e E`.
-/

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.TateDualBound
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A bound for non-crystalline cocycles modulo `ℓ ^ m` by the Tate dual lattice

This file proves a local estimate at a place above `ℓ`, by Tate duality. The group `Γ` maps to the
absolute Galois group of `ℚ_ℓ` (`OverGp Γ ℓ`), `R` is the integer ring of a finite extension of
`ℚ_ℓ` (`PadicIntegerRing R ℓ`), and `L = R ^ d` is the lattice of a matrix representation of `Γ`
(`matrixLattice`). `QuotSpan a` is the ring `R / a`.

* `New.Selmer.ComesFromClass`: a map with values modulo `ℓ ^ m` is the image of a crystalline
  cocycle of a lattice of a given class.
* `New.Selmer.relLength_le_of_comesFromClass`: if the map of `Γ` to the Galois group is an open
  embedding and `L` lies in the class, a module of maps that come from the class, modulo the
  reductions of the crystalline cocycles of `L`, is at most as long as the crystalline cocycles of
  the Tate dual of `L` modulo those orthogonal to the class.
* `New.Selmer.comesFromClass_of_mem_ribetCocycles`: let `η : Γ →* G`, and let the lattices of all
  `u x ∘ η` lie in the class. Then the restriction along `η` of a cocycle in `ribetCocycles u ρ`
  comes from the class.
* `New.Selmer.relLength_ribetCocycles_le`: if the map of `Γ` to the Galois group is an open
  embedding and the lattices of `ρ ∘ η` and of all `u x ∘ η` lie in the class, the same bound holds
  for `ribetCocycles u ρ` modulo the cocycles whose restriction along `η` obeys the linear
  relations that hold on the crystalline cocycles of the lattice `L` of `ρ ∘ η`.

Notions from other files:
* `New.Lift.InClass F K U`: the class of `Γ`-lattices `Y` over `R` (`GalLattice R Γ`) with three
  properties: the periods of `Y` that are fixed by almost all elements of `Γ` near `1` and along the
  filter `F` on `Γ` span; at each algebra map `ι : R → ℂ_ℓ` the Hodge–Tate jumps of `Y` lie in the
  finite set `U ι`; and on the periods of `Y` the polynomial `Q` over `R`, evaluated at the action
  of an element `s` of `Γ`, is zero whenever `s` is in inertia and `K s Q` holds. Such lattices
  are potentially crystalline.
* `New.Period.crysCocycles`: the module `Z_f(T)` of maps `c : Γ → T` that become coboundaries in
  `Bmax ⊗ T`.
* `New.Lift.cupOrthogonal 𝒬 L`: the maps `c : Γ → L` whose cup product with every crystalline
  cocycle of every `Y` in `𝒬` is a coboundary, for every `k` and every pairing `Y × L → ℤ/ℓᵏ(1)`
  given by a `New.Lift.Pairing`.
* `New.Selmer.ribetCocycles u ρ a`: the cocycles for `ρ` with values modulo `a` that obey the
  linear relations among the families `(u x g - 1)_x`.

The estimate bounds the non-crystalline defect above `ℓ` of the cocycles used in
`New.Congruences.FirstOrder.RibetElement`.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work.
-/

open _root_.GRHReadable.New _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.Module _root_.Matrix.Module _root_.GRHReadable.Function _root_.Function _root_.Topology _root_.Submodule _root_.GRHReadable.New.Period.crysCocycles _root_.Ideal.Quotient _root_.NeZero _root_.LinearMap _root_.LE _root_.Matrix.LE _root_.DistribSMul

/-- A vector over `R` reduces to `0` modulo `ℓ ^ m` exactly if it lies in `ℓ ^ m R ^ d`. -/
lemma New.Selmer.ker_compLeft_mkQ_eq_pPowMultiples {ℓ : ℕ} [ThePrime ℓ] {R d : Type} [CommRing R]
    [Algebra ℤ_[ℓ] R] (m : ℕ) :
    ((mkQ (R ∙ (ℓ : R) ^ m)).compLeft d).toAddMonoidHom.ker = Period.pPowMultiples (d → R) m := by
  ext x
  -- Both sides say that every coordinate of `x` is divisible by `ℓ ^ m`.
  change (mkQ (R ∙ (ℓ : R) ^ m)).compLeft d x = 0 ↔ ∃ y : d → R, (ℓ : ℤ_[ℓ]) ^ m • y = x
  simp [Algebra.smul_def, funext_iff, eq_zero_iff_mem, mem_span_singleton, Classical.skolem,
    mul_comm]

/-- Let `Y` and `L` be `R`-lattices with an action of `Γ`, and let the `R`-linear map `q : Y → L` be
equivariant modulo `ℓ ^ m L` (`pPowMultiples L m`). Let `ψ` be the form `y ⊗ φ ↦ φ (q y)` on
`Y ⊗ L^∨(1)`. Then the coboundary `g ↦ g ψ - ψ` is `ℓ ^ m` times a crystalline cocycle of the Tate
dual of `Y ⊗ L^∨(1)`. -/
lemma New.Selmer.exists_crysCocycles_pow_smul_eq_coboundary {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type}
    [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [OverGp Γ ℓ] {Y L : GalLattice R Γ} {m : ℕ}
    {q : Y →ₗ[R] L} (hq : ∀ (g : Γ) (y : Y), L.ρ g (q y) - q (Y.ρ g y) ∈ Period.pPowMultiples L m) :
    let ψ : (Y.tensor L.tateDual).tateDual := TensorProduct.lift (Dual.eval R L ∘ₗ q)
    ∃ c ∈ crysCocycles (Y.tensor L.tateDual).tateDual.ρ,
      ∀ g : Γ, ℓ ^ m • c g = (Y.tensor L.tateDual).tateDual.ρ g ψ - ψ := by
  intro ψ
  -- Divide: `g q - q = ℓ ^ m δ g` for linear maps `δ g : Y → L`.
  let mul : L →ₗ[R] L := toLinearMap R L ((ℓ : ℤ_[ℓ]) ^ m)
  have exists_δ (g : Γ) : ∃ δ : Y →ₗ[R] L, ∀ y : Y, mul (δ y) = (Y.ρ.linHom L.ρ g q - q) y := by
    have h_range (y : Y) : (Y.ρ.linHom L.ρ g q - q) y ∈ LinearMap.range mul := by
      simpa [mul] using hq g (Y.ρ g⁻¹ y)
    exact ⟨_, codRestrictOfInjective_comp_apply _ mul (smul_right_injective L NeZero.out) h_range⟩
  choose δ hδ using exists_δ
  -- The forms `c g : y ⊗ φ ↦ φ (δ g y)` give the cocycle, as `crysCocycles` is saturated.
  let c (g : Γ) : (Y.tensor L.tateDual).tateDual := TensorProduct.lift (Dual.eval R L ∘ₗ δ g)
  have c_cob (g : Γ) : (ℓ : ℤ_[ℓ]) ^ m • c g = (Y.tensor L.tateDual).tateDual.ρ g ψ - ψ := by
    ext y φ
    simpa [c, ψ, mul] using congrArg φ (hδ g y)
  refine ⟨c, crysCocycles.mem_of_smul_mem (a := (ℓ : ℤ_[ℓ]) ^ m) NeZero.out ?_, mod_cast c_cob⟩
  rw [show (ℓ : ℤ_[ℓ]) ^ m • c = _ from funext c_cob]
  exact coboundary_mem ψ

/-- Let the map `𝒥.toGp` from `Γ` to the absolute Galois group of `ℚ_ℓ` be an open embedding, and
let `R` be the integer ring of a finite extension of `ℚ_ℓ`. Let `InClass F K U` be the class of
potentially crystalline `Γ`-lattices `Y` over `R` such that `Bmax ⊗ Y` is spanned by the periods
fixed near `1` and along the filter `F`, the Hodge–Tate jumps at each `ι : R → ℂ_ℓ` lie in `U ι`,
and `Q(s) = 0` on the periods for `s` in inertia with `K s Q`. Let the lattice `L = R ^ d` of
`σ` lie in the class. Let `N` be a module of maps `Γ → L / ℓ ^ m`, each of the form `t ∘ a` for a
crystalline cocycle `a` of a lattice `Y` of the class and a `Γ`-equivariant `R`-linear map
`t : Y → L / ℓ ^ m` (`ComesFromClass`). Then the length of `N` modulo the reductions of the
crystalline cocycles of `L` is at most the length of the crystalline cocycles of the Tate dual
`L^∨(1)` modulo those whose cup products with the crystalline cocycles of all lattices of the class
are coboundaries (`dualDefect`). Here `relLength S T` is the length of `S / (S ∩ T)`. -/
lemma New.Selmer.relLength_le_of_comesFromClass {ℓ : ℕ} [ThePrime ℓ] {R Γ d : Type} [CommRing R]
    [PadicIntegerRing R ℓ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Fintype d]
    [DecidableEq d] [𝒥 : OverGp Γ ℓ] (h_emb : IsOpenEmbedding 𝒥.toGp) {σ : Γ →* Matrix d d R}
    {F : Filter Γ} {K : Γ → Polynomial R → Prop} {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hL : InClass F K U (matrixLattice σ)) {m : ℕ}
    {N : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R))}
    (hN : ∀ s ∈ N, ComesFromClass (InClass F K U) σ m s) :
    relLength N ((crysCocycles (matrixLattice σ).ρ).map
        (((mkQ (R ∙ (ℓ : R) ^ m)).compLeft d).compLeft Γ)) ≤
      dualDefect (InClass F K U) (matrixLattice σ).tateDual := by
  -- Apply local duality modulo `ℓ ^ m`. Each member of `N`, like each reduction of a crystalline
  -- cocycle of `L`, comes from the class, so it is orthogonal to `cupOrthogonal`.
  let L : GalLattice R Γ := matrixLattice σ
  -- `f` turns the evaluation pairing of the dual and `L` into a perfect pairing `b` over `ℤ_[ℓ]`.
  obtain ⟨f, hf⟩ : ∃ f : Dual ℤ_[ℓ] R, Bijective ((restrictScalarsₗ ℤ_[ℓ] R L R ℤ_[ℓ]).compr₂ f) :=
    exists_perfect_pairing
  let b : L.tateDual ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L := .ofBijective _ hf
  let : TopologicalSpace (QuotSpan (ℓ ^ m : R)) := ⊥
  have : DiscreteTopology (QuotSpan (ℓ ^ m : R)) := discreteTopology_bot _
  -- The reduction `τ` modulo `ℓ ^ m` is onto, has the kernel `ℓ ^ m L` and is equivariant.
  let τ : (d → R) →ₗ[R] d → QuotSpan (ℓ ^ m : R) := (mkQ (R ∙ (ℓ : R) ^ m)).compLeft d
  have τ_surj : Surjective τ := mk_surjective.comp_left
  have τ_ker : τ.toAddMonoidHom.ker = Period.pPowMultiples L m :=
    ker_compLeft_mkQ_eq_pPowMultiples m
  have τ_equiv (g : Γ) (x : L) : τ (L.ρ g x) = σ g • τ x :=
    funext fun i ↦ map_sum (mkQ (R ∙ (ℓ : R) ^ m)) (fun j : d ↦ σ g i j * x j) Finset.univ
  -- A crystalline cocycle of a lattice of the class, mapped to `L / ℓ ^ m`, is continuous.
  have cont_red {Y : GalLattice R Γ} (hY : InClass F K U Y) (q : Y →ₗ[R] L) {a : Γ → Y}
      (ha : a ∈ crysCocycles Y.ρ) : Continuous ((τ ∘ₗ q) ∘ a) :=
    continuous_comp h_emb hY.isPotentiallyCrystalline (τ ∘ₗ q).toAddMonoidHom
      (fun y ↦ funext fun i ↦ nsmul_quot_eq_zero dvd_rfl (τ (q y) i)) ha
  -- So `L / ℓ ^ m` is a discrete `Γ`-module: `g ↦ g • τ x` is a coboundary plus a constant.
  let V : DiscreteModule ℤ_[ℓ] Γ := .of (actionRep ℤ_[ℓ] (d → QuotSpan (ℓ ^ m : R)) σ) <| by
    suffices ∀ x : L, Continuous fun g : Γ ↦ σ g • τ x by
      simpa [τ_surj.forall, continuous_prod_of_discrete_right]
    intro x
    simpa [τ_equiv] using (cont_red (Y := L) hL .id (coboundary_mem x)).add_const (τ x)
  let A : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R)) := (crysCocycles L.ρ).map (τ.compLeft Γ)
  let H : Submodule R (Γ → L.tateDual) := cupOrthogonal (InClass F K U) L.tateDual
  -- A map that comes from the class is a continuous cocycle, and its cup products with the members
  -- of `H` are coboundaries.
  have orthogonal (s : Γ → V) (hs : ComesFromClass (InClass F K U) σ m s) :
      IsCupOrthogonal b m (V := V) (τ.restrictScalars ℤ_[ℓ]) H.toAddSubgroup s := by
    obtain ⟨Y, hY, t, t_equiv, a, ha, rfl⟩ := hs
    -- Lift `t` to a linear map `q : Y → L`, which is equivariant modulo `ℓ ^ m`.
    obtain ⟨q, rfl⟩ := projective_lifting_property τ t τ_surj
    have q_equiv (g : Γ) (y : Y) : τ (q (Y.ρ g y)) = σ g • τ (q y) := t_equiv g y
    -- The pairing `(y, φ) ↦ f (φ (q y))` modulo `ℓ ^ m` is one of those tested in `cupOrthogonal`.
    obtain ⟨c, hc, c_cob⟩ := exists_crysCocycles_pow_smul_eq_coboundary (q := q) (m := m)
      fun g y ↦ τ_ker.le (by simp [τ_equiv, q_equiv])
    let P : Pairing Y L.tateDual :=
      { exponent := m, integralForm := TensorProduct.lift (Dual.eval R L ∘ₗ q), toZp := f,
        cocycle := ⟨c, hc⟩, pow_smul_cocycle := c_cob }
    have cocycle_eq (g h : Γ) : τ (q (a (g * h))) = τ (q (a g)) + σ g • τ (q (a h)) := by
      rw [apply_mul ha, map_add, map_add, q_equiv]
    -- The cup product of `q ∘ a` and `z` under `b` is that of `a` and `z` under `P`.
    exact ⟨⟨cont_red hY q ha, cocycle_eq⟩, q ∘ a, rfl, fun z hz ↦ hz Y P hY a ha⟩
  -- Local duality: `[N : N ∩ A]` divides the index of `H ∩ Z` in the crystalline cocycles `Z` of
  -- the dual. The reduction of a crystalline cocycle of `L` comes from the class by `τ` itself.
  have index_dvd : A.toAddSubgroup.relIndex N.toAddSubgroup ∣
      H.toAddSubgroup.relIndex (crysCocycles L.tateDual.ρ).toAddSubgroup :=
    IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal h_emb hL.isPotentiallyCrystalline
      hL.dual.isPotentiallyCrystalline b
      (by simp [b, ← map_mul]) (V := V) (q := τ.restrictScalars ℤ_[ℓ]) τ_equiv τ_surj τ_ker
      (fun z hz ↦ orthogonal (τ ∘ z) ⟨L, hL, τ, τ_equiv, z, hz, rfl⟩)
      fun s hs ↦ orthogonal s (hN s hs)
  -- A relative index is the cardinality of the quotient whose length is `relLength`.
  change relLength N A ≤ relLength (crysCocycles L.tateDual.ρ) H
  exact length_le_of_card_dvd ℓ index_dvd

/-- Let `Γ` be a group with a map to the absolute Galois group of `ℚ_ℓ` with open image
(`OverGp Γ ℓ`), and let `R` be the integer ring of a finite extension of `ℚ_ℓ`. Let `InClass F K U`
be the class of potentially crystalline `Γ`-lattices `Y` over `R` such that `Bmax ⊗ Y` is spanned by
the periods fixed near `1` and along the filter `F`, the Hodge–Tate jumps at each `ι : R → ℂ_ℓ` lie
in `U ι`, and `Q(s) = 0` on the periods for `s` in inertia with `K s Q`. Let `η : Γ →* G`, let `u x`
be matrix representations of `G` of size `n`, and let the lattices `R ^ n` of all `u x ∘ η` lie in
the class. Let `w` be a cocycle of `G` for the matrix representation `ρ`, with values in
`(R / ℓ ^ m) ^ d`, that obeys the linear relations among the families `(u x g - 1)_x`
(`ribetCocycles`). Then `w ∘ η` is the image of a crystalline cocycle of a lattice `Y` of the class
under an `R`-linear map `Y → (R / ℓ ^ m) ^ d` that is equivariant for `ρ ∘ η` (`ComesFromClass`). -/
lemma New.Selmer.comesFromClass_of_mem_ribetCocycles {ℓ : ℕ} [ThePrime ℓ] {X n R Γ G d : Type}
    [Fintype X] [Fintype n] [DecidableEq n] [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [Group G]
    [Fintype d] [DecidableEq d] [OverGp Γ ℓ] {η : Γ →* G} {u : X → G →* Matrix n n R}
    {ρ : G →* Matrix d d R} {F : Filter Γ} {K : Γ → Polynomial R → Prop}
    {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ x : X, InClass F K U (matrixLattice ((u x).comp η))) {m : ℕ}
    {w : G → d → QuotSpan (ℓ ^ m : R)} (hw : w ∈ ribetCocycles u ρ (ℓ ^ m)) :
    ComesFromClass (InClass F K U) (ρ.comp η) m (w ∘ η) := by
  -- `Y` is a subrepresentation of (families of matrices) × (values), determined by its first
  -- component (`Y_inj`), that contains all `(u g - 1 + (ℓ ^ m) ^ k • v, w g)` (`hY`).
  obtain ⟨k, Y, Y_inj, hY⟩ : ∃ (k : ℕ) (Y : Subrepresentation
        ((actionRep R (X → Matrix n n R) (MonoidHom.pi u)).prod
          (actionRep R (d → QuotSpan (ℓ ^ m : R)) ρ))),
      Injective (fun y : Y.toSubmodule ↦ y.val.fst) ∧ ∀ (g : G) (v : X → Matrix n n R),
        ((fun x : X ↦ u x g - 1) + (ℓ ^ m : R) ^ k • v, w g) ∈ Y :=
    ribetCocycles.exists_graph_subrepresentation u ρ hw
  have : IsTorsionFree R Y.toSubmodule := Y_inj.moduleIsTorsionFree _ fun _ _ ↦ rfl
  let Y' : GalLattice R Γ := ⟨Y.toSubmodule, Y.toRepresentation.comp η⟩
  -- The second component `t` is equivariant and maps `a` to the restriction of `w`.
  let t : Y' →ₗ[R] d → QuotSpan (ℓ ^ m : R) :=
    LinearMap.snd R (X → Matrix n n R) (d → QuotSpan (ℓ ^ m : R)) ∘ₗ Y.toSubmodule.subtype
  let a : Γ → Y' := fun g ↦ ⟨((fun x ↦ u x (η g) - 1) + (ℓ ^ m : R) ^ k • 0, w (η g)), hY (η g) 0⟩
  refine ⟨Y', ?_, t, fun _ _ ↦ rfl, a, ?_, rfl⟩
  · -- The columns of the first component embed `Y'` in a sum of the lattices of the `u x ∘ η`.
    let col (c : X × n) : Y' →ₗ[R] matrixLattice ((u c.1).comp η) :=
      { toFun y i := y.val.fst c.1 i c.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    refine .of_jointly_injective (fun c : X × n ↦ hu c.1) col (fun _ _ _ ↦ rfl) fun y hy ↦ Y_inj ?_
    exact funext fun x ↦ Matrix.ext fun i j ↦ congrFun (hy (x, j)) i
  · -- `(ℓ ^ m) ^ k • a` is the coboundary of `y₀`, whose first component equals
    -- `(ℓ ^ m) ^ k • 1` as `u x 1 = 1`, and `crysCocycles` is saturated.
    let y₀ : Y' := ⟨((fun x ↦ u x 1 - 1) + (ℓ ^ m : R) ^ k • 1, w 1), hY 1 1⟩
    have cob_eq : (fun g : Γ ↦ Y'.ρ g y₀ - y₀) = ((ℓ : ℤ_[ℓ]) ^ m) ^ k • a := by
      refine funext fun g ↦ Y_inj (funext fun x ↦ ?_)
      change u x (η g) * (u x 1 - 1 + (ℓ ^ m : R) ^ k • 1) - (u x 1 - 1 + (ℓ ^ m : R) ^ k • 1) =
        ((ℓ : ℤ_[ℓ]) ^ m) ^ k • (u x (η g) - 1 + (ℓ ^ m : R) ^ k • 0)
      rw [← algebraMap_smul R (((ℓ : ℤ_[ℓ]) ^ m) ^ k)]
      simp [smul_sub]
    refine crysCocycles.mem_of_smul_mem (a := ((ℓ : ℤ_[ℓ]) ^ m) ^ k) NeZero.out ?_
    rw [← cob_eq]
    exact coboundary_mem y₀

/-- Let the map `𝒥.toGp` from `Γ` to the absolute Galois group of `ℚ_ℓ` be an open embedding, let
`R` be the integer ring of a finite extension of `ℚ_ℓ`, and let `η : Γ →* G`. Let `u x` (`x : X`)
and `ρ` be matrix representations of `G` over `R` of sizes `n` and `d`. Let the lattices of all
`u x ∘ η` and the lattice `L` of `ρ ∘ η` lie in `InClass F K U`, the class of potentially
crystalline `Γ`-lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods fixed near `1` and along
the filter `F`, the Hodge–Tate jumps at each `ι : R → ℂ_ℓ` lie in `U ι`, and `Q(s) = 0` on the
periods for `s` in inertia with `K s Q`. Take the cocycles of `G` for `ρ` with values modulo `ℓ ^ m`
that obey the linear relations among the families `(u x g - 1)_x` (`ribetCocycles`), modulo those
whose restriction along `η` obeys (`obeying`) all linear relations that hold on the crystalline
cocycles of `L` (`relationsOn`). The length of this quotient is at most that of the crystalline
cocycles of the Tate dual `L^∨(1)` modulo those whose cup products with the crystalline cocycles of
all lattices of the class are coboundaries (`dualDefect`). -/
lemma New.Selmer.relLength_ribetCocycles_le {ℓ : ℕ} [ThePrime ℓ] {X n R Γ G d : Type} [Fintype X]
    [Fintype n] [DecidableEq n] [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Group G] [Fintype d] [DecidableEq d] [𝒥 : OverGp Γ ℓ]
    (h_emb : IsOpenEmbedding 𝒥.toGp) {η : Γ →* G} {u : X → G →* Matrix n n R}
    {ρ : G →* Matrix d d R}
    {F : Filter Γ} {K : Γ → Polynomial R → Prop} {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ x : X, InClass F K U (matrixLattice ((u x).comp η))) (m : ℕ)
    (hL : InClass F K U (matrixLattice (ρ.comp η))) :
    relLength (ribetCocycles u ρ (ℓ ^ m))
        ((obeying (relationsOn (crysCocycles (matrixLattice (ρ.comp η)).ρ))
          (QuotSpan (ℓ ^ m : R))).comap (LinearMap.funLeft R (d → QuotSpan (ℓ ^ m : R)) η)) ≤
      dualDefect (InClass F K U) (matrixLattice (ρ.comp η)).tateDual := by
  let L : GalLattice R Γ := matrixLattice (ρ.comp η)
  let restrict : (G → d → QuotSpan (ℓ ^ m : R)) →ₗ[R] Γ → d → QuotSpan (ℓ ^ m : R) :=
    LinearMap.funLeft R (d → QuotSpan (ℓ ^ m : R)) η
  -- `N` holds the restrictions along `η`, `A` the reductions of the crystalline cocycles of `L`,
  -- and `B` the maps that obey the linear relations that hold on these cocycles.
  let N : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R)) := (ribetCocycles u ρ (ℓ ^ m)).map restrict
  let A : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R)) :=
    (crysCocycles L.ρ).map (((mkQ (R ∙ (ℓ : R) ^ m)).compLeft d).compLeft Γ)
  let B : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R)) :=
    obeying (relationsOn (crysCocycles L.ρ)) (QuotSpan (ℓ ^ m : R))
  have hN : ∀ s ∈ N, ComesFromClass (InClass F K U) (ρ.comp η) m s :=
    Set.forall_mem_image.2 fun w hw ↦ comesFromClass_of_mem_ribetCocycles hu hw
  calc relLength (ribetCocycles u ρ (ℓ ^ m)) (B.comap restrict)
      = relLength N B := relLength_comap (ribetCocycles u ρ (ℓ ^ m)) restrict
    _ ≤ relLength N A := relLength_mono le_rfl (map_le_iff_le_comap.2 mkQ_mem_obeying_relationsOn)
    _ ≤ dualDefect (InClass F K U) L.tateDual := relLength_le_of_comesFromClass h_emb hL hN
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TraceRelations
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Constants, trace relations, lattices and local defects for Ribet's method

This file fixes the constants of Ribet's method: the bound `New.Selmer.oddClassBound` for the odd
classes, the local defect bound, the error term `New.Selmer.denominatorError` and the clearing
bound `New.Selmer.clearingBound`. It checks the trace relations and chooses block diagonal lattices
for representations with the trace of a twisted main summand plus `t` powers of the cyclotomic
character. It adds up the crystalline colengths of the summands and bounds the local defects.
Here `New.ellVal` is the valuation on `ℚ̄_ℓ` with `ellVal ℓ = 1`, with negative values replaced
by 0, and `New.inertiaAbove S` is the union of the inertia groups above `S`. The primes
`p₀ = D.levelPrime 0` and `p₁ = D.levelPrime 1` give the principal level.

## Main definitions and results

* `New.Selmer.exists_blockDiagonal_lattice`: let the trace form be non-degenerate on the span of the
  image of `R'`, let `R'` have the trace of the twisted main summand `ψ R` plus the characters
  `O(-e)`, `e < t`, and let the twisted lattice `ψ' R₀` span all matrices over `O`. Then `R'` has a
  lattice that is block diagonal with summands `ψ' R₀` and the characters.
* `New.Selmer.crystallineColength_le_sum_dualDefect`: at each place `v` above `ℓ` let the lattices
  of all `u x` and of `ρ` lie in the class `InClass (F v) (C v) (U v)`. Then the crystalline members
  have colength, among Ribet's cocycles modulo `ℓ ^ M`, at most the sum over `v` of the defects
  `dualDefect`.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`; their
  `normLength` is length over `O`, scaled so that `O/ℓ` has length 1.
* `New.Selmer.tateTwist`: the rank-one representation `O(-e)`, given by the power `e` of the inverse
  `New.Selmer.cyclotomicInv` of the cyclotomic character.
* `New.Selmer.crystallineColength`: the length of the cocycles of a summand that obey the linear
  relations among the `u x g - 1`, modulo those that obey the crystalline relations above `ℓ`.
* `New.Selmer.IsLiftSetting`: a descent pair `V` (`New.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `New.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.

## Relation to the literature

The torsion cocycles that Ribet's method produces in the summands of a lift's Galois representation
need not reduce from crystalline ones. Local duality and a case analysis on ℓ bound their total
distance from the crystalline condition, over all summands and places above ℓ, by an explicit bound.
It is known that torsion crystalline classes can miss reductions of crystalline ones by a bounded
defect that vanishes for small weights. Related work: Sweeting, Bloch–Kato conjecture for
four-dimensional symplectic representations, 2025; Chang–Diamond, Extensions of rank one
(φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois representations and a conjecture of Fontaine,
2007.
-/

namespace New.Selmer

section RibetElement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D} {O : CoeffRing ℓ}

variable [PadicIso ℓ]

omit [PadicIso ℓ] in
open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift in
/-- Ribet's cocycles above `ℓ`. At each place `v` above `ℓ`, let the restrictions of all `u x` and
of `ρ` lie in the class `InClass (F v) (C v) (U v)` of local lattices. This means three things.
Their periods are admissible along the filter `F v`. Their Hodge–Tate jumps lie in the sets `U v`.
Each inertial `s` is killed by every polynomial `Q` with `C v s Q`. Take the cocycles of `ρ` modulo
`ℓ ^ M` that obey the linear relations among the `u x g - 1`. Those that also obey the crystalline
relations above `ℓ` have colength at most the sum over `v` of the `dualDefect`. This defect is the
length of the crystalline cocycles of the Tate dual of `ρ`, modulo those orthogonal under cup
product to the class. -/
lemma crystallineColength_le_sum_dualDefect_oai [Fintype Y] {u : Y → AbsGal D →* Matrix n n O}
    {ρ : AbsGal D →* Matrix r r O}
    {F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.1))}
    {C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.1) → O[X] → Prop}
    {U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
    (hρ : ∀ v : placesDividing D.E ℓ, InClass (F v) (C v) (U v) (localLattice ρ v)) (M : ℕ) :
    crystallineColength ρ u M ≤ ∑ v : placesDividing D.E ℓ,
      dualDefect (InClass (F v) (C v) (U v)) (localLattice ρ v).tateDual := by
  rw [crystallineColength, obeying_crysRelations]
  exact (relLength_iInf_le _ _).trans (sum_le_sum fun v _ ↦
    relLength_ribetCocycles_le (localChart ℓ D.E v).inducesPlace.2.1 (hu v) M (hρ v))

end RibetElement

end New.Selmer
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.crystallineColength_le_sum_dualDefect_oai := @GRHReadable.New.Selmer.crystallineColength_le_sum_dualDefect_oai
