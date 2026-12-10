-- Prove2me | solution 1 for GRHReadable.New.Filling.enorm_amplitudeSum_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:57:35.416024+00:00
-- url     : https://prove2.me/submissions/1a59f041-0608-403c-9d59-60fc8fadf197

import Mathlib
import Definitions.hex_81.hex_33.Def_GRHReadableT133
import Definitions.hex_ac.hex_4b.Def_GRHReadableT154
import Theorems.hex_83.hex_3a.Thm_GRHReadable_New_Filling_enorm_amplitudeSum_le_of_termDiscNorm_le
import Theorems.hex_10.hex_f0.Thm_GRHReadable_New_Filling_enorm_amplitudeSum_le_orbitBound_top
import Theorems.hex_1a.hex_85.Thm_GRHReadable_New_Filling_hasSum_amplitudeSum_of_cutoff
import Theorems.hex_1e.hex_9b.Thm_GRHReadable_New_Filling_tsum_lintegral_classCutoff_mul_majorant_le

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices

This file studies matrices over a commutative ring `A` that are integral with respect to a subring
`R`. The model is the ring of integral adeles inside the finite adeles. `New.IsIntMatrix R M` says
that all entries of `M` lie in `R`. The property `New.IsValuationPair R` says that of two elements
of `A` one divides the other over `R`, piece by piece along an idempotent of `R`. The file also
defines column lattices and indices of lattices, and studies principal congruence subgroups of
unitary groups.

## Main definitions and results

* `New.IsValuationPair.smith_normal_form`: a square matrix over `A` is diagonalized by row and
  column operations over a subring `R` that satisfies `New.IsValuationPair`.
* `New.exists_invTransposeGL_inv_eq`: for such a subring `O` of `R`, `gᵀ` lies in the double coset
  `GL n O * g * GL n O`.
* `New.IsHeckeFunction.heckeFun_adjoint`, `New.IsHeckeFunction.heckeFun_comm`: adjoints and
  commutativity of Hecke operators for `K = GL n O`, with `O` a valuation subring of a field.
* `New.submoduleIndex`, `New.denomIndex`: the relative index of two `R`-modules, and the index of
  the denominator of `a`. An infinite index is read as `0`.
* `New.colLattice`, `New.preimageLattice`: the span of the columns of `M`, and the vectors `M` makes
  integral.
* `New.unitaryLevel`: the principal congruence subgroup of the unitary group `New.U J`.

Notions from other files:
* `New.intGL n O`: for a subring `O` of `R`, the subgroup of `GL n R` of matrices that have,
  together with their inverse, all entries in `O`.
* `New.U J`: the unitary group of `J`, the `g` in `GL n R` with `gᴴ * J * g = J`.
* `New.heckeFun π K f`: the operator `∑ f g • π g`, summed over chosen representatives `g` of
  `G ⧸ K` (zero if infinitely many terms are nonzero).
* `New.IsHeckeFunction K f`: `f` is left and right `K`-invariant and supported on finitely many
  cosets `g K`.
* `New.levelSpace π K`: the vectors of the representation `π` that are fixed by `K`.

## Relation to the literature

Known result: Commutativity of the spherical Hecke algebra of GL_n. This file proves the case that
is used, by Gelfand's trick: over a valuation subring of a field the Hecke operators commute on
fixed vectors of a representation. Source: J. Tits, Reductive groups over local fields, Corvallis
1979, 3.3.3; T. Tamagawa, On the zeta functions of a division algebra, Ann. Math. 77 (1963).

Part of a known result: the valuation pairs and integral matrices of this file are groundwork for
Witt's extension theorem for unimodular hermitian lattices and for the Iwasawa decomposition (see
`Lib.Adelic.Witt.IwasawaDecomposition`).
-/

noncomputable section

/-!
## Generalised inverses and matrix factorisations over a field

* `New.exists_mul_add_mul_eq_one`: if the kernel of `x` lies in the column space of `y`, then
  `y * e + b * x = 1` for some matrices `e` and `b`.

`x.mulVecLin.range` is the column space of `x`.
-/

/-!
## Valuation pairs and cutting along idempotents

Cutting along an idempotent `e` of `A` replaces a matrix `g` by `e g + (1 - e)`.
-/

/-! ## Smith normal form over valuation pairs -/

/-!
## The inverse transpose and Gelfand's condition for GL_n at a place

The automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`, written `transposeGL g⁻¹` (here `transposeGL g` is the
transpose `gᵀ` as an element of `GL n R`), preserves `GL n O`. When `O` satisfies
`New.IsValuationPair`, it sends `g⁻¹` into the double coset `GL n O * g * GL n O`. This is Gelfand's
condition for `K = GL n O`, where `O` is a valuation subring of a field.
-/

/-!
## Lattices over adelic pairs: indices, column lattices, unitary levels

* `New.IsAdelic`: the properties of `Ô ⊂ 𝔸f` that are used, as a class on `R ⊂ A`.
-/

namespace New

/-!
## Integral matrices, congruence subgroups of U(J), unimodular forms

`New.unitaryLevel R u J` is the group of integral isometries of `J` congruent to `1` modulo `u`. A
shape `𝔰` gives a number `ϱ` of hyperbolic planes and the index set of a middle space. For a Gram
matrix `T : 𝔰.Form A` of the middle space, `T.splitGram` is the Gram matrix of its orthogonal sum
with the `ϱ` planes.

* `New.IsUnimodular.mem_unitaryLevel`: let `J` be unimodular, let `R` be stable under the
  involution, and let `u` lie in `R`. Then the congruence alone gives membership in the level.
-/

/-!
## Functions of integral matrices and column lattices

* `New.liftIntegralFn`: a function of matrices over `B`, pulled back along `π : R → B` to integral
  matrices over `A` and extended by zero.
* `New.liftIntegralFn_mul`: multiplying the argument on both sides by invertible matrices over `R`
  corresponds to multiplying the argument of the function by their images under `π`.
-/

section ColumnLattices

open _root_.GRHReadable.Matrix _root_.Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

variable [DecidableEq n]

lemma col_mem_colLattice (j : n) : M.col j ∈ colLattice R M :=
  ⟨Pi.single j 1, single_mem_intVectors j, by simp⟩

end ColumnLattices

end New

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

section ClimbStep

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Pi

/-- Let `s`, `s'` be sets of column indices. Suppose that every row vector `l` such that `l P`
vanishes on `s` and `l P'` vanishes on `s'` has `l P X = l P' Y`. Then `P x = P' y` for some `x`
equal to `X` outside `s` and some `y` equal to `Y` outside `s'`. -/
lemma New.exists_mulVec_eq_of_annihilator {F ι α : Type*} [Field F] [Fintype ι] [Fintype α]
    (P P' : Matrix ι α F) (s s' : Set α) (X Y : α → F)
    (h_agree : ∀ l : ι → F,
      (∀ b ∈ s, (l ᵥ* P) b = 0) → (∀ b ∈ s', (l ᵥ* P') b = 0) → l ᵥ* P ⬝ᵥ X = l ᵥ* P' ⬝ᵥ Y) :
    ∃ x y : α → F, P *ᵥ x = P' *ᵥ y ∧
      (∀ b : α, b ∉ s → x b = X b) ∧ ∀ b : α, b ∉ s' → y b = Y b := by
  classical
  -- By duality `P *ᵥ X - P' *ᵥ Y` lies in the span `W` of the columns of `P` in `s` and of `P'` in
  -- `s'`: otherwise a linear form killing `W` would separate `P *ᵥ X` from `P' *ᵥ Y`. Here `W` is
  -- written as the space of the `P' *ᵥ u - P *ᵥ v` with `u` zero off `s'` and `v` zero off `s`.
  let W : Submodule F (ι → F) :=
    map (P'.toLin'.coprod (-P).toLin') ((spanSubset F s').prod (spanSubset F s))
  have h_mem : P *ᵥ X - P' *ᵥ Y ∈ W := by
    by_contra h_not
    obtain ⟨f, hf_ne, hf_ker⟩ := exists_le_ker_of_notMem h_not
    -- The form `f` is the product with a row vector `l`.
    obtain ⟨l, rfl⟩ := (dotProductEquiv F ι).surjective f
    obtain ⟨hl', hl⟩ : (∀ b ∈ s', (l ᵥ* P') b = 0) ∧ ∀ b ∈ s, (l ᵥ* P) b = 0 := by
      simpa [W, map_span_le, spanSubset, dotProduct_mulVec] using hf_ker
    exact hf_ne (by simpa [dotProduct_mulVec, sub_eq_zero] using h_agree l hl hl')
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ := h_mem
  have hu_zero : ∀ b ∉ s', u b = 0 := mem_spanSubset_iff.1 hu
  have hv_zero : ∀ b ∉ s, v b = 0 := mem_spanSubset_iff.1 hv
  replace huv : P' *ᵥ u - P *ᵥ v = P *ᵥ X - P' *ᵥ Y := by simpa [sub_eq_add_neg] using huv
  refine ⟨v + X, u + Y, ?_, fun b hb ↦ by simp [hv_zero b hb], fun b hb ↦ by simp [hu_zero b hb]⟩
  simp only [mulVec_add]
  linear_combination -huv

end ClimbStep

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

`J` is a hermitian matrix over a commutative ring with involution, with form
`h(u, v) = star u ⬝ᵥ J *ᵥ v`, and `New.U J` is the group of invertible `g` with `gᴴ * J * g = J`.
For invertible such `J`, Witt's theorem says that left invertible matrices with equal Gram matrices
differ by an element of `New.U J`. It is proved over a field with nontrivial involution using
quasi-reflections. Let `E` be a CM field that contains a primitive root of unity of order 5040
(`New.HasPrimitiveRoot5040 E`). Over its integral finite adeles `New.Ô E`, invertible hermitian
matrices have orthonormal bases, units fixed by conjugation are norms, and Witt's theorem is proved
for the standard hermitian form and primitive matrices, with an integral unitary matrix. For the
split form `T.splitGram` with `ϱ` hyperbolic planes and middle block `T`, the file then studies the
frame `f = (e₁, …, e_ϱ, z)` (`𝔰.besselFrame`, whose last entry `𝔰.besselFrame 𝔰.top` is `z`) and the
action of the unipotent group `New.Shape.Form.besselU` on it.

## Main definitions and results

* `New.quasiReflection`: the quasi-reflection along `v`, for a unit `σ` with `σ + star σ = h(v, v)`.
* `New.witt_of_quasiReflection_mem`: left invertible `X`, `Y` with the same Gram matrix satisfy
  `g * X = Y` for some `g` in any subgroup of `New.U J` that contains all quasi-reflections.
* `New.witt`: the same with `g` in `New.U J`.
* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.witt_Ô`: Witt's theorem for primitive `n × k` matrices over `Ô`.
* `New.exists_unitary_eq_eichlerMap`: for hermitian `J`, the Eichler map
  `v ↦ v + h(u, v) x - h(x, v) (u + ς x)` (`New.eichlerMap`) is an isometry if `x` is isotropic, `u`
  is orthogonal to `x` and `ς + star ς = h(u, u)`.

Notions from other files:
* `New.Shape`: the data `𝔰` of a number `ϱ` of hyperbolic planes and a finite index set `κ`. A
  `T : 𝔰.Form A` is a square matrix indexed by `κ` and one more index `z`.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero. Its unitary group is `T.G`.
* `New.Shape.Form.frameGram`: the (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f
  with its image under γ, where h is the form `New.Shape.Form.splitGram T`.
* `New.frameMatrix`: the submatrix of γ on the rows and columns of the frame.
* `New.intGL`: for a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.DiscreteSeries.Bruhat.FloorGroups` and
`Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

/-!
## Left invertible and primitive matrices, quasi-reflections

* `New.IsPrimitiveMatrix`: a matrix and some left inverse of it have entries in a subring.
-/

/-!
## Orthonormal bases and norms over Ô

Two consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`New.HasPrimitiveRoot5040`), for the ring `New.Ô` of integral finite adeles of a CM field `E`. This
hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`New.exists_fixed_orthonormal_frame`).

* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
-/

/-!
## Witt's theorem over Ô

Witt's theorem for the standard hermitian form over the integral finite adeles `New.Ô E` of a CM
field `E`: primitive matrices with the same Gram matrix differ by an integral unitary matrix.

* `New.isPrimitiveMatrix_iff`: a square matrix is primitive over `O` iff it lies in `New.intGL n O`.

The proof finds an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. It then makes `a` unitary with
an orthonormal frame of `aᴴ * a` (`New.exists_orthonormal_frame_Ô`).
-/

/-!
## The unipotent Bessel group acting on the frame

The basis indices `New.Shape.BesselIndex` are `e₁, …, e_ϱ`, then the middle indices (those of `κ`
and `z`), then `e*₁, …, e*_ϱ`.

* `New.eq_one_of_mem_besselU_of_fix`: an element of `New.Shape.Form.besselU` that fixes ϱ vectors
  whose coordinates at `e*₁, …, e*_ϱ` form the identity matrix is trivial.
-/

/-!
## Eichler isometries and leading minors of the frame matrix

Eichler maps in the unitary group `New.U J`, and the matrix `Z(γ) = T.frameGram γ` of the products
of the frame with its image under `γ`.

* `New.Filling.frameGram_inv`: `Z(γ⁻¹) = Z(γ)ᴴ` when the split form is hermitian and invertible.
-/

section EichlerMaps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Fin _root_.Matrix.Fin

namespace New

variable {A : Type*} [CommRing A] [StarRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

variable {𝔰 : Shape} {T : 𝔰.Form A} {γ : T.G}

omit [StarRing A] in
/-- Cramer's rule for the last basis vector: for an `(m + 1) × (m + 1)` matrix `Z` over a
commutative ring, some `y` has `Z y = det Z` times the last basis vector, and the last coordinate
of `y` is the leading `m × m` minor of `Z`. -/
lemma exists_mulVec_eq_single_det {m : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    ∃ y : Fin (m + 1) → A,
      Z *ᵥ y = Pi.single (last m) Z.det ∧ y (last m) = leadingMinor Z (last m).castSucc := by
  -- Take the last column of the adjugate; its last entry is the cofactor of the corner entry.
  refine ⟨Z.adjugate.col (last m), funext fun i ↦ ?_, ?_⟩
  · change (Z * Z.adjugate) i (last m) = (Pi.single (last m) Z.det : Fin (m + 1) → A) i
    simp [mul_adjugate, Matrix.one_apply, Pi.single_apply]
  · change Z.adjugate (last m) (last m) = (Z.submatrix castSucc castSucc).det
    simp [adjugate_fin_succ_eq_det_submatrix]

end New

end EichlerMaps
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Floor groups, Weyl elements and the Bessel subgroup of a split unitary group

We study the unitary group of the form `T.splitGram` over a commutative ring with involution. This
form has `𝔰.ϱ` hyperbolic planes and a middle block `T`. We define the floor groups `H_l`, `𝒩_l`,
`Q_l` and Weyl elements exchanging `e_a` and `e*_a`. These serve a descent through the hyperbolic
pairs, one pair at a time. We then study the Bessel subgroup `S` (`New.Shape.Form.besselS`),
generated by the block unitriangular isometries `𝖴` (`New.Shape.Form.besselU`) and the isometries
`H` (`New.Shape.Form.besselH`) that fix all basis vectors outside `κ`.

## Main definitions and results

* `New.Shape.Form.floorGroup`: the fixer `H_l` of the floors below `l`. It decreases from `⊤` at
  `l = 0` to `⊥` for `l ≥ ϱ + 2`.
* `New.Shape.Form.unipotentBelow`, `New.Floors.FloorGroups.floorUnipotent`,
  `New.Shape.Form.partialUnitriangularGroup`: the groups `𝒩_{<l}`, `𝒩_l = H_l ∩ 𝒩_{<l+1}` and `Q_l`.
  The first increases to `New.Shape.Form.besselU` and the third decreases to it.
* `New.Floors.FloorGroups.leadingMinor_frameGram_partialUnitriangularGroup_mul`,
  `New.Filling.leadingMinor_frameGram_besselU_mul`: the leading minors of order at most `l` of the
  matrix of the products `h(f_a, γ f_b)` depend only on the double coset of `γ` under `Q_l`, and all
  of them only on the double coset under `𝖴`.
* `New.besselS_le_normalizer_besselU`: `S` normalises `𝖴`.
* `New.div_mem_unitaryLevel_of_besselU_mul`: the `h` in `H` with `h y` in `𝖴 K`, for a principal
  congruence subgroup `K`, lie in one right coset of `H ∩ K`.
* `New.simpleRootSum`, `New.simpleRootSum_mul`, `New.simpleRootSum_eq_zero_of_mem_besselH`: the sum
  of the entries just above the diagonal on the frame is additive on `S` and zero on `H`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix `J` of ϱ hyperbolic planes and a middle space with
  Gram matrix `T`: identity blocks pair the first and last ϱ indices, `T` is the middle block, all
  else is zero. `T.G` is its unitary group.
* `New.Shape.BesselIndex`: the basis indices. `inl a` is `e_a`, `eStar a` = `inr (inr a)` is `e*_a`;
  the middle indices are those in `κ` and one more, `z`. `𝔰.n` is `ϱ + 1`.
* `New.BesselIndex.level`: `a` at `e_a`, `ϱ` on the middle block, `2ϱ - a` at `e*_a`.
* `New.Shape.besselFrame`: the frame `f = (e_0, …, e_{ϱ-1}, z)`; `𝔰.top` is the position of `z`.
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for the levels.

## Relation to the literature

The file belongs to two known theories: isotropic flags in unitary groups (see
`Lib.DiscreteSeries.Bruhat.ComplexPlace`), and Poincaré series along a Bessel subgroup with their
unfolding, for which it supplies the groups. Sources: A. Borel, Introduction to automorphic forms,
Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).
-/

noncomputable section

/-!
## Floor groups and Weyl elements over a ring with involution

`New.Floors.FloorGroups.floorOf` is the floor of a basis index: `a` on the pair `e_a, e*_a`, `ϱ` on
`z`, and `ϱ + 1` on `κ`.
-/

namespace New.Floors.FloorGroups

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Ring _root_.Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

/-! ### Floors, the opposite basis vector and the Weyl elements -/

/-! ### The subgroups and their entries -/

export Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

attribute [grind .] level_besselFrame

/-! ### Inclusions, monotonicity and extreme cases -/

/-! ### Conjugation and projections -/

/-! ### Leading minors of the products of the frame vectors -/

/-- The leading minors of the matrix `T.frameGram γ` of the products `h(f_a, γ f_b)` of the frame
vectors do not change when `γ` is multiplied on either side by elements of the unipotent group
`New.Shape.Form.besselU`. -/
lemma _root_.GRHReadable.New.Filling.leadingMinor_frameGram_besselU_mul {γ u u' : T.G} (hu : u ∈ T.besselU)
    (hu' : u' ∈ T.besselU) (j : Fin (𝔰.ϱ + 1 + 1)) :
    leadingMinor (T.frameGram (u⁻¹ * γ * u').val) j = leadingMinor (T.frameGram γ) j :=
  leadingMinor_frameGram_partialUnitriangularGroup_mul
    (mem_partialUnitriangularGroup_of_mem_besselU hu)
    (mem_partialUnitriangularGroup_of_mem_besselU hu') γ le_rfl

/-! ### Action on coordinates of vectors -/

end New.Floors.FloorGroups

/-!
## The Bessel subgroup, its unipotent part and the simple root sum

`New.frameMatrix` is the square block of a matrix on the frame.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups

export Shape.Form (besselH besselS)

/-! ### Elements of `H` and the frame -/

/-! ### `S` normalises `𝖴` -/

/-! ### The additive character on `S` -/

/-! ### Principal congruence subgroups and the factor `H` -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Setup
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The data, standing hypotheses and amplitudes of the filling theorem

The data and the vocabulary of the filling theorem. The space is `V` = (`ϱ` hyperbolic
planes) ⊕ `X₀ ⊕ E z`, with `X₀` definite of rank `k = |κ|` and `h(z, z) = -N`. Its Gram matrix is
`New.Shape.Form.splitGram`, its indices are `New.Shape.BesselIndex`, and the frame
`New.Shape.besselFrame` is `(e₁, …, e_ϱ, z)`.

* `New.Filling`, `New.Filling.IsAdmissible`: the data with its size hypotheses, and the standing
  hypotheses.
* `New.Filling.G`, `New.Filling.GFin`, `New.Filling.ResidueGL`: `U(V)` over a ring, over the finite
  adeles in the lattice basis, and the product of `GL` over the residue fields of the chosen places.
* `New.Filling.ratToInf`, `New.Filling.ratToFin`, `New.Filling.reduction`: the maps to the infinite
  places (rescaled to `New.Shape.G₁`), to the finite adeles, and reduction.
* `New.Filling.termsOver`, `New.Filling.amplitude`, `New.Filling.amplitudeSum`: the rational terms
  over a block `(c, s, c')`, made of two classes and an element of `ResidueGL`; the amplitude of a
  term; and the sum of the amplitudes over a set `T` of terms. Divided by `unipotentCovolume`, this
  sum is the contribution of `T` to the block. Integrals over the quotients of G_∞ by the groups
  `classUnipotent c` are written with the cutoffs `classCutoff c`.
* `New.Filling.Agrees`, `New.Filling.IsStable`, `New.Filling.termsOfLink`: the elements of
  `ResidueGL` that respect the unipotent character, the stable sets of terms, and the terms of
  nonzero discriminant with a given link.

Letters in the docstrings: 𝖴 = `New.Shape.Form.besselU` is the unipotent group,
𝖴⁰ = `New.Shape.Form.besselU0` is its subgroup fixing the frame, and H is `U(X₀)`. The group
`New.Shape.Form.besselS` is generated by 𝖴 and H. G_∞ is the product of copies of `New.Shape.G₁`
over the infinite places. K = `latticeStabilizer`, K(M) = `principalLevel`, h_c = `classRep c`,
Λ = `frameScaleProd`, and f_0, …, f_ϱ is the frame.

Notions from other files:
* `New.Shape`: the number ϱ, the index set κ of X₀ and one index k₀ in κ; k = |κ| and n = ϱ + 1.
* `New.BesselSystem`: for the real number b, two continuous functions W (`FullOrCut.full`) and W♭
  (`FullOrCut.cut`) from G₁ to ℂ^I, I a finite index set, that satisfy bounds in b and in a positive
  constant `deg`; they are Bessel functions of an irreducible representation of U(k) on ℂ^I.
* `New.frameDisc`: for Z of size ϱ+1 with leading minors D_l, the quantity |D_{ϱ+1}|² − N²|D_ϱ|²,
  where |x|² means x x̄.
-/

noncomputable section

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.Fin _root_.Matrix.Fin _root_.Complex _root_.Valued

namespace New

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

namespace Filling

export Core (numInfPlaces)

attribute [scoped simp] N_prime levelPrime_prime_and_ne

/-! ### Groups, classes and reduction -/

variable (side : FullOrCut)

/-! ### Scales at the infinite places, and constants -/

/-! ### The maps between the groups, and terms -/

/-! ### Boxes, Bessel kernels, dimensions and second moments -/

/-! ### The standing hypotheses -/

/-! ### Discreteness, cutoffs and amplitudes -/

/-! ### Scales, Gram matrices and the covolume -/

/-- The number `unipotentCovolume` is positive. It serves as the covolume of the groups
`classUnipotent c` in the unipotent group at the infinite places, and does not depend on the
class c. -/
lemma unipotentCovolume_pos : 0 < S.unipotentCovolume := by
  have h_M : 0 < S.M := by simp [Nat.Prime.pos]
  have h_N : 0 < S.N := S.N_prime.pos
  have h_discr : NumberField.discr E ≠ 0 := NumberField.discr_ne_zero E
  have h_Λ : 0 < S.frameScaleProd := S.frameScaleProd_pos
  have h_vol : volÔ E ≠ 0 := volÔ_ne_zero
  rw [unipotentCovolume]
  positivity

/-! ### The level as a unit, and conditions on reductions and on sets of terms -/

export IsAdmissible (one_le_abs_realM abs_realM_le N_le)

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IsHermitianUnit end GRHReadable.New.Floors.IsHermitianUnit
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group

The file works with filling data `S : New.Filling E 𝔰` and the unitary group `S.G` of the form
`T.splitGram`, where `T` is the middle Gram matrix, at rational points, finite adeles and
archimedean points. The middle space is X₀ ⊕ E z, with X₀ spanned by the basis vectors indexed by
`κ`. Write 𝖴 for the Bessel unipotent group `New.Shape.Form.besselU`. Write H for
`New.Shape.Form.besselH`, the unitary group U(X₀), acting only on the basis vectors indexed by `κ`.
Write `New.Shape.Form.besselS` for the group they generate. Write σ = `New.simpleRootSum` for the
sum of the entries just above the diagonal on the frame. The level is `S.M = p₀ p₁` with
`pᵢ = S.levelPrime i`, and `S.chosenPlaces i` are the chosen places of norm `pᵢ`. K(M) is
`S.principalLevel`. For a class c, h_c = `S.classRep c` is its representative in H. For classes c,
d, `S.translateByClassReps c d γ` is h_c⁻¹ γ h_d, and `S.termsOver c s d` is the set of rational γ
with `S.translateByClassReps c d γ` integral of reduction s.

## Main definitions and results

* `New.Filling.besselFn_adelicToInf_mul_eq_prod_wave_smul`, `New.Filling.besselFn_ratToInf_mul`: how
  the Bessel function `New.Filling.besselFn` transforms under left translation by `𝖴`.
* `New.exists_mem_besselU_eq_eichlerMap`: for a hermitian invertible form, if x is a combination of
  the frame vectors of index below a and v is orthogonal to these vectors, then the Eichler map
  along x and v, with ς = τ h(v, v), lies in the unipotent group `New.Shape.Form.besselU`; the lemma
  also computes its `New.simpleRootSum`.
* `New.besselU_dense`, `New.Filling.exists_besselU_approx`: strong approximation for 𝖴.
* `New.Filling.mem_reducedImage_besselU_iff_exists_termsOver`,
  `New.Filling.prod_wave_eq_star_unipotentChar`: the rational points of 𝖴 that are integral for a
  class map onto the reduction of the integral points of 𝖴(𝔸_f), and on them the character at
  infinity is the conjugate of the finite character at an integral point with the same reduction.
* `New.Filling.exists_besselS_mem_termsOver`: each reduction `s` of an integral element of
  `New.Shape.Form.besselS` is reached from each class c by a rational element of
  `New.Shape.Form.besselS`.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Filling.selfDualChar`: The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles.
* `New.Filling.IsAdmissible`: The standing hypotheses on the data: among them, `sourceLevel` is the
  preimage of K(M), `reduction` is onto, and some size inequalities hold.
* `S.GFin`: The finite adelic points of the unitary group in the lattice basis.
* `New.Filling.unipotentChar`: The value of the additive character `S.selfDualChar` at M⁻¹ σ(u),
  where σ(u) = `New.simpleRootSum u` sums the entries of u at the simple roots.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.FloorGroups` for sources.
-/

noncomputable section

/-!
## Bessel groups at rational, finite adelic and archimedean points

* `New.Filling.termsOver.mul`, `New.Filling.termsOver.inv`: the sets `New.Filling.termsOver` compose
  like a groupoid.
* `New.Filling.prod_wave_simpleRootSum_adelicToInf`, `New.Filling.prod_wave_simpleRootSum_ratToInf`:
  the character of `𝖴` at infinity in terms of the finite character.
-/

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.New.Floors _root_.GRHReadable.Finset _root_.Finset

-- `Type _`: the universe is `0` in the statements about `simpleRootSum`, arbitrary in the others.
variable {A : Type _} [CommRing A]
  {R : Subring A} {𝔰 : Shape} {T : Shape.Form 𝔰 A}

/-- The combination of the frame vectors e₁, …, e_ϱ, z with coefficients `x` has `e`-coordinates
`init x`, `z`-coordinate the last coefficient, and all other coordinates zero. -/
lemma frameImage_one_mulVec {x : Fin (𝔰.ϱ + 1) → A} :
    frameImage (R := A) (𝔰 := 𝔰) 1 *ᵥ x = init x ⊕ᵥ ((0 ⊕ᵥ fun _ : Unit ↦ x 𝔰.top) ⊕ᵥ 0) :=
  funext (by simp [init, mulVec_eq_sum, sum_univ_castSucc, Matrix.one_apply])

/-- The combination of the columns of `γ` at the frame indices with coefficients `x` is the image
under `γ` of the same combination of the frame vectors. -/
lemma frameImage_mulVec (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (x : Fin (𝔰.ϱ + 1) → A) :
    frameImage (R := A) (𝔰 := 𝔰) γ *ᵥ x = γ *ᵥ frameImage 1 *ᵥ x := by simp [← mul_inclMatrix]

variable [StarRing A]

/-- For an invertible hermitian matrix `J`, every row vector is `vᴴ J` for some `v`. -/
lemma exists_star_vecMul_eq (J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) [hJ : IsHermitianUnit J]
    (l : 𝔰.BesselIndex → A) : ∃ v : 𝔰.BesselIndex → A, star v ᵥ* J = l := by
  refine ⟨star (l ᵥ* ↑hJ.isUnit.unit⁻¹), ?_⟩
  -- `-coe_units_inv` keeps the inverse as a unit, so that it cancels `J`.
  simp [-coe_units_inv]

/-- Let `J = T.splitGram` be hermitian and invertible, and `h(y, y') = yᴴ J y'`, conjugate-linear in
`y`. Let `f j = frameImage 1 *ᵥ j` be the combination of the frame vectors e₁, …, e_ϱ, z with
coefficients `j`, and put `x = r • f j`. Suppose `j b = 0` for `b ≥ a`, and that `v` is orthogonal
to the frame vectors of index below `a`. Let `τ = TraceOne.element` be the chosen element with
`τ + τ̄ = 1`, and `ς = τ h(v, v)`. Then the Eichler map `eichlerMap J x v ς : y ↦ y + h(v, y) x -
h(x, y) (v + ς x)` is an element `u` of the unipotent group `besselU`. Its `simpleRootSum`, the sum
of the entries just above the diagonal on the frame, is `r h(v, f j')`, where `j' = cons 0 (init j)`
is `j` shifted by one place. -/
lemma exists_mem_besselU_eq_eichlerMap {v : 𝔰.BesselIndex → A} [hJ : IsHermitianUnit T.splitGram]
    [TraceOne A] (a : Fin (𝔰.ϱ + 1)) (j : Fin (𝔰.ϱ + 1) → A) (r : A) {m : 𝔰.BesselIndex → A}
    (hm : star v ᵥ* T.splitGram = m) (hj : ∀ b : Fin (𝔰.ϱ + 1), a ≤ b → j b = 0)
    (hm_low : ∀ b : Fin (𝔰.ϱ + 1), b < a → m (𝔰.besselFrame b) = 0) :
    ∃ u : T.G, u ∈ T.besselU ∧
      -- (a) the sum of the entries of `u` at the simple roots
      simpleRootSum u = r * m ∘ 𝔰.besselFrame ⬝ᵥ Fin.cons 0 (init j) ∧
      -- (b) `u` is the Eichler map
      u.val.val = eichlerMap T.splitGram (r • frameImage 1 *ᵥ j) v
          (TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v) := by
  -- The vector `x = r • frameImage 1 *ᵥ j` has only `e`-coordinates, as `hj` kills the one at `z`.
  -- So the form `h(x, ·)` reads only `e*`-coordinates, and vanishes at `x` and on the frame.
  set x : 𝔰.BesselIndex → A := r • frameImage 1 *ᵥ j
  set ς : A := TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v
  have hx : x = (fun b ↦ r * j b.castSucc) ⊕ᵥ 0 := by
    simp [x, frameImage_one_mulVec, funext_iff, init, hj _ (le_last a)]
  have hx_form : star x ᵥ* T.splitGram =
      (0 ⊕ᵥ (0 ⊕ᵥ fun b ↦ star (r * j b.castSucc)) : 𝔰.BesselIndex → A) := by
    simp [hx, funext_iff, splitGram, vecMul, dotProduct, Matrix.one_apply]
  -- `m (besselFrame c)` is the conjugate of the `e*_c`-coordinate of `v`. For `c ≤ b` either
  -- `a ≤ b`, and `j b = 0`, or `c < a`, and that coordinate is `0`.
  have h_low (b c : Fin 𝔰.ϱ) (hcb : c ≤ b) : j b.castSucc = 0 ∨ v (inr (inr c)) = 0 := by
    refine (le_or_gt a b.castSucc).imp (hj _) fun hb ↦ ?_
    simpa [← hm, splitGram, vecMul, dotProduct, Matrix.one_apply] using hm_low c.castSucc (by grind)
  have hxx : star x ⬝ᵥ T.splitGram *ᵥ x = 0 := by
    simp [hx, splitGram, mulVec, dotProduct]
  have hvx : star v ⬝ᵥ T.splitGram *ᵥ x = 0 := by
    have h_term (b : Fin 𝔰.ϱ) : star (v (inr (inr b))) * (r * j b.castSucc) = 0 := by
      obtain h | h := h_low b b le_rfl <;> simp [h]
    simp [hx, splitGram, mulVec, dotProduct, Matrix.one_apply, h_term]
  have hς : ς + star ς = star v ⬝ᵥ T.splitGram *ᵥ v := by
    simp [ς, star_dotProduct_mulVec_comm hJ.conjTranspose_eq, ← add_mul]
  obtain ⟨u, hu⟩ := exists_unitary_eq_eichlerMap hJ.conjTranspose_eq hxx hvx hς
  refine ⟨u, ?_, ?_, hu⟩
  · -- block by block, the entries on and below the diagonal are those of `1`, by `h_low`
    suffices h_below : ∀ p q : 𝔰.BesselIndex, BesselIndex.level q ≤ BesselIndex.level p →
        eichlerMap T.splitGram x v ς p q = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) p q by
      simpa [mem_besselU, hu] using h_below
    simp [eichlerMap, hx, vecMulVec, BesselIndex.level, splitGram, vecMul, dotProduct,
      Matrix.one_apply, sub_eq_zero]
    -- each product left contains `j b` and `v (e*_c)` with `c ≤ b`, so one factor is zero
    grind [star_zero]
  · have h_entry (b : Fin 𝔰.ϱ) : u.val (𝔰.besselFrame b.castSucc) (𝔰.besselFrame b.succ) =
        r * m (𝔰.besselFrame b.succ) * j b.castSucc := by
      rw [hu, eichlerMap, hx_form, hx, hm]
      -- `b.succ` is the index of `z` or of some `e_c`.
      cases hb : b.succ using lastCases <;> simp [vecMulVec, Matrix.one_apply] <;> grind
    simp only [simpleRootSum, h_entry]
    simp [dotProduct, sum_univ_succ, mul_sum, init, mul_assoc]

end New

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.exists_rat_approx_unipotentChar_eq`: approximation keeps the character
  `S.unipotentChar`.
-/

section UnipotentApproximation

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.TraceOne _root_.Fact _root_.GRHReadable.New.Floors.IsHermitianUnit _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.RingHom _root_.RingHom

namespace New.Filling

variable {𝔰 : Shape} {E : Type} [Field E] [CMType E] {S : Filling E 𝔰}

/-- Let `S` be admissible (`S.IsAdmissible`), `c` a class in `S.Classes` with representative `h_c`,
and `u` in `𝖴(𝔸_f)`. There is a rational `u₀ ∈ 𝖴` such that
`S.translateByClassReps c c u₀ = h_c⁻¹ u₀ h_c` lies in `u K(M)`, with `K(M) = S.principalLevel`.
Moreover `S.unipotentChar`, the character u ↦ ψ_f(−σ(u)/(Mϖ)), takes the same value at
`S.ratToFin u₀` and at `u`. -/
lemma exists_rat_approx_unipotentChar_eq [_hS : S.IsAdmissible] (c : S.Classes) {u : S.GFin}
    (hu : u ∈ besselU) :
    ∃ u₀ : S.G E, u₀ ∈ besselU ∧
      u⁻¹ * S.translateByClassReps c c u₀ ∈ S.principalLevel ∧
      S.unipotentChar (S.ratToFin u₀) = S.unipotentChar u := by
  -- Approximate `h_c u h_c⁻¹`, which is unipotent as `besselS` normalises `besselU`.
  have h_conj : S.classRep c * u * (S.classRep c)⁻¹ ∈ besselU :=
    (besselS_le_normalizer_besselU (classRep_mem_besselS c) u).1 hu
  obtain ⟨u₀, hu₀, h_approx⟩ := exists_besselU_approx h_conj (S.classRep c)
  have h_level : u⁻¹ * S.translateByClassReps c c u₀ ∈ S.principalLevel := by
    simpa [translateByClassReps, mul_assoc] using h_approx
  exact ⟨u₀, hu₀, h_level,
    unipotentChar_eq_of_mem_principalLevel hu (ratToFin_mem_besselU_iff.2 hu₀) c.out h_level⟩

end New.Filling

end UnipotentApproximation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Terms
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Near terms in the filling theorem: frames, cell ranks, nearness and integrality

The terms `γ` of the count in the filling theorem are rational elements of the unitary group.
The data are `S : New.Filling E 𝔰` for a shape `𝔰`, with the size hypotheses
`New.Filling.IsAdmissible`, which compare all constants with powers of the large parameter `b`.
For the frame `(e₁, …, e_ϱ, z)`, `New.frameImage γ` is the matrix of its image under `γ`, and
`S.frameProducts γ` is the Gram matrix of the frame against its image, with leading minors
`New.leadingMinor`. This file describes how the flags of the frame and of its image under `γ` meet,
defines the cell rank and nearness of `γ`, proves a norm identity for `S.termDisc γ`, bounds the
Gram entries of near terms by powers of `S.b`, and shows that the Gram entries of terms are
algebraic integers.

## Main definitions and results

* `New.Filling.CharsAgree`, `New.PairOccursAt`, `New.Filling.HasCellRank`: the terms that respect
  the unipotent character, the vectors common to the two flags of a term, and its cell rank.
* `New.Filling.IsNear`: `γ` is near if some boxed point `y` (`New.Filling.boxedPoints`) has `γ⁻¹ y`
  boxed.
* `New.Filling.norm_sq_middle_part_eq`, `New.Filling.map_termDisc_eq_norm`: a norm identity, which
  makes `S.termDisc γ` real and nonnegative at every infinite place. So `S.termDisc γ` is totally
  positive or zero (`New.Filling.termDisc_pos_or_eq_zero`).
* `New.Filling.IsNear.norm_frameProducts_le`, `New.Filling.IsNear.norm_map_leadingMinor_sq_le`: for
  a near term, the Gram entries and the leading minors are bounded by powers of the size parameter
  `S.b`.

Notions from other files:
* `New.Filling.G`: for a commutative ring R with involution, the unitary group over R of ϱ
  hyperbolic pairs and the middle Gram matrix diag(1, …, 1, −N) on X₀ ⊕ Ez, in the basis e₁, …, e_ϱ;
  x_i (i in κ), z; e*₁, …, e*_ϱ.
* `New.Filling.termDisc`: 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|², with D_l the leading minors of
  `New.Filling.frameProducts γ`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`: the Bessel unipotent group 𝖴 of isometries
  that are block upper unitriangular and trivial on the middle block, and its elements that fix each
  vector of the frame.
* `New.Filling.mainSecondMoment`, `New.Filling.identitySecondMoment`: the numbers
  sourceDim² / (besselDegree · mass), with the mass of the genus of the standard lattice, and
  sourceDim times the order of the reduced image of the Bessel subgroup `besselS`.
-/

noncomputable section

namespace New.Filling

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Complex _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G}
  {E : Type} [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c c' : S.Classes}
  {r : S.ResidueGL} {x y : Fin (𝔰.ϱ + 1) → E}

/-! ### Frames and the Bessel subgroup -/

/-- A unitary γ preserves the form on combinations of frame vectors: γf · y has the same product
with itself as f · y. -/
lemma form_frameImage_mulVec (γ : S.G E) (y : Fin (𝔰.ϱ + 1) → E) :
    star (frameImage γ.val.val *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage γ.val.val *ᵥ y =
      star (frameImage 1 *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage 1 *ᵥ y := by
  rw [frameImage_mulVec γ.val.val, U.form_mulVec_mulVec γ]

/-! ### Vectors shared by two frames and the norm identity -/

/-- If `f · x = γ f · y`, then the `z`-coefficients of `x` and `y` have the same norm. -/
lemma star_mul_last_eq_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    star (x 𝔰.top) * x 𝔰.top = star (y 𝔰.top) * y 𝔰.top := by
  -- `γ` is unitary, so `frameImage 1 *ᵥ x` and `frameImage 1 *ᵥ y` have the same norm
  have h_norm := form_frameImage_mulVec γ y
  rw [← hxy] at h_norm
  -- on the span of the frame only the `z`-coordinate contributes, with the factor `-N`
  have h_scaled :
      (S.N : E) * (star (x 𝔰.top) * x 𝔰.top) = S.N * (star (y 𝔰.top) * y 𝔰.top) := by
    simpa [↓frameImage_one_mulVec, middleGram, dotProduct, mulVec, splitGram, mul_left_comm,
      mul_assoc] using h_norm
  exact mul_left_cancel₀ (by simp [Nat.Prime.ne_zero]) h_scaled

/-- If `γ f · y = f · x`, then its products with the frame vanish except the one with `z`, which
is `-N` times the `z`-coefficient of `x`. -/
lemma frameProducts_mulVec_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-S.N * x 𝔰.top) := by
  -- the products of `γ f · y = f · x` with the frame are read off from the Gram matrix
  simp only [frameGram_eq_frameImage, ← mulVec_mulVec, ← hxy]
  simp [middleGram, splitGram, frameImage_one_mulVec, funext_iff, mulVec, dotProduct,
    Matrix.one_apply, forall_fin_succ', -mulVec_mulVec]

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then it has no
`e*`-part. -/
lemma frameImage_mulVec_eStar_eq_zero {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (a : Fin 𝔰.ϱ) :
    (frameImage γ.val.val *ᵥ y) (eStar a) = 0 := by
  -- the product with the isotropic vector `e_a` reads off the dual coordinate
  have h_row : (S.frameProducts γ *ᵥ y) a.castSucc = 0 := by simp [h_prod, castSucc_ne_last]
  rw [frameProducts, frameGram_eq_frameImage, ← mulVec_mulVec, ← mulVec_mulVec] at h_row
  generalize frameImage γ.val.val *ᵥ y = t at h_row
  simpa [splitGram, mulVec, dotProduct, Matrix.one_apply, apply_ite star] using h_row

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then `-N` times
its `z`-coordinate is `D`. -/
lemma neg_mul_frameImage_mulVec_z_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) :
    -(S.N * (frameImage γ.val.val *ᵥ y) 𝔰.z) = D := by
  -- the product with `z` reads off the `z`-coordinate, with the factor `-N`
  have h_row : (S.frameProducts γ *ᵥ y) 𝔰.top = D := by simp [h_prod]
  rw [frameProducts, frameGram_eq_frameImage, ← mulVec_mulVec, ← mulVec_mulVec] at h_row
  generalize frameImage γ.val.val *ᵥ y = t at h_row
  simpa [middleGram, splitGram, mulVec, dotProduct, Matrix.one_apply] using h_row

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then at each
infinite place `N` times the squared length of its `X₀`-part is `|D|² - N² |y_z|²`. -/
lemma mul_sum_norm_sq_frameImage_mulVec_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (v : InfinitePlace E) :
    S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 =
      ‖Φ v D‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 := by
  set t : 𝔰.BesselIndex → E := frameImage γ.val.val *ᵥ y
  have h_dual : ∀ a : Fin 𝔰.ϱ, t (eStar a) = 0 := frameImage_mulVec_eStar_eq_zero h_prod
  -- `γ` is unitary, so `t` has the same norm as `frameImage 1 *ᵥ y`. Write this out at the place
  -- `v`; the hyperbolic terms vanish by `h_dual`.
  have h_norm : ∑ i : 𝔰.κ, ‖Φ v (t (𝔰.indexX₀ i))‖ ^ 2 - S.N * ‖Φ v (t 𝔰.z)‖ ^ 2 =
      -(S.N * ‖Φ v (y 𝔰.top)‖ ^ 2) := by
    have h_unitary : star t ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ t =
        star (frameImage 1 *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage 1 *ᵥ y :=
      form_frameImage_mulVec γ y
    rw [frameImage_one_mulVec] at h_unitary
    simpa [middleGram, h_dual, ← ofReal_inj, conj_mul', mul_left_comm _ (S.N : ℂ), sub_eq_add_neg,
      dotProduct, mulVec, splitGram, Matrix.one_apply] using congrArg (Φ v) h_unitary
  have h_D : ‖Φ v D‖ = S.N * ‖Φ v (t 𝔰.z)‖ := by simp [← neg_mul_frameImage_mulVec_z_eq h_prod, t]
  rw [h_D]
  linear_combination (S.N : ℝ) * h_norm

/-- Let γ be any rational element of the unitary group, and let D_l be the leading minors of the
matrix `S.frameProducts γ` of products of the frame (e₁, …, e_ϱ, z) with its image under γ. At every
infinite place v the image of `S.termDisc γ` = |D_{ϱ+1}|² − N²|D_ϱ|², where |x|² means x x̄, equals
its absolute value: it is real and nonnegative. -/
lemma map_termDisc_eq_norm {γ : S.G E} (v : InfinitePlace E) :
    Φ v (S.termDisc γ) = ‖Φ v (S.termDisc γ)‖ := by
  -- Cramer's rule gives `y` with `S.frameProducts γ *ᵥ y = (0, …, 0, det (S.frameProducts γ))` and
  -- last coordinate the leading `ϱ × ϱ` minor; then the norm identity writes
  -- `Φ v (S.termDisc γ)` as `N` times a sum of squares.
  obtain ⟨y, hy, h_last⟩ : ∃ y : Fin (𝔰.ϱ + 1) → E,
      S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (S.frameProducts γ).det ∧
      y 𝔰.top = leadingMinor (S.frameProducts γ) 𝔰.top.castSucc :=
    exists_mulVec_eq_single_det (S.frameProducts γ)
  set q : ℝ := ‖Φ v (S.frameProducts γ).det‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 with hq
  have h_eq : S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 = q :=
    mul_sum_norm_sq_frameImage_mulVec_eq hy v
  have h_nonneg : 0 ≤ q := h_eq.le.trans' (by positivity)
  have h_disc : Φ v (S.termDisc γ) = (q : ℂ) := by
    simp [hq, h_last, mul_pow, frameDisc, mul_conj']
  exact eq_coe_norm_of_nonneg (by rwa [h_disc, zero_le_real])

/-- If `S.termDisc γ` is nonzero, then `γ` has cell rank `ϱ + 1` (`S.HasCellRank` at
`last (𝔰.ϱ + 1)`). First, `NormOnePairOccursFrom (ϱ + 1)` holds vacuously, since no frame index lies
beyond it. Second, the determinant of `S.frameProducts γ` is nonzero. -/
lemma hasCellRank_last (h_disc_ne : S.termDisc γ ≠ 0) : S.HasCellRank (last (𝔰.ϱ + 1)) γ := by
  have h_form : NormOnePairOccursFrom (last (𝔰.ϱ + 1)).val γ :=
    ⟨1, by simp, fun a ha ↦ absurd ha (by simp [a.is_le])⟩
  refine ⟨h_form, fun (h_det : (S.frameProducts γ).det = 0) ↦ ?_, by simp [h_disc_ne]⟩
  -- If `det (S.frameProducts γ) = 0`, then `S.termDisc γ = -N² |D_ϱ|²`, while
  -- `map_termDisc_eq_norm` makes it nonnegative at an infinite place; so it vanishes.
  let v₀ : InfinitePlace E := Classical.ofNonempty
  have h_eval : ‖Φ v₀ (S.termDisc γ)‖ =
      -(S.N * ‖Φ v₀ (leadingMinor (S.frameProducts γ) 𝔰.top.castSucc)‖) ^ 2 := by
    rw [← ofReal_inj, ← map_termDisc_eq_norm]
    simp [frameDisc, h_det, mul_pow, mul_conj']
  have h_zero : ‖Φ v₀ (S.termDisc γ)‖ = 0 := by nlinarith [norm_nonneg (Φ v₀ (S.termDisc γ))]
  exact h_disc_ne (by simpa using h_zero)

/-- Either `S.termDisc γ` is totally positive, and then the matrix of products of the two frames
has a nonzero determinant, or `S.termDisc γ` vanishes. -/
theorem termDisc_pos_or_eq_zero (γ : S.G E) :
    ((∀ v : InfinitePlace E, 0 < Φ v (S.termDisc γ)) ∧ (S.frameProducts γ).det ≠ 0) ∨
      S.termDisc γ = 0 := by
  refine or_iff_not_imp_right.2 fun h_ne ↦
    ⟨fun v ↦ ?_, (hasCellRank_last h_ne).leadingMinor_ne_zero⟩
  rw [map_termDisc_eq_norm, zero_lt_real, norm_pos_iff]
  exact (map_ne_zero (Φ v)).2 h_ne

/-! ### Passing to the infinite and the finite places; the Bessel group; sizes of constants -/

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Link
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Links of isometries, the link isometry Υ_γ, and invariance under `besselU`

Let `γ` be an isometry of the form `T.splitGram`, which is made of `ϱ` hyperbolic planes and a
middle space with Gram matrix `T`. Let `A` be the span of the first `ϱ` basis vectors, and let
`New.frameImage γ` be the image of the frame `(e₁, …, e_ϱ, z)`. The link of `γ` is the set of pairs
of middle coordinates of `t` and `γ⁻¹ t`, for `t` orthogonal to `A` and `γ A`.

A filling `S` over a CM field `E` provides a prime `N = S.N`. Its middle space is `X₀ ⊥ E z_N`,
where `X₀` has an orthonormal basis indexed by `𝔰.κ` and `z = z_N` has the norm `-N`. The positive
space `X₀ ⊥ E z⁺` has the same coordinates, and `z⁺` has the norm `N`. After an exchange of the
`z_N`-coordinates of the two members of each pair (`linkSource`, `linkTarget`), the link is the
graph of an isometry `Υ_γ` (`linkIsometry`) of the positive space. The quantity `termDisc γ`
vanishes if and only if the spans of the frame and of its image under `γ` share a nonzero vector.

## Main definitions and results

* `New.Filling.link_inv_mul_mul_of_mem_besselU`,
  `New.Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU`: the link and `New.frameDisc` are
  unchanged under `γ ↦ u⁻¹ γ u'` with `u`, `u'` in `besselU`.
* `New.NormOnePairOccursFrom.besselU_mul`, `New.NormOnePairOccursFrom.inv`: the norm-one pair
  condition is preserved by left multiplication by `besselU` and by inversion. With the invariance
  of the minors and of `termDisc`, this makes the cells stable (`New.Filling.isStable_hasCellRank`).
* `New.Filling.frameDisc_weylElem_mul`, `New.Filling.link_weylElem_mul_eq_iff`: values on the big
  cell, at `weylElem 𝔰.ϱ p * σ` with `σ` an isometry of the middle space. There the link determines
  `σ`.
* `New.Filling.linkIsometry`, `New.Filling.mem_link_iff_linkIsometry`: the isometry `Υ_γ`, and the
  link as its graph.
* `New.Filling.linkIsometry_frameImage_mulVec`, `New.Filling.mul_dotProduct_comp_indexX₀_eq_sub`:
  the link on combinations of the second frame, and the norm identity that follows.
* `New.Filling.termDisc_eq_zero_iff`: the criterion for the vanishing of `termDisc γ`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix of `ϱ` hyperbolic planes and a middle space with Gram
  matrix `T`. The basis is `e₁, …, e_ϱ`, the middle vectors, `e*₁, …, e*_ϱ` (indices `New.eStar`).
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for this basis.
* `New.Shape.Form.frameGram`: the `(ϱ + 1) × (ϱ + 1)` matrix of the products `h(f_j, γ f_l)` of the
  frame `f` with its image under `γ`, where `h` is the form `T.splitGram`.
* `New.Filling`: arithmetic data over a CM field `E`, among them the prime `S.N`. The matrix
  `S.ratMiddle E` is the Gram matrix of `X₀ ⊥ E z_N`, `S.ratGram` is its `splitGram`, `S.G E` is the
  group of isometries of `S.ratGram`, and `S.frameProducts γ` is the frame Gram matrix of `γ`.
* `New.frameDisc`: for a matrix of size `ϱ + 1` with leading minors `D_l`, the quantity
  `|D_{ϱ+1}|² - N² |D_ϱ|²`. Its value at `S.N` and the frame Gram matrix of `γ` is
  `New.Filling.termDisc γ`.
* `New.NormOnePairOccursFrom j γ`, the condition that a norm-one pair occurs from `j`: there is a
  `c` with `c c̄ = 1` such that, for every frame index `a ≥ j` (counted from `0`), the flags of `f`
  and `γ f` share a vector with leading coefficients `c` and `1` at `a`.
-/

noncomputable section

/-!
## Invariance of links and cells under the unipotent group

A vector `t` is orthogonal to `A` and `γ A` iff the coordinates at the `e*_a` of `t` and `γ⁻¹ t`
vanish. This describes the link in coordinates and gives its invariance under `besselU`.
-/

section StableCells
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

variable {F : Type*} [CommRing F] [StarRing F] {𝔰 : Shape} {T : Shape.Form 𝔰 F}

/-- Let `f = (e₁, …, e_ϱ, z)` be the frame. The condition `NormOnePairOccursFrom j γ` says that, for
some `c` with `c c̄ = 1` and every index `a ≥ j`, there are combinations of `f` and of `γ f` that
are equal, have no coefficients above `a`, and have the coefficients `c` and `1` at `a`. If it holds
for `γ`, then it holds for `γ⁻¹`. -/
lemma NormOnePairOccursFrom.inv {j : ℕ} {γ : T.G} (h_occurs : NormOnePairOccursFrom j γ) :
    NormOnePairOccursFrom j γ⁻¹ := by
  -- Apply `γ⁻¹` to the shared vector, exchange the two sides and scale by `star c = c⁻¹`.
  obtain ⟨c, hc, h_shared⟩ := h_occurs
  refine ⟨star c, by simpa [mul_comm] using hc, fun a ha ↦ ?_⟩
  obtain ⟨x, y, hxy, hx_lead, hy_lead, h_above⟩ := h_shared a ha
  have hyx : frameImage 1 *ᵥ y = frameImage γ⁻¹.val.val *ᵥ x := by
    simp [frameImage_mulVec γ.val.val⁻¹, hxy, frameImage_mulVec γ.val.val]
  refine ⟨star c • y, star c • x, ?_, by simp [hy_lead], ?_, fun b hb ↦ by simp [h_above b hb]⟩
  · rw [mulVec_smul, mulVec_smul, hyx]
  · simp [hx_lead, mul_comm, hc]

/-- Let `f = frameImage 1` be the frame `(e₁, …, e_ϱ, z)`, and let `frameImage γ` be its image
`γ f`. Suppose `PairOccursAt γ c 1 a` holds for each index `a ≥ j`: some combination of `f` equals
some combination of `γ f`, with no coefficients above `a` and with coefficients `c` and `1` at `a`.
Then for every `y` there are `x` and `y'` with `frameImage 1 *ᵥ x = frameImage γ *ᵥ y'` and
`y' a = y a` for all `a ≥ j`. -/
lemma Filling.exists_frameImage_eq_of_pairOccursAt {γ : T.G} {j : Fin (𝔰.ϱ + 2)} {c : F}
    (h_shared : ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → PairOccursAt γ c 1 a) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' := by
  -- Descending induction on `j`: the coefficients `Y` of a vector shared at `j` are `1` at `j` and
  -- `0` above, so a multiple of them corrects the entry at `j` and leaves the later ones alone.
  induction j using reverseInduction with
  | last => exact ⟨0, 0, fun a ha ↦ absurd a.is_lt (not_lt.2 ha), by simp⟩
  | cast j ih =>
    obtain ⟨x, z, hzy, hxz⟩ : ∃ x z : Fin (𝔰.ϱ + 1) → F,
        (∀ a : Fin (𝔰.ϱ + 1), j.succ.val ≤ a.val → z a = y a) ∧
        frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ z :=
      ih fun a ha ↦ h_shared a (le_of_lt ha)
    obtain ⟨X, Y, hXY, -, hY_one, h_above⟩ : ∃ X Y : Fin (𝔰.ϱ + 1) → F,
        frameImage 1 *ᵥ X = frameImage γ.val.val *ᵥ Y ∧ X j = c ∧ Y j = 1 ∧
          ∀ b > j, X b = 0 ∧ Y b = 0 := h_shared j le_rfl
    refine ⟨x + (y - z) j • X, z + (y - z) j • Y, fun a ha ↦ ?_, ?_⟩
    · obtain rfl | hlt : j = a ∨ j < a := eq_or_lt_of_le ha
      · simp [hY_one]
      · simp [h_above a hlt, hzy a hlt]
    · simp [mulVec_add, mulVec_smul, hxz, hXY]

/-- Let `γ` satisfy the norm-one pair condition from some `j ≤ ϱ + 1` (for some `c` of norm `1`, the
flags of the frame `f = (e₁, …, e_ϱ, z)` and of `γ f` share a vector with leading coefficients `c`
and `1` at each index `a ≥ j`). Then for every `y` the spans of `f` and `γ f` share a vector whose
coefficients `y'` in `γ f` agree with `y` at the indices `a ≥ j`. -/
lemma Filling.exists_frameImage_eq_of_normOnePairOccursFrom {γ : T.G} {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j γ) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' :=
  let ⟨_, _, h_shared⟩ := h_occurs
  exists_frameImage_eq_of_pairOccursAt h_shared y

/-- Let `f = (e₁, …, e_ϱ, z)` be the frame. The norm-one pair condition from `j` says that there is
one `c` with `c c̄ = 1` such that, for every index `a ≥ j`, some combination of `f` equals some
combination of `γ f`, both with no coefficients above `a` and with the coefficients `c` and `1` at
`a`. If it holds for `γ` and `u` is in `besselU`, the group of the isometries that are block upper
unitriangular for the basis `e₁, …, e_ϱ`, middle vectors, `e*₁, …, e*_ϱ`, then it holds for
`u γ`. -/
lemma NormOnePairOccursFrom.besselU_mul {j : ℕ} {γ u : T.G} (hu : u ∈ besselU)
    (h_occurs : NormOnePairOccursFrom j γ) :
    NormOnePairOccursFrom j (u * γ) := by
  -- `u` acts on the span of the frame by the unitriangular matrix `frameMatrix u`.
  obtain ⟨c, hc, h_shared⟩ := h_occurs
  refine ⟨c, hc, fun a ha ↦ ?_⟩
  obtain ⟨x, y, hxy, hx_lead, hy_lead, h_above⟩ : ∃ x y : Fin (𝔰.ϱ + 1) → F,
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y ∧ x a = c ∧ y a = 1 ∧
        ∀ b > a, x b = 0 ∧ y b = 0 := h_shared a ha
  -- `x` vanishes above `a`, so `frameMatrix u *ᵥ x` has the same entries as `x` at `a` and above.
  have h_entry (b : Fin (𝔰.ϱ + 1)) (hb : a ≤ b) : (frameMatrix u *ᵥ x) b = x b := by
    have h_off (i : Fin (𝔰.ϱ + 1)) (hi : i ≠ b) : frameMatrix u b i * x i = 0 := by
      obtain h_lt | h_gt := lt_or_gt_of_ne hi
      · simp [frameMatrix_unitriangular hu b i h_lt.le, hi.symm]
      · simp [h_above i (hb.trans_lt h_gt)]
    simp [mulVec_apply_eq_sum, sum_eq_single b h_off, frameMatrix_unitriangular hu b b le_rfl]
  refine ⟨frameMatrix u *ᵥ x, y, ?_, (h_entry a le_rfl).trans hx_lead, hy_lead,
    fun b hb ↦ by simpa only [h_entry b hb.le] using h_above b hb⟩
  calc frameImage 1 *ᵥ frameMatrix u *ᵥ x
    _ = u.val.val *ᵥ frameImage 1 *ᵥ x := by
      simp [← submatrix_mul_besselFrame, frameImage_mulVec u.val.val, hu]
    _ = u.val.val *ᵥ frameImage γ.val.val *ᵥ y := by rw [hxy]
    _ = frameImage (u * γ).val.val *ᵥ y := by
      simp [frameImage_mulVec γ.val.val, frameImage_mulVec (u.val.val * _), Matrix.mul_assoc]

/-- For `u` and `u'` in the unipotent group `besselU`, the quantity `New.frameDisc N`, that is
`|D_{ϱ+1}|² - N² |D_ϱ|²` in the leading minors `D_l`, of the frame Gram matrix is the same for
`u⁻¹ γ u'` as for `γ`. -/
lemma Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU {F : Type} [CommRing F] [StarRing F]
    {T : 𝔰.Form F} {γ u u' : T.G} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (N : F) :
    frameDisc N (T.frameGram (u⁻¹ * γ * u').val) = frameDisc N (T.frameGram γ) := by
  -- The determinant is the last of the leading minors.
  have h_det : det (T.frameGram (u⁻¹ * γ * u').val) = det (T.frameGram γ) :=
    leadingMinor_frameGram_besselU_mul hu hu' ⊤
  simp only [frameDisc, h_det, leadingMinor_frameGram_besselU_mul hu hu']

/-- Let `D_l` be the leading minors of the frame Gram matrix `S.frameProducts γ`, the matrix of the
products `h(f_b, γ f_l)` of the frame `f = (e₁, …, e_ϱ, z_N)` with its image under `γ`, so that
`S.termDisc γ = |D_{ϱ+1}|² - N² |D_ϱ|²`. The cell of rank `j` consists of the `γ` in `S.G E` such
that: for some `c` with `c c̄ = 1` and every index `a ≥ j`, a combination of `f` equals one of
`γ f`, both with no coefficients above `a` and with `c`, `1` at `a`; `D_j ≠ 0`; and
`S.termDisc γ ≠ 0` exactly if `j = ϱ + 1`. This cell is stable: for `u`, `u'` in the unipotent group
`besselU`, it contains `u⁻¹ γ u'` if and only if it contains `γ`. -/
lemma Filling.isStable_hasCellRank {E : Type} [Field E] [CMType E] {S : Filling E 𝔰}
    (j : Fin (𝔰.ϱ + 1 + 1)) : S.IsStable {γ : S.G E | S.HasCellRank j γ} := by
  intro u hu u' hu' γ
  -- The norm-one pair condition survives inversion and left multiplication by `besselU`, hence also
  -- right multiplication; the minors and `termDisc` do not change.
  have h_occurs : NormOnePairOccursFrom j.val (u⁻¹ * γ * u') ↔ NormOnePairOccursFrom j.val γ :=
    ⟨fun h ↦ by simpa [mul_assoc] using ((h.besselU_mul hu).inv.besselU_mul hu').inv, fun h ↦ by
      simpa [mul_assoc] using ((h.besselU_mul (inv_mem hu)).inv.besselU_mul (inv_mem hu')).inv⟩
  have h_minor : leadingMinor (S.frameProducts (u⁻¹ * γ * u')) j =
      leadingMinor (S.frameProducts γ) j := leadingMinor_frameGram_besselU_mul hu hu' j
  have h_disc : S.termDisc (u⁻¹ * γ * u') = S.termDisc γ :=
    frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu' _
  simp only [Set.mem_ofPred_eq, hasCellRank_iff, h_occurs, h_minor, h_disc]

/-! ### The big cell -/

end New

end StableCells

/-!
## The link as an isometry

The middle form is that of `X₀ ⊥ E z_N`, where `z_N` has the norm `-N`.

A vector `y` orthogonal to `A` and `γ A` gives two classes in `A^⊥ / A = X₀ ⊥ E z_N`, those of `y`
and of `γ⁻¹ y`.
-/

section LinkIsometry

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-! ### The rank of the link and the link isometry -/

/-- The classes in `X₀ ⊥ E z_N` of `y` and `γ⁻¹ y`, for `y` orthogonal to `A` and `γ A`, form a
pair in the link of `γ`. -/
lemma linkMatrix_mulVec_mem_link {γ : S.G E} {y : 𝔰.BesselIndex → E} (hy : y ∈ isotropicPerp γ) :
    linkMatrix γ *ᵥ y ∈ link γ := ⟨y, hy, rfl⟩

/-- The map `linkSource` sends the pair `linkMatrix γ *ᵥ y` of middle blocks of `y` and `γ⁻¹ y` to
`y₀ + λ z⁺`, where `y₀` are the coordinates of `y` in `X₀` (indices `𝔰.indexX₀`) and `λ` is the
coordinate of `γ⁻¹ y` at `z_N` (index `𝔰.z`). -/
lemma linkSource_linkMatrix_mulVec {γ : S.G E} (y : 𝔰.BesselIndex → E) :
    linkSource E 𝔰 (linkMatrix γ *ᵥ y) =
      (y ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ (γ⁻¹.val.val *ᵥ y) 𝔰.z := by
  rw [linkMatrix_mulVec]
  ext (i | i) <;> rfl

/-- The map `linkTarget` sends the pair `linkMatrix γ *ᵥ y` of middle blocks of `y` and `γ⁻¹ y` to
`y₀' + λ' z⁺`, where `y₀'` are the coordinates of `γ⁻¹ y` in `X₀` (indices `𝔰.indexX₀`) and `λ'`
is the coordinate of `y` at `z_N` (index `𝔰.z`). -/
lemma linkTarget_linkMatrix_mulVec {γ : S.G E} (y : 𝔰.BesselIndex → E) :
    linkTarget E 𝔰 (linkMatrix γ *ᵥ y) =
      ((γ⁻¹.val.val *ᵥ y) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ y 𝔰.z := by
  rw [linkMatrix_mulVec]
  ext (i | i) <;> rfl

lemma linkSourceEquiv_apply (γ : S.G E) (p : link γ) : linkSourceEquiv γ p = linkSource E 𝔰 p :=
  rfl

lemma linkTargetEquiv_apply (γ : S.G E) (p : link γ) : linkTargetEquiv γ p = linkTarget E 𝔰 p :=
  rfl

/-- For `p = (y₀ + λ' z_N, y₀' + λ z_N)` in the link of `γ`, the isometry `Υ_γ` sends
`linkSource p = y₀ + λ z⁺` to `linkTarget p = y₀' + λ' z⁺`. -/
lemma linkIsometry_linkSource {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) : linkIsometry γ (linkSource E 𝔰 p) = linkTarget E 𝔰 p := by
  rw [← linkSourceEquiv_apply γ ⟨p, hp⟩, ← linkTargetEquiv_apply γ ⟨p, hp⟩, linkIsometry,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- The map `linkSource` sends the link of `γ` onto `X₀ ⊥ E z⁺`. -/
lemma exists_mem_link_linkSource_eq (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    ∃ p ∈ link γ, linkSource E 𝔰 p = a := by
  obtain ⟨p, hpa⟩ := (linkSourceEquiv γ).surjective a
  exact ⟨p, p.property, (linkSourceEquiv_apply γ p).symm.trans hpa⟩

/-- The map `Υ_γ = linkIsometry γ` preserves the form of the positive space `X₀ ⊥ E z⁺`, whose Gram
matrix is `S.positiveGram`. -/
theorem dotProduct_positiveGram_mulVec_linkIsometry (γ : S.G E) (a b : 𝔰.MiddleIndex → E) :
    star (linkIsometry γ a) ⬝ᵥ S.positiveGram *ᵥ linkIsometry γ b =
      star a ⬝ᵥ S.positiveGram *ᵥ b := by
  obtain ⟨p, hp, rfl⟩ := exists_mem_link_linkSource_eq γ a
  obtain ⟨q, hq, rfl⟩ := exists_mem_link_linkSource_eq γ b
  rw [linkIsometry_linkSource hp, linkIsometry_linkSource hq,
    form_linkSource_eq_form_linkTarget hp hq]

/-! ### The link on the second frame, and the vanishing of `termDisc` -/

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`, and let `γ` lie in
`S.G E`. The columns of `frameImage γ` are the images under `γ` of the frame
`f = (e_1, …, e_ϱ, z_N)`. Let their combination `y = γ f · c` have the products `(0, …, 0, c')` with
`f`. Let `y₀` be the `X₀`-part of `y` and `c_z = c 𝔰.top` the last coefficient. Then
`linkIsometry γ`, the isometry of `X₀ ⊥ E z⁺` read off from the link of `γ`, where `z⁺` has the norm
`N`, sends `y₀ + c_z z⁺` to `-(c' / N) z⁺`. -/
theorem linkIsometry_frameImage_mulVec {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    linkIsometry γ (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) =
      (0 : 𝔰.κ → E) ⊕ᵥ fun _ : Unit ↦ -(c' / S.N) := by
  -- The classes of `y` and `γ⁻¹ y = f · c` are `y₀ - (c' / N) z_N` and `c_z z_N`.
  set y : 𝔰.BesselIndex → E := frameImage γ *ᵥ c with hy
  have h_coord : y 𝔰.z = -(c' / S.N) := by
    simp [← neg_mul_frameImage_mulVec_z_eq h_products, hy, neg_div, S.N_prime.ne_zero]
  have h_inv : γ⁻¹.val.val *ᵥ y = init c ⊕ᵥ ((0 ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) ⊕ᵥ 0) := by
    simp [← frameImage_one_mulVec, hy, frameImage_mulVec γ.val.val]
  have h_perp : y ∈ isotropicPerp γ := mem_isotropicPerp.2
    ⟨frameImage_mulVec_eStar_eq_zero h_products, fun a ↦ congrFun h_inv (eStar a)⟩
  have h_image := linkIsometry_linkSource (linkMatrix_mulVec_mem_link h_perp)
  rwa [linkSource_linkMatrix_mulVec, linkTarget_linkMatrix_mulVec, h_inv, h_coord] at h_image

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`, and let `γ ∈ S.G E`. Let
`y = frameImage γ *ᵥ c` be a combination of the image `γ f` of the frame `f = (e_1, …, e_ϱ, z)`
whose products with `f`, the vector `S.frameProducts γ *ᵥ c`, are `(0, …, 0, c')`. Let
`y₀ = y ∘ 𝔰.indexX₀` be the part of `y` in the definite summand `X₀`, and `c_z = c 𝔰.top` the
coefficient at `z`. Then `N ⟨y₀, y₀⟩ = c' c̄' - N² c_z c̄_z`. -/
theorem mul_dotProduct_comp_indexX₀_eq_sub {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    S.N * (star ((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⬝ᵥ (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) =
      c' * star c' - S.N ^ 2 * (c 𝔰.top * star (c 𝔰.top)) := by
  set y₀ : 𝔰.κ → E := (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀
  have hN : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  have h_norm : S.N * (star (c' / S.N) * (c' / S.N)) =
      star y₀ ⬝ᵥ y₀ + S.N * (star (c 𝔰.top) * c 𝔰.top) := by
    let a : 𝔰.MiddleIndex → E := y₀ ⊕ᵥ fun _ : Unit ↦ c 𝔰.top
    have h_form : star (linkIsometry γ a) ⬝ᵥ S.positiveGram *ᵥ linkIsometry γ a =
        star a ⬝ᵥ S.positiveGram *ᵥ a := dotProduct_positiveGram_mulVec_linkIsometry γ a a
    rw [linkIsometry_frameImage_mulVec h_products, dotProduct_positiveGram_mulVec_eq_sum_add,
      dotProduct_positiveGram_mulVec_eq_sum_add] at h_form
    simpa [a, dotProduct] using h_form
  rw [star_div₀, star_natCast] at h_norm
  field_simp at h_norm
  linear_combination -h_norm

/-- Let `f = (e_1, …, e_ϱ, z)` be the frame and let `y = γ f · c` have the products
`S.frameProducts γ *ᵥ c = (0, …, 0, c')` with `f`. Then `y` is a combination of `f` if and only if
its `X₀`-part vanishes. -/
lemma exists_frameImage_eq_iff {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    (∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ *ᵥ c) ↔
      (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀ = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    simp [← hx, ↓frameImage_one_mulVec, funext_iff]
  · intro h_zero
    refine ⟨(frameImage γ *ᵥ c) ∘ 𝔰.besselFrame, ?_⟩
    have h_middle (i : 𝔰.κ) : (frameImage γ *ᵥ c) (𝔰.indexX₀ i) = 0 := congrFun h_zero i
    simp [↓frameImage_one_mulVec, init, frameImage_mulVec_eStar_eq_zero h_products, h_middle,
      funext_iff]

/-- Let `f = (e_1, …, e_ϱ, z)` be the frame. If `y = frameImage γ *ᵥ c` is orthogonal to the whole
frame `f`, that is `S.frameProducts γ *ᵥ c = 0`, then `y` equals `frameImage 1 *ᵥ x` for some `x`,
so it is a combination of `f`. -/
lemma exists_frameImage_eq_of_frameProducts_mulVec_eq_zero {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E}
    (h_ker : S.frameProducts γ *ᵥ c = 0) :
    ∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ *ᵥ c := by
  have h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top 0 := by rw [h_ker, Pi.single_zero]
  -- The link isometry sends `y₀ + c_z z⁺` to `0`, so this vector and its `X₀`-part `y₀` vanish.
  have h_zero : (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) = 0 :=
    (linkIsometry γ).map_eq_zero_iff.1
      (by simp [linkIsometry_frameImage_mulVec h_products, funext_iff])
  exact (exists_frameImage_eq_iff h_products).2 (funext fun i ↦ congrFun h_zero (inl i))

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`. Let `f = frameImage 1` be
the frame `(e_1, …, e_ϱ, z)`, and let `frameImage γ` be its image `γ f`. Let `δ` be the determinant
of the matrix of products of `f` with `γ f`, and `δ'` its leading minor of size `ϱ`. Then
`S.termDisc γ = |δ|² - N² |δ'|²` vanishes if and only if there are coefficient vectors `x` and
`y ≠ 0` with `frameImage 1 *ᵥ x = frameImage γ *ᵥ y`. -/
lemma termDisc_eq_zero_iff_exists {γ : S.G E} :
    S.termDisc γ = 0 ↔
      ∃ x y : Fin (𝔰.ϱ + 1) → E, y ≠ 0 ∧ frameImage 1 *ᵥ x = frameImage γ *ᵥ y := by
  by_cases h_det : (S.frameProducts γ).det = 0
  · -- Here `termDisc γ = 0`, and a nonzero vector of the kernel is shared.
    obtain ⟨y, hy, h_ker⟩ := exists_mulVec_eq_zero_iff.2 h_det
    obtain ⟨x, hxy⟩ := exists_frameImage_eq_of_frameProducts_mulVec_eq_zero h_ker
    exact iff_of_true ((termDisc_pos_or_eq_zero γ).resolve_left fun h ↦ h.2 h_det) ⟨x, y, hy, hxy⟩
  -- The last column `c` of the adjugate has the products `(0, …, 0, δ)` and the last entry `δ'`,
  -- so `termDisc γ` is `N ⟨y₀, y₀⟩` for the `X₀`-part `y₀` of `γ f · c`.
  obtain ⟨c, h_products, hc_top⟩ := exists_mulVec_eq_single_det (S.frameProducts γ)
  have h_disc : S.termDisc γ = 0 ↔ (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀ = 0 := by
    rw [termDisc, frameDisc, ← hc_top, ← mul_dotProduct_comp_indexX₀_eq_sub h_products,
      mul_eq_zero_iff_left (Nat.cast_ne_zero.2 S.N_prime.ne_zero)]
    refine ⟨fun h_norm ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, dotProduct_zero]⟩
    -- The space `X₀` is positive.
    have h_zero : (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ 0 : 𝔰.MiddleIndex → E) = 0 := by
      refine eq_zero_of_positiveGram_form_eq_zero (S := S) ?_
      rw [dotProduct_positiveGram_mulVec_eq_sum_add]
      simpa [dotProduct] using h_norm
    exact congrFun h_zero (inl i)
  rw [h_disc]
  constructor
  · intro h_zero
    obtain ⟨x, hx⟩ := (exists_frameImage_eq_iff h_products).2 h_zero
    exact ⟨x, c, fun h ↦ h_det (by simpa [h, eq_comm] using h_products), hx⟩
  · -- The coefficients `y` of a shared vector are a multiple of `c`.
    rintro ⟨x, y, hy, hxy⟩
    have h_products' := frameProducts_mulVec_of_frameImage_eq hxy
    let t : E := -S.N * x 𝔰.top / (S.frameProducts γ).det
    have h_multiple : y = t • c := by
      apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (Ne.isUnit h_det))
      rw [h_products', mulVec_smul, h_products, ← Pi.single_smul, smul_eq_mul,
        div_mul_cancel₀ _ h_det]
    have h_zero : (frameImage γ *ᵥ y) ∘ 𝔰.indexX₀ = 0 :=
      (exists_frameImage_eq_iff h_products').1 ⟨x, hxy⟩
    rwa [h_multiple, mulVec_smul, Pi.smul_comp,
      smul_eq_zero_iff_right fun ht ↦ hy (by rw [h_multiple, ht, zero_smul])] at h_zero

/-- The vectors `γ e_1, …, γ e_ϱ, γ z`, the columns of `frameImage γ`, are linearly independent. -/
lemma frameImage_mulVec_eq_zero_iff {γ : S.G E} {y : Fin (𝔰.ϱ + 1) → E} :
    frameImage (𝔰 := 𝔰) γ *ᵥ y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
  have h_one : frameImage 1 *ᵥ y = 0 :=
    mulVec_injective_of_isUnit γ.val.isUnit (by rw [← frameImage_mulVec, h, mulVec_zero])
  -- The columns of `frameImage 1` are distinct standard basis vectors.
  exact funext fun a ↦ by simpa [mulVec, dotProduct, Matrix.one_apply,
    besselFrame_injective.eq_iff] using congrFun h_one (𝔰.besselFrame a)

end Filling

end New

end LinkIsometry

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.BorderedDeterminant
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Links, lifts and gauges of a term

The data are `S : New.Filling`, and terms are rational elements `γ` of the unitary group
`New.Filling.G`. The frame is `f = (e₁, …, e_ϱ, z)`, `A` is the span of the `e_a` and `X₀` that of
the `x_i`. `S.frameProducts γ` is the matrix of products of `f` with `γ f`, and `S.HasCellRank j γ`
says that `γ` has cell rank `j`. `New.Filling.minorNorm j γ` is the absolute norm of the leading
`j × j` minor of `S.frameProducts γ`, scaled by a power of `N` when `j = ϱ + 1`.

## Main definitions and results

* `New.Filling.gram_linkForm_eq_zero_of_le_link`: the link is isotropic for `S.linkForm`.
* `New.Filling.linkMetric` is a totally positive form (`New.Filling.linkMetric_posDef`), and
  `New.Filling.linkDiscSq` is the squared discriminant of a lattice for it.
* `New.Filling.HasIntegralLifts`: the predicate that the columns of an adelic matrix are images
  under `New.linkMatrix γ` of vectors of `h_c Λ₀` that are adelic combinations of rational vectors
  orthogonal to `A` and `γ A`.
* `New.Filling.paddedLeading`: the first `j` rows of a matrix, completed by rows of `1`; its
  determinant is the leading minor of order `j` (`New.Filling.det_paddedLeading`). For the matrix
  `S.frameProducts γ` its inverse gives the vectors that `f` and `γ f` share
  (`New.Filling.HasCellRank.exists_shared_frame_vector`).
* `New.Filling.latticeDisc`, `New.Filling.isotropicRowsIndex`, `New.Filling.torsionIndex`: a
  discriminant and two lattice indices. `New.submoduleIndex M M'` is the index of `M ⊓ M'` in `M'`,
  `New.colLattice` a column span.
* `New.Filling.subframeMinor`: the minor `δ_*(γ)`, nonzero for a term with a cell rank
  (`New.Filling.HasCellRank.subframeMinor_ne_zero`).
* `New.Filling.minorGauge`, `New.Filling.maxGauge`: the gauges of a term.
  `New.Filling.IsNearRepresentative` marks the kept terms, and `New.Filling.IsNearTermAt` selects
  the terms that are counted.

Notions from other files:
* `New.link`: the pairs of middle coordinates of `t` and `γ⁻¹ t`, for `t` orthogonal to `A` and
  `γ A`; `New.linkMatrix γ` is the matrix of the map that sends `t` to this pair.
* `New.framePair γ`: the matrix `(f | γ f)` of the two frames; `New.isotropicFramePair γ` is its
  part `(A | γ A)`.
* `New.Filling.Classes`: the classes `c` of a finite double coset space of `U(X₀)`; `h_c` is the
  representative of `c`, and `S.translateByClassReps c c' γ` is `h_c⁻¹ γ h_c'`.
* `New.Filling.classCoord`: `S.classCoord c` takes rational coordinates to coordinates in the
  basis of `h_c Λ₀`, in which the middle Gram matrix is `S.latticeMiddle`; in rational coordinates
  it is `S.ratMiddle = diag(1, -N)`, and `S.linkForm` is the form `diag(T, -T)` for this matrix `T`.
* `New.genIndex`: the generalised index `[a]` of an adele `a`; it is `0` for a non-unit.
-/

noncomputable section

/-!
## Forms on pairs of middle coordinates, lifts, and isotropy of the link

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (`New.Shape.BesselIndex`) and Gram matrix
`New.Filling.ratGram`: `ϱ` hyperbolic pairs around the middle block
`T = S.ratMiddle E = diag(1, -N)`.

* `New.Filling.dotProduct_linkMetric_mulVec`: `linkMetric` is the mean of the products of the two
  images in `X₀ ⊥ E z⁺`, where `z⁺` has norm `N`. On the link it is the form of `X₀ ⊥ E z⁺` on the
  first image, that under `linkSource` (`New.Filling.linkMetric_form_of_mem_link`).
* `New.linkMatrix` is the map to pairs; `New.Filling.gram_linkMatrix_mul` expresses forms on pairs
  through `New.Filling.ratGram`.
-/

/-!
## Lattice indices, gauges and the selection of counted terms

A term `γ` is taken with two classes `c`, `c'`; its adelic form is
`S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`.
-/

section GaugeDefs

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Pointwise

namespace New.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section

variable (S : Filling E 𝔰) {R : Type*} (j : Fin (𝔰.ϱ + 2)) (c : S.Classes)
  (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) (k : S.GFin)

/-! ### Rows of the matrix of products -/

/-! ### Discriminants and indices -/

omit [HasPrimitiveRoot5040 E] in
/-- At the top rank `j = ϱ + 1` all isotropic vectors of the frame are counted, so the index
`isotropicRowsIndex` is `1`. -/
lemma isotropicRowsIndex_top : S.isotropicRowsIndex ⊤ k = 1 :=
  AddSubgroup.relIndex_eq_one.2
    (colLattice_le fun a : Fin 𝔰.ϱ ↦ col_mem_colLattice (⟨a, by simp⟩ : IndexBelow ⊤))

end

/-! ### Terms of cell rank `j` -/

section

omit [HasPrimitiveRoot5040 E]

/-- If `γ` has cell rank `j` (`S.HasCellRank j γ`), then `paddedLeading j (S.frameProducts γ)`, the
first `j` rows of `S.frameProducts γ` completed by identity rows, is invertible: its product with
its inverse is `1`. -/
lemma HasCellRank.paddedLeading_mul_inv {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) :
    paddedLeading j (S.frameProducts γ) * (paddedLeading j (S.frameProducts γ))⁻¹ = 1 := by
  simp [h.leadingMinor_ne_zero]

/-- Let `γ` have cell rank `j`: the flags of the frame `f` and of `γ f` share a vector at each index
from `j` on, and the leading minor `D_j` of the matrix `Z = S.frameProducts γ` of products of `f`
with `γ f` is nonzero. The matrix `paddedLeading j Z` keeps the rows `a < j` of `Z` and has rows of
the identity elsewhere; its determinant is `D_j`, so it is invertible. For `b ≥ j`, the combination
of the columns `frameImage γ` of `γ f` whose coefficients form column `b` of its inverse is
`frameImage 1 *ᵥ w` for some `w`, so it lies in the span of `f`. -/
lemma HasCellRank.exists_shared_frame_vector {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) {b : Fin (𝔰.ϱ + 1)} (hjb : j.val ≤ b.val) :
    ∃ w : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ w =
      frameImage γ.val.val *ᵥ col (paddedLeading j (S.frameProducts γ))⁻¹ b := by
  -- The norm-one pairs occurring from `j` on give `x` equal to the `b`-th basis vector from index
  -- `j` on, such that the combination `x` of `γ f` lies in the span of `f`; this `x` is the `b`-th
  -- column of the inverse.
  obtain ⟨w, x, hx, hwx⟩ : ∃ w x : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x a = col 1 b a) ∧
      frameImage 1 *ᵥ w = frameImage γ.val.val *ᵥ x :=
    exists_frameImage_eq_of_normOnePairOccursFrom h.normOnePairOccursFrom (col 1 b)
  have hZ : S.frameProducts γ *ᵥ x = Pi.single 𝔰.top (-↑S.N * w 𝔰.top) :=
    frameProducts_mulVec_of_frameImage_eq hwx
  have h_col : paddedLeading j (S.frameProducts γ) *ᵥ x = Pi.single b 1 := by
    ext a
    by_cases ha : a.val < j.val
    · -- A row of index `< j ≤ b` is a row of the products, and it is not the last one.
      have ha_top : a ≠ 𝔰.top := Fin.ne_of_val_ne (by simp; lia)
      have hab : a ≠ b := Fin.ne_of_val_ne (by lia)
      calc (paddedLeading j (S.frameProducts γ) *ᵥ x) a = (S.frameProducts γ *ᵥ x) a := by
            simp [paddedLeading, mulVec, dotProduct, ha]
        _ = (Pi.single b 1 : Fin (𝔰.ϱ + 1) → E) a := by simp [hZ, ha_top, hab]
    · -- The rows from `j` on are rows of `1`.
      simp [paddedLeading, mulVec, dotProduct, ha, hx a (not_lt.1 ha), Matrix.one_apply,
        Pi.single_apply]
  -- The padded matrix is invertible, its determinant being a nonzero leading minor.
  have hx_col : col (paddedLeading j (S.frameProducts γ))⁻¹ b = x := by
    simp [← mulVec_single_one, ← h_col, h.leadingMinor_ne_zero]
  exact ⟨w, by rw [hx_col, hwx]⟩

/-- A term has at most one cell rank: if `γ` has the cell ranks `j` and `j'`, then `j = j'`. With
`D_l` the leading minors of `S.frameProducts γ`, cell rank `j` means that norm-one pairs occur from
the index `j` on (`New.NormOnePairOccursFrom`), `D_j ≠ 0`, and that `𝗀(γ) = |D_{ϱ+1}|² - N² |D_ϱ|²`
is nonzero exactly when `j = ϱ + 1`. -/
lemma HasCellRank.unique {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) {j' : Fin (𝔰.ϱ + 2)} (h' : S.HasCellRank j' γ) : j = j' := by
  -- Let `j < j'`. Then `j' ≤ ϱ`, as the top rank is decided by `𝗀 ≠ 0`. The shared vector at the
  -- index `j' - 1` gives a relation between the columns of the leading block of order `j'`, whose
  -- determinant is not zero.
  wlog h_lt : j < j' generalizing j j' with h_symm
  · obtain h_eq | h_gt := (not_lt.1 h_lt).eq_or_lt
    exacts [h_eq.symm, (h_symm h' h h_gt).symm]
  obtain ⟨ζ, -, h_flag⟩ : ∃ ζ : E, ζ * star ζ = 1 ∧
      ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → PairOccursAt γ ζ 1 a := h.normOnePairOccursFrom
  have h_low : j'.val ≤ 𝔰.ϱ := by
    by_contra! h_top
    have hj_high : 𝔰.ϱ < j.val := h.lt_iff_termDisc_ne_zero.2 (h'.lt_iff_termDisc_ne_zero.1 h_top)
    lia
  obtain ⟨i, hi⟩ : ∃ i : Fin (𝔰.ϱ + 1), i.val + 1 = j'.val := ⟨⟨j'.val - 1, by lia⟩, by lia⟩
  have hji : j.val ≤ i.val := by lia
  obtain ⟨x, y, hxy, -, hy_lead, h_above⟩ : PairOccursAt γ ζ 1 i := h_flag i hji
  have hZ : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-↑S.N * x 𝔰.top) :=
    frameProducts_mulVec_of_frameImage_eq hxy
  let y' : Fin j'.val → E := y ∘ castLE j'.is_le
  have hy'_ne : y' ≠ 0 := by
    intro h_zero
    have hy_zero : y i = 0 := congrFun h_zero ⟨i.val, by lia⟩
    simp [hy_lead] at hy_zero
  have h_kernel :
      (S.frameProducts γ).submatrix (castLE j'.is_le) (castLE j'.is_le) *ᵥ y' = 0 := by
    ext a
    have ha_top : castLE j'.is_le a ≠ 𝔰.top := Fin.ne_of_val_ne (by simp; lia)
    -- `y` vanishes outside the first `j'` indices, so the sum extends over all indices.
    have hy_vanish (b : Fin (𝔰.ϱ + 1)) (hb : b ∉ Set.range (castLE j'.is_le)) : y b = 0 := by
      have h_ge : j'.val ≤ b.val := by simpa using hb
      have hib : i < b := by lia
      exact (h_above b hib).2
    calc ((S.frameProducts γ).submatrix (castLE j'.is_le) (castLE j'.is_le) *ᵥ y') a
      _ = (S.frameProducts γ *ᵥ y) (castLE j'.is_le a) :=
        Fintype.sum_of_injective _ (castLE_injective j'.is_le) _ _
          (fun b hb ↦ by rw [hy_vanish b hb, mul_zero]) fun _ ↦ rfl
      _ = 0 := by simp [hZ, ha_top]
  have h_minor : leadingMinor (S.frameProducts γ) j' = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨y', hy'_ne, h_kernel⟩
  exact absurd h_minor h'.leadingMinor_ne_zero

end

end New.Filling

end GaugeDefs

/-!
## The hermitian form against a moved frame

Let `k` be an isometry and `n` a vector orthogonal to `f` and `k f`.
`New.Filling.isotropicRows_conjTranspose_mul_eq` expresses the conjugate transpose of the first `ϱ`
rows of the frame Gram matrix of `k`, applied to the `e`-coordinates of `n`, through the form `T` on
the middle parts.
-/

/-!
## The padded matrix with the last row of the products

For `γ` of cell rank `j`, keep the first `j` rows and the last row of the matrix of products, and
complete them by rows of the identity matrix. The determinant is the minor `S.subframeMinor j γ`,
and its norm is `minorNorm j γ` times a power of `N`. This expresses the gauges through `minorNorm`.
-/

section LastRow

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin

/-- If `B y` is the `i`-th basis vector, then putting `r` for the `i`-th row of `B` multiplies the
determinant by `r ⬝ᵥ y`. -/
lemma New.det_updateRow_of_mulVec_eq_single {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {B : Matrix n n R} {i : n} {y : n → R} (hy : B *ᵥ y = Pi.single i 1) (r : n → R) :
    (B.updateRow i r).det = r ⬝ᵥ y * B.det := by
  have h_col : B.adjugate *ᵥ Pi.single i 1 = B.det • y := by
    rw [← hy, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  calc (B.updateRow i r).det = (r ᵥ* B.adjugate) ⬝ᵥ Pi.single i 1 := by
        rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
          mulVec_transpose, dotProduct_single, mul_one]
    _ = r ⬝ᵥ y * B.det := by
        rw [← dotProduct_mulVec, h_col, dotProduct_smul, smul_eq_mul, mul_comm]

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-- Let the CM field `E` have `r = numInfPlaces E` infinite places and contain a primitive `5040`-th
root of unity. Let `N = S.N` be the prime of the data `S`. Let `γ` have cell rank `j`
(`S.HasCellRank j γ`); in particular the leading minor of order `j` of `Z` is nonzero. Here
`Z = S.frameProducts γ` is the matrix of hermitian products of the frame `f = (e₁,…,e_ϱ,z)` with
`γ f`. Keep the rows `a < j` and the last row (index `𝔰.top`) of `Z`, and put rows of the identity
matrix for the others. The absolute value of the norm to `ℚ` of the determinant is
`N ^ (2 r) * S.minorNorm j γ`. -/
lemma HasCellRank.abs_norm_det_updateRow_paddedLeading {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)}
    {γ : S.G E} [HasPrimitiveRoot5040 E] (h : S.HasCellRank j γ) :
    |(Algebra.norm ℚ ((paddedLeading j (S.frameProducts γ)).updateRow 𝔰.top
        (S.frameProducts γ 𝔰.top)).det : ℝ)| =
      S.N ^ (2 * numInfPlaces E) * S.minorNorm j γ := by
  by_cases hj : 𝔰.ϱ < j.val
  · have h_row : S.frameProducts γ 𝔰.top = paddedLeading j (S.frameProducts γ) 𝔰.top := by
      ext b
      simp [paddedLeading, hj]
    rw [h_row, updateRow_eq_self, det_paddedLeading, minorNorm, show j.val - 𝔰.ϱ = 1 by omega,
      mul_one, mul_div_cancel₀ _ (by simp [S.N_prime.ne_zero])]
  -- Below the top rank, the last column `y` of the inverse of the padded matrix gives a shared
  -- vector `γ z + … = ζ z + …` with `ζ ζ̄ = 1`, and the last row of `Z` sends `y` to `-N ζ`.
  let y : Fin (𝔰.ϱ + 1) → E := col (paddedLeading j (S.frameProducts γ))⁻¹ 𝔰.top
  obtain ⟨x, hxy⟩ : ∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y :=
    h.exists_shared_frame_vector (not_lt.1 hj)
  have h_padded : paddedLeading j (S.frameProducts γ) *ᵥ y = Pi.single 𝔰.top 1 := by
    simp only [y, ← mulVec_single_one, mulVec_mulVec, h.paddedLeading_mul_inv, one_mulVec]
  have hy_top : y 𝔰.top = 1 := by
    simpa [paddedLeading, mulVec, dotProduct, hj] using congrFun h_padded 𝔰.top
  have h_last : S.frameProducts γ 𝔰.top ⬝ᵥ y = -S.N * x 𝔰.top := by
    simpa [mulVec] using congrFun (frameProducts_mulVec_of_frameImage_eq hxy) 𝔰.top
  have h_unit (v : NumberField.InfinitePlace E) : ‖Φ v (x 𝔰.top)‖ ^ 2 = 1 := by
    simpa [hy_top, sq] using
      congrArg (fun t : E ↦ ‖Φ v t‖) (star_mul_last_eq_of_frameImage_eq hxy)
  rw [det_updateRow_of_mulVec_eq_single h_padded, det_paddedLeading, h_last, minorNorm,
    show j.val - 𝔰.ϱ = 0 by omega, abs_norm_eq_prod_norm_sq, abs_norm_eq_prod_norm_sq]
  simp [mul_pow, h_unit, Finset.prod_mul_distrib, ← pow_mul]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity.
Let `Z = S.frameProducts γ` be the matrix of products of the frame `f = (e₁, …, e_ϱ, z)` with `γ f`,
and let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of `f` and
`γ f` share a vector with leading coefficients `ζ` and `1` (one `ζ` with `ζ ζ̄ = 1`), the leading
minor `D_j` of order `j` of `Z` is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Then
the absolute norm of `S.subframeMinor j γ`, the minor of `Z` on the first `j` rows and columns and
the last one, is `N ^ (2 r) * S.minorNorm j γ`. Here `N = S.N` is the prime of the data `S`, and
`S.minorNorm j γ` is the absolute norm of `D_j`, divided by `N ^ (2 r)` when `j = ϱ + 1`. -/
lemma HasCellRank.abs_norm_subframeMinor {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) :
    |(Algebra.norm ℚ (S.subframeMinor j γ) : ℝ)| = S.N ^ (2 * numInfPlaces E) * S.minorNorm j
      γ := by
  -- Completing the rows of the subframe by rows of the identity matrix keeps the determinant.
  have h_rows : of ((subframeIndices j).piecewise (S.frameProducts γ).row
      (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E).row) =
      (paddedLeading j (S.frameProducts γ)).updateRow 𝔰.top (S.frameProducts γ 𝔰.top) := by
    ext a b
    by_cases ha : a = 𝔰.top <;>
      simp [Finset.piecewise, row, paddedLeading, ha, ite_apply, Matrix.one_apply]
  rw [subframeMinor, ← det_piecewise_one_eq_submatrix_det, h_rows,
    hγ.abs_norm_det_updateRow_paddedLeading]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity,
let `N = S.N` be the prime of the data `S`, and let `γ` have the cell rank `j`. Put
`k = S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`. Take the rows `a = 1, …, ϱ` of the matrix of
products of the frame `f = (e₁, …, e_ϱ, z)` with `k f`; `S.isotropicRowsIndex j k` is the index, in
the lattice that they span, of the lattice spanned by the first `j` of them. Then the gauge
`𝗀♯ = S.minorGauge j c c' γ` is `N ^ r * S.minorNorm j γ` divided by the product of these indices at
`k` and at `k⁻¹`. -/
lemma HasCellRank.minorGauge_eq {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) (c c' : S.Classes) :
    S.minorGauge j c c' γ = S.N ^ numInfPlaces E * S.minorNorm j γ /
      (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) *
        S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹) := by
  have hN : (S.N : ℝ) ^ numInfPlaces E ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 S.N_prime.ne_zero)
  -- The norm of the minor has the factor `N ^ (2 r)`, and one `N ^ r` cancels.
  have h_norm : |(Algebra.norm ℚ (S.subframeMinor j γ) : ℝ)| =
      S.N ^ numInfPlaces E * S.minorNorm j γ * S.N ^ numInfPlaces E := by
    rw [hγ.abs_norm_subframeMinor]
    ring
  rw [minorGauge, h_norm, mul_div_mul_right _ _ hN]

/-- Let the CM field `E` have `r` infinite places and contain a primitive `5040`-th root of unity,
let `N = S.N` be the prime of the data `S`, and let `γ` have the cell rank `j`. Let `m` be the
larger of `N ^ r * S.minorNorm j γ` and `S.termDiscNorm γ`, the product of the absolute values of
`𝗀(γ) = S.termDisc γ` at the infinite places. Put
`k = S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'`. Take the rows `a = 1, …, ϱ` of the matrix of
products of the frame `f = (e₁, …, e_ϱ, z)` with `k f`; `S.isotropicRowsIndex j k` is the index, in
the lattice that they span, of the lattice spanned by the first `j` of them. Then
`S.maxGauge j c c' γ` is `m` divided by the product of these indices at `k` and at `k⁻¹`. -/
lemma HasCellRank.maxGauge_eq {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    [HasPrimitiveRoot5040 E] (hγ : S.HasCellRank j γ) (c c' : S.Classes) :
    S.maxGauge j c c' γ = (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) /
      (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) *
        S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹) := by
  rw [maxGauge, hγ.minorGauge_eq, ← max_div_div_right (by positivity), max_comm]
  by_cases h_disc : S.termDisc γ = 0
  · simp [termDiscNorm, h_disc]
  · -- At the top rank both indices are `1`.
    obtain rfl : j = ⊤ := hγ.unique (hasCellRank_last h_disc)
    simp [isotropicRowsIndex_top]

end New.Filling

end LastRow

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Data
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The data of a term and of a pair of terms

The lattice `L_γ` of a term, the common lattice `L₁₂` of two terms, the gauge `𝗀*` with the factor
due to the level, the size of a term, and the terms and pairs that are counted.

We write `X₀` for the definite hermitian space with coordinates `𝔰.κ`, and `z` for the vector that
spans the rest of the middle part.

Here a term is a rational element `γ`, taken with two classes `c` and `c'`, `A` is the span of
`e₁, …, e_ϱ`, `Λ` is the lattice of the class `c`, `M = S.M` is the level and `f` is the number of
infinite places. A term in the cell `j` has `rk A / (A ∩ γ A) = min ϱ j`.

Notions from other files:
* `S.classCoordX₀ c`: the matrix of a basis of `X₀` in the coordinates of `Λ`; it is orthonormal
  for the Gram matrix `S.latticeMiddle` of the middle part of `Λ`.
* `S.translateByClassReps c c' γ`: the adelic element `h_c⁻¹ γ h_c'`, where `h_c` represents `c`.
* `S.HasCellRank j γ`: `γ` lies in the cell `j ≤ ϱ + 1`; there is at most one such `j`.
* `New.link γ`: the pairs of middle coordinates (in `X₀ ⊕ E z`) of `t` and `γ⁻¹ t`, for `t`
  orthogonal to `A` and `γ A`. `New.commonLink γ γ'`: the vectors `x` of `X₀` such that some pair
  `(x, y)` lies in both links, with `x` and `y` orthogonal to `z`.
* `S.maxGauge j c c' γ`: the larger of the gauge `𝗀♯` and `Nm 𝗀`, for a term in the cell `j`.
-/

noncomputable section

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} (S : Filling E 𝔰)
  (j : Fin (𝔰.ϱ + 2)) (c c' : S.Classes) (γ γ' : S.G E)

variable {S c}

omit [HasPrimitiveRoot5040 E] in
/-- If the rational element `γ` lies in some cell `j` (`S.HasCellRank j γ`:
`New.NormOnePairOccursFrom` `j` holds, the leading minor `D_j` of `S.frameProducts γ` is nonzero,
and `S.termDisc γ ≠ 0` exactly for `j = ϱ + 1`), then it lies in the cell of the index
`S.cellRank γ` chosen among these `j`. -/
lemma HasCellRank.hasCellRank_cellRank {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) : S.HasCellRank (S.cellRank γ) γ :=
  Classical.epsilon_spec (p := fun i : Fin (𝔰.ϱ + 2) ↦ S.HasCellRank i γ) ⟨j, h⟩

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.CutoffIntegral
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Bessel kernel and the integral of a class cutoff over the real unipotent group

This file proves that the kernel `New.Filling.besselKernel`, the tensor
`besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions at the infinite places, is continuous.
It bounds the amplitude `New.Filling.amplitude` by the integral of the norms
`New.Filling.amplitudeMajorant`. It then computes the integral of a class cutoff
`S.classCutoff c` over the real unipotent group as `S.unipotentCovolume`. The group is unfolded
one coordinate at a time (`New.Filling.rowCoords`). The integral is then a product of covolumes of
explicit lattices.

## Main definitions and results

* `New.Filling.enorm_amplitude_le`: the norm of the amplitude
  `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of the norm of its integrand.
* `New.Filling.lintegral_classCutoff_eq_unipotentCovolume`: let `E` contain a primitive 5040th
  root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the
  integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the
  product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`.

Notions from other files:
* `New.Filling.besselFn`: for a tuple `i` of coordinates (`New.Filling.BesselCoord`), the product
  over the places `v` of the `i v`-th coordinate of `W side (y v)`.
* `New.Filling.M`, `New.Filling.classUnipotent`: the level M = p₀ p₁, the product of the two primes
  `S.levelPrime`; the rational points u of 𝖴 with h_c⁻¹ u h_c in the principal congruence
  subgroup K(M).
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`: the group 𝖴 of block upper unitriangular
  isometries, and the Bessel subgroup, which 𝖴 generates together with the unitary group of the
  standard form on κ.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.unipotentCovolume`: an explicit positive number built from M, N, |κ|, ϱ, the
  discriminant of E and the scales of the frame at the infinite places.
-/

/-!
## Continuity of the Bessel kernel and the bound of an amplitude

First facts on the kernel `New.Filling.besselKernel`, the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*`
of Bessel functions at the infinite places. The amplitude `New.Filling.amplitude`, its integral
against the cutoffs `New.Filling.classCutoff`, is bounded by the integral of the norms
`New.Filling.amplitudeMajorant` (`New.Filling.enorm_amplitude_le`).
-/

section AmplitudeBounds

open _root_.Fintype _root_.NumberField

namespace New.Filling

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰} {γ : S.G E}
  {side : FullOrCut}

/-- The norm of `W(y) ⊗ W(γ⁻¹ y)^*` is the product of the norms of the local factors. The factor at
the infinite place `v` is the Bessel function `(S.besselSystem v).besselFn side`, full or cut
according to `side`, and `S.ratToInf γ` is the image in G_∞ of the rational element `γ`. -/
lemma enorm_besselKernel (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselKernel side γ y‖ₑ =
      (∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ := by
  -- Square both sides: the sum over pairs of tuples of indices of the squared coordinates factors
  -- as a product over the places, for each of the two tensor factors.
  simp only [enorm]
  norm_cast
  rw [← sq_eq_sq₀ zero_le zero_le]
  simp [EuclideanSpace.nnnorm_eq, besselKernel, besselFn, mul_pow, ← Finset.prod_pow, sum_prod_type,
    prod_sum, sum_mul_sum]

/-- The norm of the amplitude `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of
the norm of its integrand. -/
lemma enorm_amplitude_le (c c' : S.Classes) :
    ‖S.amplitude side c c' γ‖ₑ ≤ S.amplitudeMajorant side c c' γ := by
  grw [amplitude, MeasureTheory.enorm_integral_le_lintegral_enorm, enorm_toReal_smul_le,
    amplitudeMajorant]

end New.Filling

end AmplitudeBounds

/-!
## Integral of a class cutoff over the real unipotent group

`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` computes the covolume of the arithmetic
unipotent group `S.classUnipotent c` of a class `c` in the real unipotent group (a copy of
`New.Shape.Form.besselU` at each infinite place, with the Haar measure `New.Shape.besselHaar`): the
cutoff `S.classCutoff c`, whose translates under `S.classUnipotent c` sum to `1`, has integral
`S.unipotentCovolume`.

The group is unfolded one coordinate at a time by `New.Filling.existsUnique_mul_mem_box`. The basis
is e_a, the middle block, e*_a (`New.Shape.BesselIndex`); the coordinates of a unipotent element are
the free entries of each row e_a (positions `New.RealPlace.IsFreeEntry`) and the imaginary part of
its entry at e*_a. Each coordinate is additive once the earlier ones vanish; the integral is then a
product of covolumes of explicit lattices.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.AmplitudeSums
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums of amplitudes over blocks

This file proves convergence, change of weight and the behaviour under the Bessel subgroup of the
block sums `S.amplitudeSum side T c s c'`. The block is the sum, over the rational `γ ∈ T` that lie
over `(c, s, c')` (`New.Filling.termsOver`), of the amplitudes
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy`. Here `β_c = S.classCutoff c` is a cutoff for the group
`S.classUnipotent c`, the argument `side : FullOrCut` selects the full or the cut Bessel function
`W`, and `ν = New.Filling.unipotentCovolume`. The listed results assume that `S` is admissible
(`New.Filling.IsAdmissible`).

## Main definitions and results

* `New.Filling.exists_tsum_classCutoff_mul_prod_enorm_le`,
  `New.Filling.tsum_amplitudeMajorant_lt_top`,
  `New.Filling.tsum_lintegral_enorm_besselKernel_sub_cut_le`: the sums are bounded and converge
  absolutely, and cutting `W` changes them little.
* `New.Filling.hasSum_amplitudeSum_of_cutoff`: for stable `T`, any measurable weight with orbit sums
  `1` may replace the product of the cutoffs `S.classCutoff c` and `S.classCutoff c'`.
* `New.Filling.amplitudeSum_mul_mul_inv`, `New.Filling.amplitudeSum_besselU_mul`: moving a block by
  the Bessel subgroup; the unipotent part acts through the character `New.Filling.unipotentChar`.
* `New.Filling.amplitudeSum_eq_zero_of_not_agrees`: the block of a stable set vanishes unless `s`
  agrees.
* `New.Filling.amplitudeSum_besselS_one_eq_ite`: for the full Bessel function only, at `s = 1` the
  Bessel subgroup contributes `S.unipotentCovolume` times the identity if `c = c'`, and `0`
  otherwise.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.reduction`, `New.Filling.ResidueGL`: the group K of
  integral elements of the finite adelic unitary group, and its reduction modulo the chosen places
  above p₀ and p₁, with values in the product `ResidueGL` of the general linear groups over the
  residue fields. The kernel is K(M) = `New.Filling.principalLevel`.
* `New.Filling.termsOver`: a rational `γ` is a term over `(c, s, c')` if h_c⁻¹ γ h_c' lies in K and
  has reduction `s`; here h_c = `S.classRep c` represents the class `c`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`, `New.Filling.IsStable`: the group 𝖴 of block
  upper unitriangular isometries, and the Bessel subgroup, which 𝖴 generates together with the
  unitary group of the standard form on κ; a set `T` of rational elements is stable if
  multiplication on either side by rational points of 𝖴 does not affect membership in `T`.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.classUnipotent`, `New.Filling.unipotentCovolume`: the rational points u of 𝖴 with
  h_c⁻¹ u h_c in the principal congruence subgroup K(M); an explicit positive number built from M,
  N, |κ|, ϱ, the discriminant of E and the scales of the frame at the infinite places.

## Relation to the literature

The results on block sums belong to two steps: the bound for the second moment of the Poincaré
series (`New.Spanning.Unfolding.Moments`, which lists related work) and the bound for degenerate
terms and pairs with different links (`New.Spanning.RemainingTerms.Sum`).
-/

section AmplitudeSums

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New.Filling

section GeneralBlocks

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {side : FullOrCut}

/-! ### Preliminaries on cutoffs, the kernel, sums by layers and majorants -/

/-- Let `besselKernel γ y` be the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions. Let
`u`, `u'` lie in the unipotent subgroup `besselU` of `(S.ratMiddle E).G`, the group `S.G E` of
rational isometries of the form with middle Gram matrix `S.ratMiddle E`. Then the kernel at
`(u γ u'⁻¹, u y)` is `ψ(u)⁻¹ ψ(u')` times the kernel at `(γ, y)`. Here `ψ` is `unipotentChar`
applied to the finite-adelic images `ratToFin u` and `ratToFin u'`. -/
lemma besselKernel_besselU_mul {u u' : (S.ratMiddle E).G} (hu : u ∈ besselU) (hu' : u' ∈ besselU)
    (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
    S.besselKernel side (u * γ * u'⁻¹) (S.ratToInf u * y) =
      ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) •
        S.besselKernel side γ y := by
  -- Apply `besselFn_ratToInf_mul` in both factors; conjugation inverts the second character, of
  -- modulus `1`.
  ext p
  have h_arg : (S.ratToInf (u * γ * u'⁻¹))⁻¹ * (S.ratToInf u * y) =
      S.ratToInf u' * ((S.ratToInf γ)⁻¹ * y) := by
    simp [mul_assoc]
  have h_conj : starRingEnd ℂ (S.unipotentChar (S.ratToFin u')) =
      (S.unipotentChar (S.ratToFin u'))⁻¹ := by simp [unipotentChar, ← inv_eq_conj]
  simp only [besselKernel, PiLp.smul_apply, h_arg, besselFn_ratToInf_mul hu,
    besselFn_ratToInf_mul hu']
  simp [h_conj]
  ring

section Majorant

variable {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} {a : InfinitePlace E → ℝ≥0∞}

/-- At each infinite place `v` let the function `w v` be a decay majorant (`IsDecayMajorant`) of the
Bessel functions: it bounds their norm times the scaled length to the power `3 * r ^ 3 * f`, where
`r` is the rank of `G₁` and `f` the number of infinite places. Then the product over the places of
the norms, times the product `scaledBesselLengthProd` of the scaled lengths to the power
`2 * (r ^ 3 * f)`, is at most the product of the `w v`. -/
lemma pow_mul_prod_enorm_le_majorant
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (y : InfinitePlace E → 𝔰.G₁) :
    ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
      ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤
      ∏ v : InfinitePlace E, w v (y v) := by
  refine (le_mul_of_one_le_left' (one_le_pow₀ ?_)).trans (pow_mul_pow_mul_prod_enorm_le hw y)
  exact one_le_ofReal.2 (one_le_scaledBesselLengthProd y)

end Majorant

variable [S.IsAdmissible]

/-! ### Convergence and the tail bound -/

/-! At each place the Bessel functions lie below an invariant majorant `w v`, bounded by a constant
`a v`, with the power `3 i` of the scaled length to spare, `i = r ^ 3 f`. At `γ⁻¹ y` the power `i`
makes the sum over `γ` converge; at `y` we unfold `classCutoff c` and integrate `w`. The power `2 i`
that is left at both points gains `b ^ (-2 i)` where the cut acts, and this beats all the losses. -/

variable [HasPrimitiveRoot5040 E]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `S` be admissible, and let `γ` run over the elements of `T` that are terms over `(c, s, d)`,
for all classes `d`. The sum of the integrals `∫ β_c(y) β_d(γ⁻¹ y) ‖W(y) ⊗ W(γ⁻¹ y)^*‖ dy`
(`amplitudeMajorant`) is finite. -/
theorem tsum_amplitudeMajorant_lt_top (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), S.amplitudeMajorant side c d γ < ∞ := by
  choose w a hw using fun v : InfinitePlace E ↦ (S.besselSystem v).isCutPair.exists_majorant
  have h_majorant (y : InfinitePlace E → 𝔰.G₁) :
      ∏ v, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤ ∏ v, w v (y v) :=
    (le_scaledBesselLengthProd_pow_mul y _ _).trans (pow_mul_prod_enorm_le_majorant hw y)
  have h_decay (z : InfinitePlace E → 𝔰.G₁) : ∏ v, ‖(S.besselSystem v).besselFn side (z v)‖ₑ ≤
      (∏ v, a v) * .ofReal ((S.scaledBesselLengthProd z)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) :=
    (le_scaledBesselLengthProd_pow_mul z _ _).trans (pow_mul_prod_enorm_le_bound hw z)
  calc
    _ ≤ ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), ∫⁻ y : InfinitePlace E → 𝔰.G₁,
          S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
            ((∏ v, w v (y v)) * ((∏ v, a v) * .ofReal
              ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
                (𝔰.r ^ 3 * numInfPlaces E)))) := by
      simp_rw [amplitudeMajorant, enorm_besselKernel]
      grw [h_majorant, h_decay]
    _ ≤ .ofReal S.unipotentCovolume * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) *
          (.ofReal (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * card S.BesselCoord) :=
      tsum_lintegral_classCutoff_mul_majorant_le T c s hw
    _ < ∞ := by finiteness

/-- For admissible `S`, the amplitudes of the elements of `T` over `(c, s, c')` are summable. -/
lemma summable_amplitude (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Summable fun γ : ↥(T ∩ S.termsOver c s c') ↦ S.amplitude side c c' γ := by
  refine .of_enorm (ne_of_lt ?_)
  grw [enorm_amplitude_le]
  exact (ENNReal.le_tsum c').trans_lt (tsum_amplitudeMajorant_lt_top T c s)

variable {T : Set (S.G E)}

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- If `σ` is a term over `(c, t, c₁)` and `σ'` one over `(c', t', c₁')`, then `γ` is a term over
`(c₁, s, c₁')` if and only if `σ γ σ'⁻¹` is one over `(c, t s t'⁻¹, c')`. -/
lemma mem_termsOver_iff_mul_mul_inv_mem {c c₁ c' c₁' : S.Classes} {t t' s : S.ResidueGL}
    {σ σ' γ : S.G E} (hσ_over : σ ∈ S.termsOver c t c₁) (hσ'_over : σ' ∈ S.termsOver c' t' c₁') :
    γ ∈ S.termsOver c₁ s c₁' ↔ σ * γ * σ'⁻¹ ∈ S.termsOver c (t * s * t'⁻¹) c' :=
  ⟨fun hγ ↦ termsOver.mul (.mul hσ_over hγ) (.inv hσ'_over),
    fun hγ ↦ by simpa using termsOver.mul (.inv hσ_over) (.mul hγ hσ'_over)⟩

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Let `σ` be a
rational isometry of the form with middle Gram matrix `S.ratMiddle E`. Assume that `σ` lies in the
Bessel subgroup `besselS`, generated by the unipotent group `besselU` and U(X₀), and is a term over
`(c, t, c₁)` (`termsOver`). Then `y ↦ S.classCutoff c (σ y)` has orbit sums `1` under
`S.classUnipotent c₁`, the rational points `u` of `besselU` with h_c₁⁻¹ u h_c₁ in the principal
congruence subgroup of level `S.M`. -/
lemma tsum_classCutoff_ratToInf_mul_eq_one {c c₁ : S.Classes} {t : S.ResidueGL}
    {σ : (S.ratMiddle E).G} (hσ : σ ∈ (S.ratMiddle E).besselS) (hσ_over : σ ∈ S.termsOver c t c₁)
    (y : InfinitePlace E → 𝔰.G₁) :
    ∑' u : S.classUnipotent c₁, S.classCutoff c (S.ratToInf σ * (S.ratToInf u * y)) = 1 := by
  -- Conjugation by `σ` carries `S.classUnipotent c₁` onto `S.classUnipotent c`.
  have conj_mem (γ : (S.ratMiddle E).G) :
      γ ∈ S.classUnipotent c₁ ↔ MulAut.conj σ γ ∈ S.classUnipotent c := by
    refine ((besselS_le_normalizer_besselU hσ γ).and
      (mem_termsOver_iff_mul_mul_inv_mem (s := 1) hσ_over hσ_over)).trans ?_
    simp only [MulAut.conj_apply, mul_one, mul_inv_cancel, mul_assoc]
    rfl
  simpa [mul_assoc] using (((MulAut.conj σ).subtypeEquiv conj_mem).tsum_eq _).trans
    (tsum_classCutoff_eq_one c (S.ratToInf σ * y))

/-! ### Change of weight and moving blocks -/

/-- Moving a block. Let `S` be admissible and `T` stable. Let `σ` over `(c, t, c₁)` and `σ'` over
`(c', t', c₁')` be rational elements (`(S.ratMiddle E).G` is the group `S.G E`) of the Bessel
subgroup `besselS`. Suppose that `γ ∈ T ↔ σ γ σ'⁻¹ ∈ T`. If a continuous linear map `L` takes the
kernel at `(γ, y)` to the kernel at `(σ γ σ'⁻¹, σ y)`, then `L` takes the block over `(c₁, s, c₁')`
to that over `(c, t s t'⁻¹, c')`. -/
lemma amplitudeSum_mul_mul_inv (hT : S.IsStable T) {c : S.Classes} {t : S.ResidueGL}
    {c₁ : S.Classes} {σ : (S.ratMiddle E).G} {c' : S.Classes} {t' : S.ResidueGL} {c₁' : S.Classes}
    {σ' : (S.ratMiddle E).G} (hσ : σ ∈ besselS) (hσ_over : σ ∈ S.termsOver c t c₁)
    (hσ' : σ' ∈ besselS) (hσ'_over : σ' ∈ S.termsOver c' t' c₁')
    (hT_iff : ∀ γ : S.G E, γ ∈ T ↔ σ * γ * σ'⁻¹ ∈ T)
    (L : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) →L[ℂ]
      EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord))
    (hL : ∀ (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁),
      S.besselKernel side (σ * γ * σ'⁻¹) (S.ratToInf σ * y) = L (S.besselKernel side γ y))
    (s : S.ResidueGL) :
    S.amplitudeSum side T c (t * s * t'⁻¹) c' = L (S.amplitudeSum side T c₁ s c₁') := by
  -- The weight `β_c(σ y) β_c'(σ' γ⁻¹ y)` has orbit sums `1`, so
  -- `hasSum_amplitudeSum_of_cutoff` computes the right side with it; then substitute
  -- `γ ↦ σ γ σ'⁻¹` and `y ↦ σ y`.
  let φ (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) : ℝ≥0∞ :=
    S.classCutoff c (S.ratToInf σ * y) * S.classCutoff c' (S.ratToInf σ' * ((S.ratToInf γ)⁻¹ * y))
  -- The orbit sums of `φ` are products of those of the two translated cutoffs, hence `1`.
  have φ_sum (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
      ∑' u : S.classUnipotent c₁ × S.classUnipotent c₁',
        φ (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1 := by
    simp [φ, tsum_classCutoff_ratToInf_mul_eq_one hσ hσ_over,
      tsum_classCutoff_ratToInf_mul_eq_one hσ' hσ'_over,
      mul_assoc, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
  have φ_meas (γ : S.G E) : Measurable (φ γ) := by fun_prop
  obtain ⟨hasSum, integrable, -⟩ :=
    hasSum_amplitudeSum_of_cutoff (side := side) hT c₁ s c₁' φ (fun γ _ ↦ φ_sum γ) φ_meas
  let move : ↥(T ∩ S.termsOver c₁ s c₁') ≃ ↥(T ∩ S.termsOver c (t * s * t'⁻¹) c') :=
    ((Equiv.mulLeft σ).trans (.mulRight σ'⁻¹)).subtypeEquiv fun γ ↦
      (hT_iff γ).and (mem_termsOver_iff_mul_mul_inv_mem hσ_over hσ'_over)
  refine (move.hasSum_iff.1 ((hasSum.mapL L).congr_fun fun γ ↦ ?_)).tsum_eq
  change S.amplitude side c c' (σ * γ * σ'⁻¹) = L (∫ y, (φ γ y).toReal • S.besselKernel side γ y)
  rw [← L.integral_comp_comm (integrable γ), amplitude,
    ← integral_mul_left_eq_self _ (S.ratToInf σ)]
  simp [φ, ← hL, mul_assoc]

/-- Let `S` be admissible and `T` stable (`IsStable`), and let `side` choose the full or the cut
Bessel function. Let `u`, `u'` in `besselU` be integral finite adelic elements
(`latticeStabilizer`), with reductions `ū`, `ū'` modulo the chosen places (`S.reduction`). Then the
block at `ū s ū'⁻¹` is `ψ(u)⁻¹ ψ(u')` times the block at `s`. Here `ψ = S.unipotentChar` is the
additive character `S.selfDualChar` at the sum of the entries just above the diagonal on the frame
(`simpleRootSum`), divided by the level `S.M`. -/
lemma amplitudeSum_besselU_mul (hT : S.IsStable T) {u u' : S.latticeStabilizer}
    (hu : u.1 ∈ besselU) (hu' : u'.1 ∈ besselU) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    S.amplitudeSum side T c (S.reduction u * s * (S.reduction u')⁻¹) c' =
      ((S.unipotentChar u)⁻¹ * S.unipotentChar u') • S.amplitudeSum side T c s c' := by
  -- Approximate `u`, `u'` modulo `S.principalLevel` by rational `x`, `x'` in `besselU` with the
  -- same character; they lie over `(c, ū, c)` and `(c', ū', c')`. Move the block by them.
  obtain ⟨x, hx, ⟨k, hk⟩, hψ⟩ := exists_rat_approx_unipotentChar_eq c hu
  obtain ⟨x', hx', ⟨k', hk'⟩, hψ'⟩ := exists_rat_approx_unipotentChar_eq c' hu'
  -- `h_c⁻¹ x h_c` is `u` times an element of the kernel of the reduction, and likewise for `x'`.
  have hx_over : x ∈ S.termsOver c (S.reduction u) c := ⟨u * k, by simp_all⟩
  have hx'_over : x' ∈ S.termsOver c' (S.reduction u') c' := ⟨u' * k', by simp_all⟩
  -- The kernel changes by the scalar `ψ(x)⁻¹ ψ(x')`, and so does the block.
  simpa [hψ, hψ'] using amplitudeSum_mul_mul_inv hT
    (mem_partialUnitriangularGroup_of_mem_besselU hx) hx_over
    (mem_partialUnitriangularGroup_of_mem_besselU hx') hx'_over
    (fun γ ↦ (hT x⁻¹ (inv_mem hx) _ (inv_mem hx') γ).symm) (.lsmul ℂ ℂ _)
    (besselKernel_besselU_mul hx hx') s

/-- Let `S` be admissible. If `T` is stable (`S.IsStable T`) and `s` does not agree, that is
`unipotentChar u ≠ unipotentChar u'` for some integral unipotent `u`, `u'` whose reductions satisfy
`ū s = s ū'`, then the amplitude sum `S.amplitudeSum side T c s c'` of the elements of `T` over
`(c, s, c')` vanishes. -/
lemma amplitudeSum_eq_zero_of_not_agrees (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes)
    (hT : S.IsStable T) (hs : ¬S.Agrees s) :
    S.amplitudeSum side T c s c' = 0 := by
  -- For `ū s = s ū'`, `amplitudeSum_besselU_mul` multiplies the block at `s` by `ψ(u)⁻¹ ψ(u')`
  -- without changing it; a nonzero block forces this scalar to be `1`.
  by_contra h_ne
  refine hs fun u u' hu hu' huu' ↦ eq_of_inv_mul_eq_one (smul_left_injective ℂ h_ne ?_)
  simp [← amplitudeSum_besselU_mul hT hu hu', huu']

end GeneralBlocks

/-! ### The identity block -/

end New.Filling

end AmplitudeSums
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Climbing
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Residue lifts, lattice charts and common flag vectors: which filling terms contribute

This file sorts the terms of the second moment of the filling theorem and shows which of them
contribute. Common vectors of two flags are moved up the flags by elementary linear algebra.

## Main definitions and results

* `New.Filling.mem_congruenceGL_iff_isIntMatrix_scaleAt`: for an integral idele `p` that is a unit
  at one of each pair of conjugate places, a unitary `k` is integral with row `o` congruent to that
  of `1` modulo `p` iff `k - 1` stays integral after dividing row `o` by `p` and column `o` by `p̄`.
* `New.Filling.inclHFin_mem_latticeStabilizer_iff`: `S.inclHFin k` is integral iff `k` is integral
  and its row `k₀` is congruent to that of `1` modulo `S.piN`.
* `New.Filling.MeetsAt`, `New.Filling.fixer`, `New.Filling.IsOpenElement`,
  `New.Filling.InScalarCoset`: the meeting places, and the subsets of the finite group.
* `New.Filling.amplitudeSum_eq_zero_of_not_charsAgree`: a stable set of terms none of which agrees
  contributes `0`.
* `New.Filling.mul_star_eq_and_pairOccursAt_of_le`,
  `New.Filling.exists_pairOccursInColumnsAt_top_of_meetsAt`: when the characters agree, the leading
  coefficients of a common vector of two flags have equal norms and recur at all higher indices over
  `E`; modulo a place above `M` where the flags meet, some pair not both zero occurs at the top
  index.
* `New.Filling.CharsAgree.exists_hasCellRank`: a term with agreeing characters and discriminant `0`
  has a cell rank.

Notions from other files:
* `S : New.Filling E 𝔰`: the filling data over the CM field `E`; `S.chosenPlaces i` is a set of
  places of `E` of norm the prime `S.levelPrime i` (`i = 0, 1`). The places above `M` are these and
  their conjugates, indexed by pairs `(w, false)` and `(w, true)`.
* `S.latticeStabilizer`, `S.reduction`, `S.ResidueGL`: the integral elements of the finite adelic
  unitary group, and their reduction to the product of the general linear groups over the residue
  fields `ResField w` at the chosen places.
* `New.frameImage γ`: the columns of `γ` at the indices of the frame `f = (e₁, …, e_ϱ, z)`; so
  `frameImage 1` is the frame itself.
* `S.CharsAgree γ`, for rational `γ`: the character `S.unipotentChar` takes equal values on rational
  `u`, `u'` in `besselU` with `u γ = γ u'`. `S.Agrees s` is the analogue for `s` in `S.ResidueGL`.
* `besselH`, `besselU`, `besselS`: the unitary group of `X₀`, the unipotent group of the frame, and
  the Bessel subgroup that they generate.
* `Ô E`, `𝔸f E`: the integral finite adeles and the finite adeles of `E`.

## Relation to the literature

Take a rational element under which the unipotent character of the Poincaré series agrees with its
conjugate. For such an element, a vector shared by the standard frame and its image forces a
norm-one pair to occur. Take an integral adelic element k whose reduction modulo M agrees, and two
integral vectors orthogonal, in the standard form, to all vectors of f and kf but the last of each
(f is the frame). If the determinant δ of their products with these two last vectors is a finite
idele, the norm of the product of the primes over M where the span of f meets that of kf is at most
the index of δÔ in Ô (`New.Filling.meetNorm_le_genIndex_det`). This sorts the terms of the unfolded
second moment. Related work: Friedberg, Poincaré series for GL(n), 1987; Y. Liu, Relative trace
formulae toward Bessel and Fourier–Jacobi periods, 2014; Furusawa–Shalika, Central critical values
of degree four L-functions for GSp(4), Mem. AMS 782, 2003.
-/

noncomputable section

/-! ## Residues, meeting places, fixed vectors and open elements -/

/-!
## The group U(X₀) in the lattice basis: integrality, reduction, class sums

The unitary group `New.Gf E 𝔰.κ` of the standard form on `X₀`, with basis indexed by `𝔰.κ`, over
the finite adeles embeds, by `New.Filling.inclHFin`, in the larger unitary group of the filling data
`S` (`New.Filling`). The larger group is written in the basis of a lattice that involves the idele
`S.piN` of norm `S.N` at the index `𝔰.k₀`.

`New.IsIntMatrix` says that a matrix has entries in a subring; `scaleAt p k₀` is the diagonal
matrix with `p` at `k₀` and `1` elsewhere; `congruenceGL M e` is the group of integral invertible
matrices whose rows `e i` are congruent to those of `1` modulo `M`.
-/

/-! ## Terms that do not agree contribute `0` -/

/-!
## Common vectors of two flags

Two matrices `P`, `P'` with columns indexed by `Fin (n + 1)` give two flags, spanned by the first
columns. A common vector is a relation `P *ᵥ x = P' *ᵥ y`. Indices start at `0`.
-/

namespace New
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin

variable {F ι : Type*} [Field F] {n : ℕ} {P P' : Matrix ι (Fin (n + 1)) F}
  {x y : Fin (n + 1) → F} {μ μ' : F} {j l : Fin (n + 1)}

/-- Every pair of coordinate vectors `x`, `y` has a top index. -/
lemma exists_isTopIndex (x y : Fin (n + 1) → F) : ∃ j : Fin (n + 1), IsTopIndex x y j :=
  ⟨_, isLeast_csInf ⟨last n, fun b hb ↦ absurd hb b.le_last.not_gt⟩⟩

/-- If `x ≠ 0` and `j` is the least index above which `x` and `y` vanish, then `x j` and `y j` are
not both `0`. -/
lemma IsTopIndex.ne_zero_or_ne_zero (h_top : IsTopIndex x y j) (hx : x ≠ 0) :
    x j ≠ 0 ∨ y j ≠ 0 := by
  by_contra! h_zero
  have h_from (b : Fin (n + 1)) (hb : j ≤ b) : x b = 0 ∧ y b = 0 := by
    obtain rfl | h_lt := hb.eq_or_lt
    exacts [h_zero, h_top.1 b h_lt]
  cases j using Fin.cases with
  | zero => exact hx (funext fun b ↦ (h_from b b.zero_le).1)
  | succ i =>
    exact i.castSucc_lt_succ.not_ge (h_top.2 fun b hb ↦ h_from b (castSucc_lt_iff_succ_le.1 hb))

/-- Suppose that whenever `μ`, `μ'` are the coefficients at an index of a common vector of the flags
of `P` and `P'`, they are so at the next index. Then coefficients at `j` are coefficients at every
`l ≥ j`. -/
lemma PairOccursInColumnsAt.of_le
    (h_step : ∀ i : Fin n,
      PairOccursInColumnsAt P P' μ μ' i.castSucc → PairOccursInColumnsAt P P' μ μ' i.succ)
    (h_start : PairOccursInColumnsAt P P' μ μ' j) (hjl : j ≤ l) :
    PairOccursInColumnsAt P P' μ μ' l := by
  induction l using Fin.induction with
  | zero => rwa [Fin.le_zero_iff.1 hjl] at h_start
  | succ i ih =>
    obtain rfl | h_lt := hjl.eq_or_lt
    exacts [h_start, h_step i (ih (le_castSucc_iff.2 h_lt))]

/-- If every linear form `m` that kills the columns of index below `j` of `P` and `P'` takes the
same value on `μ` times column `j` of `P` and `μ'` times column `j` of `P'`, then some vector lies
in the span of the columns of index at most `j` of both `P` and `P'`, with coefficients `μ`, `μ'` at
`j`. -/
lemma pairOccursInColumnsAt_of_forall_mul_vecMul_eq [Fintype ι]
    (h_forms : ∀ m : ι → F, (∀ b < j, (m ᵥ* P) b = 0) → (∀ b < j, (m ᵥ* P') b = 0) →
      μ * (m ᵥ* P) j = μ' * (m ᵥ* P') j) : PairOccursInColumnsAt P P' μ μ' j := by
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_mulVec_eq_of_annihilator P P' (Set.Iio j) (Set.Iio j)
    (Pi.single j μ) (Pi.single j μ') fun m hm hm' ↦ by simpa [mul_comm] using h_forms m hm hm'
  exact ⟨x, y, hxy, by simp [hx], by simp [hy],
    fun b hb ↦ by simp [hx b hb.not_gt, hy b hb.not_gt, hb.ne']⟩

/-- Let `w` vanish up to the index `i` and `x` above it. The vector `cons 0 (init x)` is `x` shifted
up by one index, so only one term remains in the sum of the products `w (b + 1) * x b`. -/
lemma dotProduct_cons_zero_init {R : Type*} [CommRing R] {w x : Fin (n + 1) → R} {i : Fin n}
    (hw : ∀ b < i.succ, w b = 0) (hx : ∀ b > i.castSucc, x b = 0) :
    w ⬝ᵥ cons 0 (init x) = x i.castSucc * w i.succ := by
  rw [dotProduct, sum_univ_succ, cons_zero, mul_zero, zero_add,
    Fintype.sum_eq_single i fun b hb ↦ ?_, cons_succ, init, mul_comm]
  obtain h_lt | h_gt := hb.lt_or_gt
  · simp [hw b.succ (succ_lt_succ_iff.2 h_lt)]
  · simp [init, hx b.castSucc (castSucc_lt_castSucc_iff.2 h_gt)]

end New

/-!
## Moving common vectors up the flags over `E`

Here `f = frameImage 1` is the frame `(e₁, …, e_ϱ, z)` and `γ f = frameImage γ` its image under the
rational element `γ`. The predicate `PairOccursAt γ` is `PairOccursInColumnsAt` for these two
matrices.
-/

namespace New.Filling
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.Set _root_.Set
open scoped _root_.Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}

/-- One step up the flags of the frame `f = (e₁, …, e_ϱ, z)`, the basis vectors at the indices
`𝔰.besselFrame`, and of its image `γ f`. Let the characters of the rational element `γ` agree:
`S.unipotentChar` takes equal values on rational `u`, `u'` in the unipotent group `besselU` with
`u γ = γ u'`. Suppose that `f x = γ f y` for coordinates `x`, `y` that vanish above `j` and equal
`μ`, `μ'` at `j`. Then `f x' = γ f y'` for some `x'`, `y'` that vanish above `j + 1` and equal `μ`,
`μ'` at `j + 1`. -/
lemma pairOccursAt_succ (h_agree : S.CharsAgree γ) {μ μ' : E} (j : Fin 𝔰.ϱ)
    (h_occurs : PairOccursAt γ μ μ' j.castSucc) : PairOccursAt γ μ μ' j.succ := by
  obtain ⟨x, y, hxy, rfl, rfl, h_above⟩ := h_occurs
  have hx : ∀ b ≥ j.succ, x b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).1
  have hy : ∀ b ≥ j.succ, y b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).2
  -- It suffices that every form `m` that kills `f b` and `γ f b` for `b ≤ j` takes the same value
  -- on `μ f (j + 1)` and `μ' γ f (j + 1)`. These values are sums over the shifted coordinates.
  refine pairOccursInColumnsAt_of_forall_mul_vecMul_eq fun m hm hm' ↦ ?_
  rw [← dotProduct_cons_zero_init hm hx, ← dotProduct_cons_zero_init hm' hy]
  -- Two elements of `E` are equal once `ψf` agrees on all their multiples by `t : E`.
  refine (algebraMap E (𝔸f E)).injective (eq_of_forall_ψf_mul_eq
    (denseRange_algebraMap_finAdele.eq fun t ↦ ?_))
  -- `v` represents the form `m ᵥ* γ`, so `γ *ᵥ v` represents `m`.
  obtain ⟨v, hv⟩ := exists_star_vecMul_eq S.ratGram (m ᵥ* γ)
  have hγv : star (γ *ᵥ v) ᵥ* S.ratGram = m ᵥ* 1 := by
    rw [star_mulVec, vecMul_vecMul, ← U.form_mul_inv_eq, ← vecMul_vecMul, hv]
    simp
  -- The Eichler maps `u` along `r • x` and `w` along `r • y` lie in `besselU`; the factor `r`
  -- cancels the constants in the character. As `x`, `y` give the same vector, `u * γ = γ * w`.
  let r : E := S.M * S.deltaE * -t
  obtain ⟨u, hu, hu_sum, hu_eichler⟩ := exists_mem_besselU_eq_eichlerMap j.succ x r hγv hx hm
  obtain ⟨w, hw, hw_sum, hw_eichler⟩ := exists_mem_besselU_eq_eichlerMap j.succ y r hv hy hm'
  have h_comm : u * γ = γ * w := by
    ext : 2
    simp [hu_eichler, hw_eichler, hxy, ext_iff_mulVec, U.form_mulVec_mulVec, ← mulVec_mulVec,
      frameImage_mulVec γ.val.val, eichlerMap_mulVec, mulVec_sub, mulVec_add, mulVec_smul]
  -- So the agreement of the characters at `u` and `w` is the claim.
  have coeHom_apply (c : Circle) : Circle.coeHom c = c := rfl
  have h_char (z : S.G E) (d : E) (hz : simpleRootSum z = r * d) :
      S.unipotentChar (S.ratToFin z) = ψf E (algebraMap E (𝔸f E) t * algebraMap E (𝔸f E) d) := by
    simp [hz, r, unipotentChar, ideleM, selfDualChar, ratToFin, simpleRootSum_adelicToFin,
      ← map_mul, mul_assoc, Nat.Prime.ne_zero, coeHom_apply]
  exact Circle.ext ((h_char u _ hu_sum).symm.trans
    ((h_agree u hu w hw h_comm).trans (h_char w _ hw_sum)))

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, they are the coefficients of a common vector at every index
`l ≥ j`. -/
lemma CharsAgree.pairOccursAt_mono (h_agree : S.CharsAgree γ) {μ μ' : E}
    {j l : Fin (𝔰.ϱ + 1)} (h_occurs : PairOccursAt γ μ μ' j) (hjl : j ≤ l) :
    PairOccursAt γ μ μ' l :=
  PairOccursInColumnsAt.of_le (pairOccursAt_succ h_agree) h_occurs hjl

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, then `μ μ̄ = μ' μ̄'`. -/
lemma CharsAgree.mul_star_eq_of_pairOccursAt (h_agree : S.CharsAgree γ) {μ μ' : E}
    {j : Fin (𝔰.ϱ + 1)} (h_occurs : PairOccursAt γ μ μ' j) :
    μ * star μ = μ' * star μ' := by
  -- The vector at the last index has norm `-N μ μ̄` in one frame and `-N μ' μ̄'` in the other.
  obtain ⟨x, y, hxy, rfl, rfl, -⟩ : PairOccursAt γ μ μ' 𝔰.top :=
    h_agree.pairOccursAt_mono h_occurs j.le_last
  rw [mul_comm, star_mul_last_eq_of_frameImage_eq hxy, mul_comm]

/-- Let the characters of `γ` agree, and let a common vector, with coordinates `x` in the frame `f`
and `y` in `γ f`, have the top index `j` (the least index above which `x` and `y` vanish). Then
`x j` and `y j` have the same norm. -/
lemma CharsAgree.mul_star_eq_of_isTopIndex (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y)
    (h_top : IsTopIndex x y j) : x j * star (x j) = y j * star (y j) :=
  h_agree.mul_star_eq_of_pairOccursAt ⟨x, y, hxy, rfl, rfl, h_top.1⟩

/-- Let `γ` satisfy `S.CharsAgree γ`. Let `x ≠ 0` and `y` be the coordinates of one vector in the
frames `frameImage 1` and `frameImage γ`, with top index `j`. Then `x j * star (x j) ≠ 0`. -/
lemma CharsAgree.mul_star_ne_zero_of_isTopIndex (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0)
    (h_top : IsTopIndex x y j) : x j * star (x j) ≠ 0 := by
  obtain hxj | hyj : x j ≠ 0 ∨ y j ≠ 0 := h_top.ne_zero_or_ne_zero hx
  · exact mul_ne_zero hxj (star_ne_zero.2 hxj)
  · rw [h_agree.mul_star_eq_of_isTopIndex hxy h_top]
    exact mul_ne_zero hyj (star_ne_zero.2 hyj)

end New.Filling

/-!
## Common vectors of two frames modulo a place above `M`

For an element of the stabilizer of the lattice whose reduction agrees (`New.Filling.Agrees`), the
coefficients at one index of a common vector of the two flags modulo a place `w` above `M` are also
the coefficients at the next index of some common vector, and so up to the last index. Here `M` is
the product of the two level primes, and a place above `M` is a pair of a chosen place and a Boolean
that is true for its conjugate.
-/

/-! ## The cell rank of a term whose characters agree -/

namespace New.Filling
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.Set _root_.Set
open scoped _root_.Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}

/-- Let the characters of `γ` agree, and let `j` be the least index from which on one pair `(ζ, 1)`
with `ζ ζ̄ = 1` occurs as the coefficients of a common vector at all indices. Then a nonzero common
vector, with coordinates `x` in the frame `f` and `y` in `γ f`, has nonzero coordinates in both
frames at some index `l ≥ j`. -/
lemma CharsAgree.exists_coords_ne_zero_of_common_vector (h_agree : S.CharsAgree γ) {j : ℕ}
    (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j) {x y : Fin (𝔰.ϱ + 1) → E}
    (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0) :
    ∃ l : Fin (𝔰.ϱ + 1), j ≤ l.val ∧ x l ≠ 0 ∧ y l ≠ 0 := by
  -- Let `l` be the top index of the vector. Scale the pair at `l` to `(ζ, 1)`; it occurs at all
  -- higher indices.
  obtain ⟨l, h_top⟩ := exists_isTopIndex x y
  have h_norm : x l * star (x l) = y l * star (y l) := h_agree.mul_star_eq_of_isTopIndex hxy h_top
  have h_ne : x l * star (x l) ≠ 0 := h_agree.mul_star_ne_zero_of_isTopIndex hxy hx h_top
  have hyl : y l ≠ 0 := left_ne_zero_of_mul (h_norm.symm.trans_ne h_ne)
  let ζ : E := (y l)⁻¹ * x l
  have h_pair : PairOccursAt γ ζ 1 l :=
    ⟨(y l)⁻¹ • x, (y l)⁻¹ • y, by rw [mulVec_smul, mulVec_smul, hxy], rfl,
      inv_mul_cancel₀ hyl, fun b hb ↦ by simp [h_top.1 b hb]⟩
  have hζ : ζ * star ζ = 1 := by simpa using h_agree.mul_star_eq_of_pairOccursAt h_pair
  have h_from : NormOnePairOccursFrom l.val γ :=
    ⟨ζ, hζ, fun _ ha ↦ h_agree.pairOccursAt_mono h_pair ha⟩
  exact ⟨l, h_least.2 h_from, left_ne_zero_of_mul h_ne, hyl⟩

/-- Let the characters of `γ` agree: `S.unipotentChar` takes equal values on rational unipotent `u`,
`u'` with `u γ = γ u'`. Let `f = (e₁, …, e_ϱ, z)` be the frame. Let `j` be the least index such that
one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs as the coefficients of a vector common to the flags of `f`
and of `γ f` at all indices from `j` on. The matrix `S.frameProducts γ` has the entries
`h(f_a, γ f_b)`, where `h` is the hermitian form of the space, with Gram matrix `S.ratGram`. If
`j ≤ 𝔰.ϱ`, the leading minor of order `j` of this matrix is nonzero. -/
lemma CharsAgree.leadingMinor_ne_zero (h_agree : S.CharsAgree γ) {j : Fin (𝔰.ϱ + 2)}
    (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) (hj : j.val ≤ 𝔰.ϱ) :
    leadingMinor (S.frameProducts γ) j ≠ 0 := by
  -- Otherwise some `y ≠ 0` vanishes from `j` on and is killed by the first `j` rows.
  intro h_det
  obtain ⟨y, hy_ne, hy⟩ : ∃ y ≠ 0, paddedLeading j (S.frameProducts γ) *ᵥ y = 0 :=
    exists_mulVec_eq_zero_iff.2 (det_paddedLeading.trans h_det)
  have h_rows (a : Fin (𝔰.ϱ + 1)) (ha : a.val < j.val) : (S.frameProducts γ *ᵥ y) a = 0 := by
    simpa [paddedLeading, ha, mulVec, dotProduct] using congrFun hy a
  have h_above (a : Fin (𝔰.ϱ + 1)) (ha : j.val ≤ a.val) : y a = 0 := by
    simpa [paddedLeading, ha.not_gt, mulVec, dotProduct] using congrFun hy a
  -- The remaining rows kill `y` too. For any `w`, some vector shared by `f` and `γ⁻¹ f` has the
  -- coordinates `star w` from `j` on; its pairing with `y` is a multiple of `y 𝔰.top = 0`.
  have h_products : S.frameProducts γ *ᵥ y = 0 := by
    refine dotProduct_eq_zero _ fun w ↦ ?_
    obtain ⟨Y, X, hX, hYX⟩ := exists_frameImage_eq_of_normOnePairOccursFrom h_least.1.inv (star w)
    have h_pair : star X ⬝ᵥ S.frameProducts γ *ᵥ y = -(S.N * star (Y 𝔰.top) * y 𝔰.top) := by
      simpa [star_mulVec_dotProduct] using
        congrArg (star · ⬝ᵥ y) (frameProducts_mulVec_of_frameImage_eq hYX)
    rw [h_above 𝔰.top hj, mul_zero, neg_zero] at h_pair
    rw [← h_pair, dotProduct_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ha | ha := lt_or_ge a.val j.val
    · simp [h_rows a ha]
    · simp [hX a ha]
  -- So `γ f y` lies in the span of the frame `f`, although `y` vanishes from `j` on.
  obtain ⟨x, hxy⟩ := exists_frameImage_eq_of_frameProducts_mulVec_eq_zero h_products
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy_ne (frameImage_mulVec_eq_zero_iff.1 (by simpa using hxy.symm))
  obtain ⟨l, hl, -, hyl⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least hxy hx
  exact hyl (h_above l hl)

/-- Let the characters of `γ` agree, and let `S.termDisc γ = 0`, which says that the spans of the
frame `f` and of `γ f` share a nonzero vector. Then `γ` has a cell rank `j`. That is, for one `ζ`
with `ζ ζ̄ = 1` the flags of `f` and of `γ f` share a vector with coefficients `ζ`, `1` at each
index from `j` on; the leading minor of order `j` of the matrix `S.frameProducts γ` of hermitian
products `h(f_a, γ f_b)` is nonzero; and `j ≤ ϱ`. -/
lemma CharsAgree.exists_hasCellRank (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0) :
    ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j γ := by
  -- Take the least index `j` from which a norm-one pair occurs; the condition from `ϱ + 1` on is
  -- empty, as no index reaches it.
  have h_empty : NormOnePairOccursFrom (𝔰.ϱ + 1) γ :=
    ⟨1, by simp, fun a ha ↦ absurd a.isLt ha.not_gt⟩
  obtain ⟨j, h_least⟩ : ∃ j : ℕ, IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j :=
    ⟨_, Nat.isLeast_find ⟨_, h_empty⟩⟩
  -- The two frames share a nonzero vector, so `j ≤ ϱ`.
  obtain ⟨x, y, hy, hxy⟩ := termDisc_eq_zero_iff_exists.1 h_disc
  have hx : x ≠ 0 := fun h ↦ hy (frameImage_mulVec_eq_zero_iff.1 (by rw [← hxy, h, mulVec_zero]))
  obtain ⟨l, hl, -⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least hxy hx
  have hj : j ≤ 𝔰.ϱ := hl.trans l.is_le
  exact ⟨⟨j, by lia⟩, h_least.1, h_agree.leadingMinor_ne_zero h_least hj, by simp [hj, h_disc]⟩

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.TermStructure
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The structure of a term

An element `γ` gives two frames, with the spans `A⁺` and `γ A⁺`, and two isotropic spaces `A` and
`γ A` with the intersection `I_γ`. This file describes `A⁺_γ = A⁺ + γ A⁺`, its radical and its
orthogonal complement, which modulo `I_γ` is isometric to `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` by the map
`framePerpToX₀`. For an element that agrees and has `gr(γ) = 0` it proves that `A = A_{≤j} ⊕ I_γ`
and `γ A = γ A_{≤j} ⊕ I_γ` for `j = n - 1 - rk I_γ`, and that `j` is the cell rank of `γ`. It also
shows that `I_{u γ u'} = u I_γ` for `u`, `u'` in the unipotent group `U₀`, and that agreement
depends only on the double coset `U₀ γ U₀`. Finally it defines the set `Γ*` (`remainingTerms`) of
the terms that are left for the estimate of the second moment.

Here `n = ϱ + 1`, the frame is `e_1, …, e_{n-1}, z_N` (indexed from `0` in the code), `A` is spanned
by `e_1, …, e_{n-1}`, `A⁺ = A + E z_N`, and `A_{≤j}` is spanned by the first `j` vectors of the
frame. The space has rank `r` and `A^⊥ / A = X₀ ⊥ E z_N` with `X₀` of rank `k`. For `y` orthogonal
to `A` and `γ A` the classes of `y` and `γ⁻¹ y` are `y₀ + λ' z_N` and `y₀' + λ z_N`. A pair
`(μ, μ')` occurs at an index `a` if the two frames share a vector with coefficients `μ`, `μ'` at `a`
and `0` above `a`. In names, `_one` and `_coe` after a word for a span, as in `isotropicSpan_one`
and `flagSpan_coe`, refer to the frames `e_•` and `γ e_•`. The hypothesis `HasPrimitiveRoot5040 E`
says that `E` contains a primitive root of unity of order `5040`.

Notions from other files:
* `linkIsometry γ` is the link isometry `Υ_γ` of `X₀ ⊥ E z⁺` with `y₀ + λ z⁺ ↦ y₀' + λ' z⁺`.
* `termDisc γ` is `gr(γ) = |δ_n|² - N² |δ_{n-1}|²` for the leading minors `δ_j` of the matrix
  `frameProducts γ` of products of the two frames.
* `CharsAgree γ` (`γ` agrees) says that the character `unipotentChar` takes the same value at
  rational `u`, `u'` in `U₀` whenever `u γ = γ u'`.
* `HasCellRank j γ` says that one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs at all indices `a ≥ j`
  (`NormOnePairOccursFrom j γ`), that `δ_j ≠ 0`, and that `j = n` exactly when `gr(γ) ≠ 0`.

## Relation to the literature

See `New.Spanning.Unfolding.Climbing` for related work.
-/

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

/-- For an injection `e`, a vector `v` is a combination of the columns of `P` with indices in the
range of `e` if and only if it is a combination of all columns of `P` whose coefficients vanish
outside that range. -/
lemma mem_colSpan_submatrix {F m n n' : Type} [Field F] [Fintype n] [Fintype n']
    {P : Matrix m n F} {e : n' → n} (he : Injective e) {v : m → F} :
    v ∈ colSpan (P.submatrix id e) ↔
      ∃ x : n → F, (∀ a : n, a ∉ Set.range e → x a = 0) ∧ P *ᵥ x = v := by
  have h_sum (x : n → F) (hx : ∀ a ∉ Set.range e, x a = 0) :
      P.submatrix id e *ᵥ (x ∘ e) = P *ᵥ x :=
    funext fun i ↦ Fintype.sum_of_injective e he _ _ (fun a ha ↦ by simp [hx a ha]) fun _ ↦ rfl
  refine ⟨?_, fun ⟨x, hx, hv⟩ ↦ ⟨x ∘ e, (h_sum x hx).trans hv⟩⟩
  rintro ⟨c, rfl⟩
  have h_zero (a : n) (ha : a ∉ Set.range e) : extend e c 0 a = 0 := extend_apply' c _ a ha
  exact ⟨extend e c 0, h_zero, by rw [← h_sum _ h_zero, extend_comp he, mulVecLin_apply]⟩

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ γ' : S.G E}
  {y : 𝔰.BesselIndex → E} {v : 𝔰.κ → E}

/-! ### The sum of the two frames and its orthogonal complement -/

lemma mem_commonIsotropic_iff :
    y ∈ commonIsotropic γ ↔ y ∈ isotropicSpan 1 ∧ y ∈ isotropicSpan γ.val.val :=
  Submodule.mem_inf

lemma commonIsotropic_le_isotropicSpan_one (γ : S.G E) : commonIsotropic γ ≤ isotropicSpan 1 :=
  inf_le_left

lemma commonIsotropic_le_isotropicSpan_coe (γ : S.G E) :
    commonIsotropic γ ≤ isotropicSpan γ.val.val :=
  inf_le_right

/-! ### The flags of the two frames and the cell rank -/

omit [CMType E] in
/-- The vectors of `M A_{≤j}`, the span of the first `j` vectors of the frame `M e_•`, are the
combinations of that frame whose coefficients vanish from the index `j` on. -/
lemma mem_flagSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E} {j : Fin (𝔰.ϱ + 2)} :
    y ∈ flagSpan M j ↔ ∃ x : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x a = 0) ∧ frameImage M *ᵥ x = y := by
  simp only [flagSpan, mem_colSpan_submatrix (castLE_injective j.is_le), range_castLE,
    Set.mem_ofPred_eq, not_lt]

omit [CMType E] in
/-- The vectors of `M A = ⟨M e_1, …, M e_ϱ⟩` are the combinations of the frame
`M e_1, …, M e_ϱ, M z_N` whose last coefficient vanishes. -/
lemma mem_isotropicSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E} :
    y ∈ isotropicSpan M ↔ ∃ x : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ frameImage M *ᵥ x = y := by
  have h_range (a : Fin (𝔰.ϱ + 1)) : a ∉ Set.range castSucc ↔ a = 𝔰.top := by
    rw [Set.mem_range, exists_castSucc_eq, not_ne_iff]
  simp only [isotropicSpan, mem_colSpan_submatrix (castSucc_injective 𝔰.ϱ), h_range, forall_eq]

/-- A vector with the coefficients `x` in the frame `e_1, …, e_ϱ, z_N` and `x'` in its image under
`γ` lies in `I_γ = A ∩ γ A` if one of its coefficients at `z_N` and `γ z_N` vanishes, because the
two coefficients have the same norm. -/
lemma frameImage_mulVec_mem_commonIsotropic {x x' : Fin (𝔰.ϱ + 1) → E}
    (hxx' : frameImage 1 *ᵥ x = frameImage γ *ᵥ x') (h_top : x 𝔰.top = 0 ∨ x' 𝔰.top = 0) :
    frameImage 1 *ᵥ x ∈ commonIsotropic γ := by
  have h_norm : star (x 𝔰.top) * x 𝔰.top = star (x' 𝔰.top) * x' 𝔰.top :=
    star_mul_last_eq_of_frameImage_eq hxx'
  obtain ⟨hx, hx'⟩ : x 𝔰.top = 0 ∧ x' 𝔰.top = 0 := by
    obtain h | h := h_top <;> simp_all
  exact mem_commonIsotropic_iff.2
    ⟨mem_isotropicSpan.2 ⟨x, hx, rfl⟩, mem_isotropicSpan.2 ⟨x', hx', hxx'.symm⟩⟩

omit [CMType E] in
/-- Let `I` be a subspace of `M A = ⟨M e_1, …, M e_ϱ⟩` and let `j ≤ ϱ`. Suppose that `I` contains
vectors with any given coefficients in the frame `M e_1, …, M e_ϱ, M z_N` at the indices from `j`
on, the last coefficient being `0`. Then `M A = M A_{≤j} + I`, where `M A_{≤j}` is spanned by the
first `j` vectors of that frame. -/
lemma flagSpan_sup_eq_isotropicSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E}
    {j : Fin (𝔰.ϱ + 2)} {I : Submodule E (𝔰.BesselIndex → E)} (hj : j.val ≤ 𝔰.ϱ)
    (hI : I ≤ isotropicSpan M)
    (h_coeff : ∀ x : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 → ∃ x' : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x' a = x a) ∧ frameImage M *ᵥ x' ∈ I) :
    flagSpan M j ⊔ I = isotropicSpan M := by
  refine le_antisymm (sup_le (fun w hw ↦ ?_) hI) fun w hw ↦ ?_
  · obtain ⟨x, hx, rfl⟩ := mem_flagSpan.1 hw
    exact mem_isotropicSpan.2 ⟨x, hx 𝔰.top hj, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_isotropicSpan.1 hw
    obtain ⟨x', hx', h_mem⟩ := h_coeff x hx
    rw [← sub_add_cancel x x', mulVec_add]
    exact Submodule.add_mem_sup
      (mem_flagSpan.2 ⟨x - x', fun a ha ↦ sub_eq_zero.2 (hx' a ha).symm, rfl⟩) h_mem

/-- Let a norm-one pair occur for `γ` from the index `j ≤ ϱ`: for one `ζ` with `ζ ζ̄ = 1`, the frame
`e_1, …, e_ϱ, z_N` and its image under `γ` share a vector with the leading coefficients `ζ` and `1`
at each index from `j` on. Then `γ A = γ A_{≤j} + I_γ`, where `A = ⟨e_1, …, e_ϱ⟩`,
`A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
lemma _root_.GRHReadable.New.NormOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j.val γ) (hj : j.val ≤ 𝔰.ϱ) :
    flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ := by
  refine flagSpan_sup_eq_isotropicSpan hj (commonIsotropic_le_isotropicSpan_coe γ) fun x hx ↦ ?_
  obtain ⟨w, x', hx', h_shared : frameImage 1 *ᵥ w = frameImage γ *ᵥ x'⟩ :=
    exists_frameImage_eq_of_normOnePairOccursFrom h_occurs x
  refine ⟨x', hx', ?_⟩
  rw [← h_shared]
  exact frameImage_mulVec_mem_commonIsotropic h_shared (.inr ((hx' 𝔰.top hj).trans hx))

/-- Let a norm-one pair occur for `γ` from the index `j ≤ ϱ`: for one `ζ` with `ζ ζ̄ = 1`, the frame
`e_1, …, e_ϱ, z_N` and its image under `γ` share a vector with the leading coefficients `ζ` and `1`
at each index from `j` on. Then `A = A_{≤j} + I_γ`, where `A = ⟨e_1, …, e_ϱ⟩`,
`A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
lemma _root_.GRHReadable.New.NormOnePairOccursFrom.flagSpan_one_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j.val γ) (hj : j.val ≤ 𝔰.ϱ) :
    flagSpan 1 j ⊔ commonIsotropic γ = isotropicSpan 1 := by
  refine flagSpan_sup_eq_isotropicSpan hj (commonIsotropic_le_isotropicSpan_one γ) fun x hx ↦ ?_
  -- Apply the norm-one pair that occurs for `γ⁻¹`, then move the shared vector by `γ`.
  obtain ⟨w, x', hx', h_inv : frameImage 1 *ᵥ w = frameImage (γ⁻¹ : S.G E) *ᵥ x'⟩ :=
    exists_frameImage_eq_of_normOnePairOccursFrom h_occurs.inv x
  have h_shared : frameImage 1 *ᵥ x' = frameImage γ *ᵥ w := by
    rw [frameImage_mulVec _ w, h_inv, frameImage_mulVec (γ⁻¹ : S.G E) x']
    simp [mulVec_mulVec]
  exact ⟨x', hx', frameImage_mulVec_mem_commonIsotropic h_shared (.inl ((hx' 𝔰.top hj).trans hx))⟩

/-! ### The action of the unipotent group -/

/-! ### The terms that remain -/

/-- `γ` lies in `Γ*` (`S.remainingTerms`) exactly when `S.termDisc γ ≠ 0`, or `S.CharsAgree γ`,
`S.termDisc γ = 0` and `isotropicSpan 1 ≠ isotropicSpan γ`. -/
lemma mem_remainingTerms_iff :
    γ ∈ S.remainingTerms ↔ S.termDisc γ ≠ 0 ∨ S.CharsAgree γ ∧ S.termDisc γ = 0 ∧
      isotropicSpan 1 ≠ isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :=
  Iff.rfl

omit [CMType E] in
lemma flagSpan_zero (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) : flagSpan M 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_flagSpan.1 hy
  rw [show x = 0 from funext fun a ↦ hx a (Nat.zero_le a), mulVec_zero]

/-- Let `Γ*` = `S.remainingTerms` be the set of rational `γ` with `S.termDisc γ ≠ 0`, or with
`S.CharsAgree γ`, `S.termDisc γ = 0` and `A ≠ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. Here
`S.termDisc γ = |δ_{ϱ+1}|² - N²|δ_ϱ|²`, where the `δ_i` are the leading minors of the matrix of
hermitian products of the vectors `e_1, …, e_ϱ, z_N` with their images under `γ`; `z_N` is a vector
of norm `-N`. Suppose `NormOnePairOccursFrom 0 γ` holds: for one `ζ` with `ζ ζ̄ = 1`, the flags
spanned by these vectors and by their images share, at every index, a vector with leading
coefficients `ζ` and `1`. Then `γ ∉ Γ*`. A shared vector gives `S.termDisc γ = 0`, and `A = γ A`,
since both equal `I_γ = A ∩ γ A`. -/
lemma _root_.GRHReadable.New.NormOnePairOccursFrom.notMem_remainingTerms
    (h_occurs : NormOnePairOccursFrom 0 γ) :
    γ ∉ S.remainingTerms := by
  rw [mem_remainingTerms_iff]
  rintro (h_disc | ⟨-, -, h_ne⟩)
  · obtain ⟨ζ, -, h_pairs⟩ := h_occurs
    obtain ⟨x, x', hxx' : frameImage 1 *ᵥ x = frameImage γ *ᵥ x', -, hx' : x' 0 = 1, -⟩ :=
      h_pairs 0 le_rfl
    have hx'_ne : x' ≠ 0 := fun h ↦ by simp [h] at hx'
    exact h_disc (termDisc_eq_zero_iff_exists.2 ⟨x, x', hx'_ne, hxx'⟩)
  · have h_one : flagSpan 1 0 ⊔ commonIsotropic γ = isotropicSpan 1 :=
      NormOnePairOccursFrom.flagSpan_one_sup_commonIsotropic (j := 0) h_occurs 𝔰.ϱ.zero_le
    have h_coe : flagSpan γ 0 ⊔ commonIsotropic γ = isotropicSpan γ :=
      NormOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic (j := 0) h_occurs 𝔰.ϱ.zero_le
    rw [flagSpan_zero, bot_sup_eq] at h_one h_coe
    exact h_ne (h_one.symm.trans h_coe)

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Size
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The orbit bound: a bound for a block of amplitudes; the second moment of a set of terms

Let `S : New.Filling E 𝔰` be filling data. The block `New.Filling.amplitudeSum S side T c s c'` is
the sum of the amplitudes of the rational elements of `T` that lie over the classes `c`, `c'` with
reduction `s` in `New.Filling.ResidueGL S`. The argument `side : New.FullOrCut` selects the full or
the cut Bessel functions. Write `ν` for `New.Filling.unipotentCovolume S`, the covolume of the
unipotent group of a class, `d₁` for `New.Filling.identitySecondMoment S` and `b` for the size
parameter `S.b ≥ 1`. The file defines the second moment of a family of blocks and proves that its
square root is subadditive. Its main result bounds the norm of a single block by ν times the sum of
the orbit bounds of the near orbits.

## Main definitions and results

* `New.Filling.secondMoment A Ω`: for a family of blocks `A c s c'`, the sum of the squared norms of
  the blocks with `s ∈ Ω`, divided by `ν²`.
* `New.Filling.secondMoment_sub_cut_le`: the second moment of the difference between the blocks of
  `U` and those for the cut functions is at most `b⁻⁴⁰` times `identitySecondMoment`.
* `New.Filling.enorm_integral_besselKernel_le`: the bound for one term on the open cell, from the
  bound `New.BesselSystem.enorm_integral_pairKernel_cut_le` for a family of real points.
* `New.Filling.enorm_amplitudeSum_le_orbitBound_top`: the bound for a block when
  `New.Filling.termDisc` vanishes nowhere on `T`; it rests on a change of weight
  (`New.Filling.hasSum_amplitudeSum_of_cutoff`) and the bound for one term.
* `New.Filling.enorm_amplitudeSum_le_orbitBound`: one bound for a stable set of terms of one cell
  rank `j` (`New.Filling.HasCellRank`), none of cell rank `0` over the block. Terms with large
  `New.Filling.termDiscNorm` use the open cell, the others are summed by
  `New.Filling.tsum_amplitudeMajorant_orbit_le`.
* `New.Filling.enorm_amplitudeSum_le_tsum_termSize`: a cut block of a stable subset of
  `New.Filling.remainingTerms` is at most `ν` times the sum of the sizes of its near
  representatives.

Notions from other files:
* `New.Filling.termsOver`: The rational γ such that h_c⁻¹ γ h_c' is integral and has reduction s,
  where h_c is the representative of the class c.
* `New.Filling.ResidueGL`: The finite group of reductions, a product of general linear groups over
  the residue fields at the chosen places.
* `New.Filling.termDisc`: The element 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|² of E, formed from the last two
  leading minors of the matrix of products between the frame and its image under γ; N = S.N.
* `New.Filling.IsNear`: Some archimedean point y has both y and γ⁻¹ y among the boxed points;
  `New.Filling.IsNearRepresentative` says also that γ is the chosen element of its orbit.
* `New.Filling.IsAdmissible`: The standing hypotheses on the filling data, mostly size inequalities
  between its parameters.

## Relation to the literature

See `New.Spanning.RemainingTerms.Sum` for related work.
-/

/-!
## Second moment of a set of terms and transfer to cut Bessel functions

The second moment `New.Filling.secondMoment` sums the squared norms of the blocks, divided by `ν²`.
-/

section SecondMoment

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type*}
  {S : Filling E 𝔰} [NormedAddCommGroup V]

/-- The blocks (sums of amplitudes over two classes and a reduction) of a set `T` of rational
elements are the sums of the blocks of `T ∩ Uᶜ` and of `T ∩ U`. -/
lemma amplitudeSum_eq_inter_compl_add_inter [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T U : Set (S.G E)) {side : FullOrCut} :
    S.amplitudeSum side T = S.amplitudeSum side (T ∩ Uᶜ) + S.amplitudeSum side (T ∩ U) := by
  funext c s c'
  have h_union : T ∩ S.termsOver c s c' =
      (T ∩ Uᶜ ∩ S.termsOver c s c') ∪ (T ∩ U ∩ S.termsOver c s c') := by grind
  simp only [Pi.add_apply, amplitudeSum, tsum_congr_set_coe _ h_union]
  exact (summable_amplitude ..).tsum_union_disjoint (by grind) (summable_amplitude ..)

end New.Filling

end SecondMoment

/-!
## Bound for a block of amplitudes of a stable set

The norm of a block is bounded under `New.Filling.IsAdmissible`, for the cut Bessel functions
(`New.FullOrCut.cut`) and a set `T` stable under the unipotent group on both sides
(`New.Filling.IsStable`).
-/

section SizeOfBlocks

open _root_.DoubleCoset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.ENNReal

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {T : Set (S.G E)}

variable [S.IsAdmissible]

variable [HasPrimitiveRoot5040 E]

/-- Write `D_l(γ)` for the leading minors of the matrix of products of the frame with its image
under `γ`, `𝗀 = |D_{ϱ+1}|² - N² |D_ϱ|²`, and `f` for the number of infinite places. Let `T` be
stable under the rational unipotent group on both sides, with all elements of cell rank `j`, and
with no element of cell rank `0` over `(c, s, c')`. Then the cut block is at most the covolume
`ν = unipotentCovolume` times a sum over the near terms `γ` that are the chosen element of their
double coset `U⁰_c γ U⁰_c'` under the frame-fixing unipotent groups. The summand is
`orbitBound j x`, an explicit constant depending on `j` times `x ^ (-k / 2)`, at
`x = maxGauge j c c' γ`. This is the larger of the norm `termDiscNorm` of `𝗀` and
`N ^ f * minorNorm j`, divided by the lattice indices `isotropicRowsIndex j` at `h_c⁻¹ γ h_c'` and
at its inverse. The sum is empty, and the block is `0`, unless `s` agrees: integral unipotent `u`,
`u'` whose reductions satisfy `u s = s u'` have the same value of the character `unipotentChar`. -/
lemma enorm_amplitudeSum_le_orbitBound (hT : S.IsStable T) {j : Fin (𝔰.ϱ + 2)}
    (h_cell : ∀ γ ∈ T, S.HasCellRank j γ) {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes}
    (h_not_rank_zero : ∀ γ ∈ T ∩ S.termsOver c s c', ¬S.HasCellRank 0 γ) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤
      ∑' γ : {γ ∈ T ∩ S.termsOver c s c' | S.Agrees s ∧ S.IsNearRepresentative c c' γ},
        ENNReal.ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ)) := by
  classical
  -- On the set `K` of terms where the norm of `𝗀` exceeds `N ^ f * minorNorm j` use the open cell;
  -- off `K` use Schur's test.
  by_cases! hs : ¬S.Agrees s
  · simp [amplitudeSum_eq_zero_of_not_agrees, hT, hs]
  let bound (γ : S.G E) : ℝ≥0∞ :=
    if S.IsNearRepresentative c c' γ then .ofReal
      (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ))
    else 0
  let K : Set (S.G E) := {γ | S.N ^ numInfPlaces E * S.minorNorm j γ < S.termDiscNorm γ}
  have K_stable : S.IsStable K := by
    simp +contextual [IsStable, K, minorNorm, termDiscNorm,
      frameDisc_frameGram_inv_mul_mul_of_mem_besselU,
      leadingMinor_frameGram_besselU_mul]
  have on_stable : S.IsStable (T ∩ K) := fun u hu u' hu' γ ↦
    and_congr (hT u hu u' hu' γ) (K_stable u hu u' hu' γ)
  have off_stable : S.IsStable (T ∩ Kᶜ) := fun u hu u' hu' γ ↦
    and_congr (hT u hu u' hu' γ) (K_stable u hu u' hu' γ).not
  have disc_ne (γ : S.G E) (hγ : γ ∈ K) : S.termDisc γ ≠ 0 := fun h_zero ↦ hγ.out.not_ge <| by
    rw [show S.termDiscNorm γ = 0 by simp [termDiscNorm, h_zero], minorNorm]
    positivity
  have on_K : ‖S.amplitudeSum .cut (T ∩ K) c s c'‖ₑ ≤
      ∑' γ : ↥(T ∩ K ∩ S.termsOver c s c'), bound γ := by
    refine (enorm_amplitudeSum_le_orbitBound_top on_stable (fun γ hγ ↦ disc_ne γ hγ.2) c s c').trans
      (ENNReal.tsum_le_tsum fun ⟨γ, ⟨hγT, hγK⟩, _⟩ ↦ ?_)
    -- A term with `𝗀 ≠ 0` has the top cell rank, where the indices are `1`.
    have h_ne : S.termDisc γ ≠ 0 := disc_ne γ hγK
    obtain rfl : j = ⊤ := by grind [HasCellRank]
    simp [bound, (h_cell γ hγT).maxGauge_eq, isotropicRowsIndex_top, hγK.out.le]
  have off_K : ‖S.amplitudeSum .cut (T ∩ Kᶜ) c s c'‖ₑ ≤
      ∑' γ : ↥(T ∩ Kᶜ ∩ S.termsOver c s c'), bound γ :=
    enorm_amplitudeSum_le_of_termDiscNorm_le off_stable (fun γ hγ ↦ h_cell γ hγ.1)
      (fun γ hγ ↦ not_lt.1 hγ.2) fun γ ⟨⟨hγT, _⟩, hγ_over⟩ ↦ h_not_rank_zero γ ⟨hγT, hγ_over⟩
  calc
    _ ≤ ∑' γ : ↥(T ∩ Kᶜ ∩ S.termsOver c s c' ∪ T ∩ K ∩ S.termsOver c s c'), bound γ := by
      rw [amplitudeSum_eq_inter_compl_add_inter T K,
        ENNReal.summable.tsum_union_disjoint (by grind) ENNReal.summable]
      exact (enorm_add_le ..).trans (add_le_add off_K on_K)
    _ ≤ ∑' γ : ↥(T ∩ S.termsOver c s c'), bound γ := tsum_mono_subtype bound (by grind)
    _ = _ := by
      rw [_root_.tsum_subtype _ bound,
        _root_.tsum_subtype _ fun γ ↦
          ENNReal.ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ))]
      -- Both sums agree, as `s` agrees and `bound` vanishes unless `IsNearRepresentative` holds.
      exact tsum_congr fun γ ↦ by grind [indicator]

/-- For a function `f` on the rational elements, the amplitude sum `S.amplitudeSum side T c s c'` is
the sum over `i` of the amplitude sums `S.amplitudeSum side (T ∩ f ⁻¹' {i}) c s c'` of the
fibres. -/
lemma hasSum_amplitudeSum_fibre {side : FullOrCut} {ι : Type} (f : S.G E → ι) (c : S.Classes)
    (s : S.ResidueGL) (c' : S.Classes) :
    HasSum (fun i : ι ↦ S.amplitudeSum side (T ∩ f ⁻¹' {i}) c s c')
      (S.amplitudeSum side T c s c') := by
  refine ((summable_amplitude ..).hasSum.tsum_fiberwise
    fun γ : ↥(T ∩ S.termsOver c s c') ↦ f γ).congr_fun fun i ↦ ?_
  -- Both sides sum the amplitudes over the same set of terms, written in two ways.
  have h_set : {γ | f γ = i ∧ γ ∈ T ∧ γ ∈ S.termsOver c s c'} =
      T ∩ f ⁻¹' {i} ∩ S.termsOver c s c' := by grind
  simp [amplitudeSum, ← tsum_image, _root_.tsum_subtype, Set.image, h_set]

/-- For a function `f` on the rational elements, the norm of the cut amplitude sum
`S.amplitudeSum .cut T c s c'` is at most the sum over `i` of the norms of the cut amplitude sums of
the fibres `T ∩ f ⁻¹' {i}` at the same `c`, `s`, `c'`. -/
lemma enorm_amplitudeSum_le_tsum_fibre {ι : Type} (f : S.G E → ι) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤ ∑' i : ι, ‖S.amplitudeSum .cut (T ∩ f ⁻¹' {i}) c s c'‖ₑ := by
  grw [← (hasSum_amplitudeSum_fibre f c s c').tsum_eq, enorm_tsum_le_tsum_enorm]

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- Every element of `Γ* = S.remainingTerms` has a cell rank, namely `S.cellRank γ`. -/
lemma hasCellRank_cellRank_of_mem {γ : S.G E} (hγ : γ ∈ S.remainingTerms) :
    S.HasCellRank (S.cellRank γ) γ := by
  obtain h_disc | ⟨h_agree, h_disc, -⟩ := mem_remainingTerms_iff.1 hγ
  · exact (hasCellRank_last h_disc).hasCellRank_cellRank
  · obtain ⟨j, hj⟩ := h_agree.exists_hasCellRank h_disc
    exact hj.hasCellRank_cellRank

/-- **Size.** Let `S` be admissible filling data of shape `𝔰` over a CM field `E` with a primitive
root of unity of order 5040. The set `Γ* = S.remainingTerms` consists of the rational `γ` with
`𝗀(γ) = S.termDisc γ ≠ 0`, and of those with `𝗀(γ) = 0` that move the isotropic space `⟨e₁, …, e_ϱ⟩`
and for which the unipotent character takes the same value at unipotent `u`, `u'` with `u γ = γ u'`.
Let `T ⊆ Γ*` be stable under the rational unipotent group on both sides, and fix classes `c`, `c'`
and a reduction `s`. The norm of the cut block is at most the covolume `unipotentCovolume` times the
sum of the sizes of the near representatives. These are the terms of `T` over the block that are
near, are the chosen element of their orbit `U⁰_c γ U⁰_c'` and have a cell rank `j ≤ ϱ + 1`,
provided `s` agrees; otherwise there are none. -/
theorem enorm_amplitudeSum_le_tsum_termSize (hT : S.IsStable T) (h_sub : T ⊆ S.remainingTerms)
    (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤
      ∑' γ : S.nearRepresentativesOver T c s c',
        .ofReal (S.unipotentCovolume * S.termSize c c' γ) := by
  -- Sort the terms by their cell rank and bound each part.
  let size (γ : S.G E) : ℝ≥0∞ := .ofReal (S.unipotentCovolume * S.termSize c c' γ)
  grw [enorm_amplitudeSum_le_tsum_fibre S.cellRank c s c', ← ENNReal.tsum_fiberwise _
    fun γ : S.nearRepresentativesOver T c s c' ↦ S.cellRank γ]
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  let part : Set (S.G E) := T ∩ S.cellRank ⁻¹' {j}
  have h_stable : S.IsStable part := by
    intro u hu u' hu' γ
    have h_iff (i : Fin (𝔰.ϱ + 2)) : S.HasCellRank i (u⁻¹ * γ * u') ↔ S.HasCellRank i γ :=
      S.isStable_hasCellRank i u hu u' hu' γ
    have cellRank_eq : S.cellRank (u⁻¹ * γ * u') = S.cellRank γ := by
      simp only [cellRank, h_iff]
    simp [part, cellRank_eq, hT u hu u' hu' γ]
  have h_cell : ∀ γ ∈ part, S.HasCellRank j γ := by
    rintro γ ⟨hγT, rfl : S.cellRank γ = j⟩
    exact hasCellRank_cellRank_of_mem (h_sub hγT)
  have h_not_rank_zero : ∀ γ ∈ part ∩ S.termsOver c s c', ¬S.HasCellRank 0 γ := by
    rintro γ ⟨⟨hγT, -⟩, -⟩ h_zero
    exact h_zero.normOnePairOccursFrom.notMem_remainingTerms (h_sub hγT)
  grw [enorm_amplitudeSum_le_orbitBound h_stable h_cell h_not_rank_zero]
  -- The terms in this bound are near representatives of `T` with cell rank `j`.
  let near : Set (S.G E) :=
    {γ ∈ part ∩ S.termsOver c s c' | S.Agrees s ∧ S.IsNearRepresentative c c' γ}
  have near_mem (γ : near) : (γ : S.G E) ∈ S.nearRepresentativesOver T c s c' := by
    obtain ⟨γ, ⟨⟨hγT, -⟩, hγ_over⟩, hs, h_nearRep⟩ := γ
    exact ⟨⟨hγT, hγ_over⟩, hs, h_nearRep, hasCellRank_cellRank_of_mem (h_sub hγT)⟩
  have near_rank (γ : near) : S.cellRank γ = j := by
    obtain ⟨γ, ⟨⟨-, h_rank⟩, -⟩, -⟩ := γ
    exact h_rank
  let incl (γ : near) : (fun γ : S.nearRepresentativesOver T c s c' ↦ S.cellRank γ) ⁻¹' {j} :=
    ⟨⟨γ, near_mem γ⟩, near_rank γ⟩
  have incl_injective : incl.Injective := fun γ γ' h ↦ by grind
  calc
    _ = ∑' γ : near, size γ := tsum_congr fun γ ↦ by simp only [size, termSize, near_rank γ]
    _ ≤ _ := tsum_comp_le_tsum_of_injective incl_injective fun γ ↦ size γ.1

end New.Filling

end SizeOfBlocks
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Sum
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The remaining terms: a bound for their sum

Size, gain and count are combined: pairs of terms that do not lie in the same link class contribute
at most `b ^ (-k f) 𝒟_id`, and pairs in the same link class gain the norm of the places at which the
block meets.

* `New.Filling.sum_termSize_mul_le`: sets of near pairs, one for each two classes, with
  `τ ^ (l + 6) D η ^ (-k) ≤ B` contribute at most `τ B` in all. Here `l` is the corank of the common
  lattice, the gain `η` is such that `(d η)²` is at most the product of the two gauges for the
  discriminant `d` of that lattice, and `D` bounds the second moments of both cell ranks.
* `New.Filling.sum_termSize_mul_not_inSameLinkClass_le`: pairs with different links, or with equal
  links and `𝗀 = 0`, contribute at most `b ^ (-k f) 𝒟_id`.
* `New.Filling.sum_termSize_mul_inSameLinkClass_le`: pairs with equal links and `𝗀 ≠ 0` over blocks
  that meet at places of total norm at least `z` contribute at most `(b ^ (2 f) / z) ^ k 𝒟_main`.
* `New.Filling.secondMoment_remainingTerms_le`, `New.Filling.linkSecondMoment_le_of_le_meetNorm`:
  the resulting bounds for the second moment of the remaining terms.

Here `b = S.b` is the scale, `M = S.M` the congruence level, `k = 𝔰.k` and `n = 𝔰.n` are sizes of
the shape, `f` is the number of infinite places, `τ = S.tailScale = b ^ (k f / 4)` is the number
whose powers may be lost, `𝗀 = S.termDisc`, `𝒟_id = S.identitySecondMoment` and
`𝒟_main = S.mainSecondMoment`.

Notions from other files:
* `S.cellRank γ`: the cell rank of a rational element `γ`, the index of its cell.
* `S.termsOver c s c'`: the rational elements that are integral in the position given by the classes
  `c`, `c'` and have reduction `s`; the triple `(c, s, c')` is called a block.
* `S.IsNearPairOverAgreeingBlock c c' q`: both terms of `q` are near, are the chosen elements of
  their orbits, have a cell rank, and lie over one block `(c, s, c')` whose `s` agrees
  (`S.Agrees s`).
* `S.pairDiscriminant c c' γ γ'`: the discriminant of the common lattice `L₁₂` of two terms, a
  lattice in `commonLink γ γ'`; its corank is `k - finrank E (commonLink γ γ')`.
* `S.termSize c c' γ`: the bound `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)` for the orbit of `γ`, with the
  second moment `D_j = S.cellRankSecondMoment j`, the gauge `G = S.levelGauge j c c' γ` and
  `n_p = S.pairCountScale`.

## Relation to the literature

The second moment of the Poincaré series expands over pairs of rational elements congruent mod `M`.
Discriminant gains, lattice counts and a weighted Schur test show that degenerate terms and pairs
with different links are negligible, and that the remaining terms shrink where frames meet mod `M`,
which isolates the main term. Discarding small cells and off-diagonal terms of Petersson-type and
relative trace formulas by congruences and counts is known in the literature. Related work:
Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; Kowalski–Saha–Tsimerman, Local
spectral equidistribution for Siegel modular forms, 2012; Blomer, Density theorems for GL(n), 2023.
-/

open _root_.ENNReal _root_.Fin _root_.GRHReadable.Finset _root_.Finset _root_.Module

namespace New.Filling

/-- Let `E` be a CM field with a primitive root of unity of order 5040, and let `S` be data of the
filling theorem over `E` that satisfy the standing hypotheses `S.IsAdmissible`. Let `T`, `T'` be
subsets of `Γ* = S.remainingTerms` that are stable, that is, invariant on both sides under the
rational points of the Bessel unipotent group. The product of the norms of the sums of the
amplitudes of their terms over `(c, s, c')` is at most the sum, over a near representative of `T`
and one of `T'`, of the square of the covolume `S.unipotentCovolume` times the product of the two
sizes.

A rational point `γ` lies over `(c, s, c')` if `h_c⁻¹ γ h_c'` (`h_c = S.classRep c`) is integral
with reduction `s`. Its amplitude is the integral over the archimedean points `y` of
`β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^*`, where `β_c = S.classCutoff c` and `W` is the cut Bessel
function, the Bessel function times a cutoff in the length `besselLength` at each infinite place. A
near representative of `T` over `(c, s, c')` is a `γ ∈ T` over `(c, s, c')` that is near (some
archimedean point `y` and `γ⁻¹ y` are both reduced and of bounded size, `S.boxedPoints`), is the
chosen element of its double coset under the groups `S.classUnipotent₀` and has a cell rank; there
are none unless `S.Agrees s`. The size `S.termSize c c' γ` is `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)`,
where `j = S.cellRank γ` is the index of the cell of `γ`, `D_j = S.cellRankSecondMoment j`,
`G = S.levelGauge j c c' γ` is its gauge, `n_p = S.pairCountScale` and `τ = S.tailScale`. -/
lemma enorm_amplitudeSum_mul_le_oai {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c c' : S.Classes} {T T' : Set (S.G E)}
    (hT : S.IsStable T) (hT' : S.IsStable T')
    (h_sub : T ⊆ S.remainingTerms) (h_sub' : T' ⊆ S.remainingTerms) {s : S.ResidueGL} :
    ‖S.amplitudeSum .cut T c s c'‖ₑ * ‖S.amplitudeSum .cut T' c s c'‖ₑ ≤
      ∑' q : S.nearRepresentativesOver T c s c' × S.nearRepresentativesOver T' c s c',
        .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2) := by
  grw [enorm_amplitudeSum_le_tsum_termSize hT h_sub,
    enorm_amplitudeSum_le_tsum_termSize hT' h_sub']
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_prod]
  refine ENNReal.tsum_le_tsum fun ⟨p, p'⟩ ↦ le_of_eq ?_
  have h_size : 0 ≤ S.termSize c c' p := by
    unfold termSize orbitBound
    positivity
  simp only [ofReal_mul S.unipotentCovolume_pos.le, ofReal_pow S.unipotentCovolume_pos.le,
    ofReal_mul h_size]
  ring

end New.Filling
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Filling.enorm_amplitudeSum_mul_le_oai := @GRHReadable.New.Filling.enorm_amplitudeSum_mul_le_oai
