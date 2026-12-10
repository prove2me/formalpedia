-- Prove2me | Definitions.hex_64.hex_0e.Def_GRHReadableT026
-- name    : GRHReadableT026
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:11:39.17479+00:00
-- url     : https://prove2.me/theorems/640ecc61-02d6-571d-9601-5ea4abbbf83f
-- title:
--   Definitions bundle GRHReadableT026 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 113 declarations of that development: 39 definitions, 1 inductive type or structure, 10 instances and 63 theorems. The definitions and types are `GRHReadable.New.CMLattice.multiplier`, `GRHReadable.New.CMLattice.sections`, `GRHReadable.New.CMLattice.translatedYThetaCube`, `GRHReadable.New.CMLattice.twistedTranslate`, `GRHReadable.New.CMLattice.Λ`, `GRHReadable.New.CMLattice.θ`, `GRHReadable.New.Fock.glOp`, `GRHReadable.New.IsLieChart`, `GRHReadable.New.IsPrimitiveMatrix`, `GRHReadable.New.Variety.BallBase`, `GRHReadable.New.Variety.BallFibre`, `GRHReadable.New.Variety.GU`, `GRHReadable.New.Variety.LineStage`, `GRHReadable.New.Variety.PadicTest.algFunctor`, `GRHReadable.New.Variety.PadicTest.tilt`, `GRHReadable.New.Variety.TorsionCoeff.HasLineFormula`, `GRHReadable.New.Variety.TorsionCoeff.cupClass`, `GRHReadable.New.Variety.TorsionCoeff.etaAt`, `GRHReadable.New.Variety.TorsionCoeff.etaTensor`, `GRHReadable.New.Variety.TorsionCoeff.lineBasis`, `GRHReadable.New.Variety.TorsionCoeff.lineDegree`, `GRHReadable.New.Variety.TorsionCoeff.onElements`, `GRHReadable.New.Variety.TorsionCoeff.tateAction`, `GRHReadable.New.Variety.abelianDim`, `GRHReadable.New.Variety.compatibleRootsOfUnity`, `GRHReadable.New.Variety.etaClass`, `GRHReadable.New.Variety.etaTensorClass`, `GRHReadable.New.Variety.kummerSeq`, `GRHReadable.New.Variety.locallyZero`, `GRHReadable.New.Variety.projLine.cocycle`, `GRHReadable.New.Variety.projLine.rowUnit`, `GRHReadable.New.Variety.projLineAlong`, `GRHReadable.New.Variety.tateGen`, `GRHReadable.New.Variety.tateModule`, `GRHReadable.New.Variety.tateRoot`, `GRHReadable.New.colLattice`, `GRHReadable.New.colSpan`, `GRHReadable.New.preimageLattice`, `GRHReadable.New.stdRatPoints`, `GRHReadable.New.taylorVia`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.IdeleModulus`, `Lib.Adelic.Unitary.ComponentsAndBlockSums`, `Lib.Adelic.Unitary.Defs`, `Lib.Adelic.Witt.WittTheorem`, `Lib.CM.Sigma.Basic`, `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.HeckeCharacter.Basic`, `Lib.ClassField.Places.Ideles`, `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Etale.DenseSubfunctors`, `Lib.Cohomology.Etale.RelativeChains`, `Lib.Cohomology.PointClass.NoetherNormalization`, `Lib.Cohomology.ProjectiveLine.ChernClass`, `Lib.Cohomology.TorsionTheories`, `Lib.GaloisRep.Hilbert90.TameActions`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Geometry.GeometricPoints`, `Lib.General.LinearAlgebra.HermiteForm`, `Lib.General.LinearAlgebra.IntegralLattices`, `Lib.General.Measure.HaarModulus`, `Lib.General.NumberTheory.SUnitsAndClassNumber`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.PadicComparison.Descent.TestCovers`, `Lib.PadicComparison.Duality.LineIntegration`, `Lib.Shimura.AbelianScheme.TangentCoordinates`, `Lib.Shimura.Uniformisation.AdelicFrames`, `Lib.Shimura.Uniformisation.HolomorphicFamilies`, `Lib.Weil.Fock.Basic`.
--
--   **Imports.** It imports the bundles `GRHReadableT013`, `GRHReadableT014`, `GRHReadableT016`, `GRHReadableT017`, `GRHReadableT018` and `GRHReadableT021` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT035`, `GRHReadableT036`, `GRHReadableT037`, `GRHReadableT038`, `GRHReadableT039`, `GRHReadableT040`, `GRHReadableT041` and `GRHReadableT042`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fd.hex_3b.Def_GRHReadableT013
import Definitions.hex_2b.hex_b9.Def_GRHReadableT014
import Definitions.hex_60.hex_ea.Def_GRHReadableT016
import Definitions.hex_8f.hex_d6.Def_GRHReadableT017
import Definitions.hex_e6.hex_a9.Def_GRHReadableT018
import Definitions.hex_50.hex_11.Def_GRHReadableT021

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic unitary groups over a CM field: levels, hermitian spaces, lattices and mass

This file defines unitary groups over the adeles of a CM field `E`, with signs `s` at the infinite
places. `New.Gf` is the finite adelic unitary group of the identity form, `New.stdLevel` is its
integral subgroup K_0, and `New.G` is the product G_∞ × G_f. A level is an open subgroup of K_0.
Given a CM type of `E` (`CMType E`, which fixes a complex embedding at each infinite place), a
hermitian space with a point is a form J over E together with an adelic matrix x such that xᴴJx is
diag(s) at the infinite places and 1 at the finite ones; it yields a rational subgroup and a
lattice. The mass is defined for the standard space, where J = 1 and x = 1.

Notions from earlier files:
* `𝔸 E`, `𝔸f E`: the adeles of `E` and its finite adeles; `Ô E`: the integral finite adeles;
  `toAdele : E →+* 𝔸 E` is the embedding of E in its adeles.
* `LocField w`, `LocInt w`: the completion E_w at a finite place w and its ring of integers;
  `evalAt w` takes a finite adele to its component at w.
* `U J`: the group of invertible matrices g with gᴴJg = J.
* `intGL n O`: the matrices in GL_n(R) that, with their inverses, have entries in the subring O;
  `congruenceGL M e`: those of them whose rows e(i) are congruent to rows of 1 modulo M.
* `star w`: the complex conjugate of a finite place w; w is split (`IsSplit`) if `star w ≠ w`.
  `star` on finite adeles is complex conjugation, and `conjLoc h : E_u →+* E_w` is the map it
  induces when `star u = w`.

## Main definitions and results

* `New.Gf`: the finite adelic unitary group G_f.
* `New.G`: the adelic unitary group G = G_∞ × G_f.
* `New.mass`: the mass of the genus of O_E^l.

## Relation to the literature

Known; see `Lib.Adelic.Unitary.WeakApproximation` and `Lib.Adelic.Witt.IwasawaDecomposition` for
sources.
-/

noncomputable section

section SpaceDefs

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.WithZero _root_.Filter _root_.Valued

namespace New

/-! ### The local and adelic groups -/

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

/-- A level is compact: it is an open, hence closed, subgroup contained in the compact group K_0. -/
lemma IsLevel.isCompact {K : Subgroup (Gf E n)} [h : IsLevel K] : IsCompact (K : Set (Gf E n)) :=
  isCompact_stdLevel.of_isClosed_subset (K.isClosed_of_isOpen h.isOpen) h.le

end

attribute [local simp] G.adeleMatrix

variable (E : Type*) [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-! ### Hermitian spaces with a point -/

variable (n)

variable {E n}

/-- The image of U_n(E), the matrices γ over E with γᴴγ = 1, in the finite adelic unitary group
G_f. -/
abbrev stdRatPoints : Subgroup (Gf E n) := (stdSpace E n).Γf

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

namespace New

open _root_.QuotientGroup _root_.GRHReadable.Matrix _root_.Matrix _root_.Units

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {O : Subring R}

/-- If `O ⊆ R` satisfies `New.IsValuationPair`, the transpose `invTransposeGL g⁻¹` of any
`g ∈ GL n R` is `(kᵀ)⁻¹ * g * k` for some `k` in the subgroup `intGL n O` of integral points. -/
lemma exists_invTransposeGL_inv_eq (hO : IsValuationPair O) (g : GL n R) :
    ∃ k ∈ intGL n O, invTransposeGL g⁻¹ = invTransposeGL k * g * k := by
  -- `invTransposeGL g⁻¹` is the transpose of `g`. In Smith normal form `g = k * d * l` with `d`
  -- diagonal, the transpose is `lᵀ * d * kᵀ = (lᵀ * k⁻¹) * g * (l⁻¹ * kᵀ)`, and `lᵀ * k⁻¹` is the
  -- inverse transpose of `l⁻¹ * kᵀ`.
  obtain ⟨k, hk, l, hl, d, h_smith⟩ := hO.smith_normal_form g.val
  refine ⟨l⁻¹ * transposeGL k, mul_mem (inv_mem hl) ((transposeGL_mem_intGL_iff k).2 hk),
    Units.ext ?_⟩
  simp [invTransposeGL, transposeGL, h_smith, mul_assoc, -coe_units_inv]

/-! ### Gelfand's trick -/

end New

/-!
## Lattices over adelic pairs: indices, column lattices, unitary levels

* `New.IsAdelic`: the properties of `Ô ⊂ 𝔸f` that are used, as a class on `R ⊂ A`.
-/

section AdelicRingDefs

open _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {l m : Type*} {n : Type*} (M N : Matrix m n A)

/-! ### Integral vectors and matrices -/

variable {R M N}

lemma IsIntMatrix.smul {a : A} (ha : a ∈ R) (hM : IsIntMatrix R M) : IsIntMatrix R (a • M) :=
  fun i j ↦ R.mul_mem ha (hM i j)

lemma IsIntMatrix.transpose (hM : IsIntMatrix R M) : IsIntMatrix R Mᵀ :=
  fun i j ↦ hM j i

variable [Fintype n]

lemma IsIntMatrix.mul {N : Matrix n l A} (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) :
    IsIntMatrix R (M * N) :=
  fun i j ↦ R.sum_mem fun k _ ↦ R.mul_mem (hM i k) (hN k j)

variable [DecidableEq n] (R M) (g : Aˣ) [StarRing A] [TopologicalSpace A]

/-! ### Adelic pairs, indices, lattices and levels -/

/-- The R-module spanned by the columns of M. -/
def colLattice : Submodule R (m → A) := (intVectors R n).map (M.mulVecLin.restrictScalars R)

/-- The R-module of vectors v over A such that Mv has entries in R. -/
def preimageLattice : Submodule R (n → A) := (intVectors R m).comap (M.mulVecLin.restrictScalars R)

end New

end AdelicRingDefs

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

/-- The `R`-span of the columns of `M` lies in every `R`-module that contains the columns. -/
lemma colLattice_le {L : Submodule R (m → A)} (h_col : ∀ j : n, M.col j ∈ L) :
    colLattice R M ≤ L := by
  rintro _ ⟨v, hv, rfl⟩
  -- `M *ᵥ v` is the combination of the columns of `M` with the coefficients `v j ∈ R`.
  have h_sum : M *ᵥ v = ∑ j : n, (⟨v j, hv j⟩ : R) • M.col j := by
    ext i
    simp [mulVec, dotProduct, R.smul_def, mul_comm]
  simpa [h_sum] using L.sum_mem fun j _ ↦ L.smul_mem ⟨v j, hv j⟩ (h_col j)

end ColumnLattices

end New

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.HaarModulus
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pushforward of Haar measures, the modulus of GL_n and the generalised index

This file compares Haar measures under pushforward and computes the factors by which maps scale
them. Mathlib's `distribHaarChar A g` is the factor by which `g` scales Haar measure on the additive
group `A`. For a unit `a`, `New.genIndex a` is the inverse of this factor for multiplication by `a`.
For a pair `R ⊆ A` with `New.IsAdelic R`, the indices of column lattices are expressed through
`genIndex` of determinants.

## Main definitions and results

* `New.measure_smul_map_restrict_eq_smul_inv`: the pushforward under a homomorphism of a
  bi-invariant measure restricted to a set `O`, compared with a left invariant measure on the
  target. The condition on `O` is `New.HasStableLifts`.
* `New.inv_distribHaarChar_eq_relIndex_div`: the inverse of the scaling factor is a ratio of
  relative indices of compact open subgroups.
* `New.genIndex`: the generalised index of `a : R`, for a unit the inverse of the factor by which
  `a` scales Haar measure on `R`, and `0` otherwise. Let `O` be a compact open subring and `a ∈ O`
  a unit of `R`. Then it is the cardinality of `O / a O` (`New.genIndex_eq_card`).
* `New.inv_distribHaarChar_GL_eq_genIndex_det`: `g : GL n R` scales Haar measure on `n → R` as
  `det g` does on `R`, if `R` has a compact open subring with the property `New.IsValuationPair`.
* `New.submoduleIndex_colLattice_div`: the ratio of the two indices between the column lattice of
  an invertible matrix and the standard lattice is `genIndex` of the determinant.
* `New.submoduleIndex_colLattice_intVectors`: if the matrix has entries in `R`, the index of its
  column lattice in the standard lattice is `genIndex` of the determinant.

Notions from other files:
* `New.IsValuationPair O`: any two elements `a`, `b` of the ambient ring are `O`-multiples of
  `(1 - e) a + e b` for some idempotent `e` of the subring `O`.
* `New.IsAdelic R`: the subring `R` of `A` is open, compact, stable under `star` and satisfies
  `New.IsValuationPair`, with further properties that are not used here.
-/

/-!
## Units along non-unital ring maps and invertible matrices from spanning sets

`New.unitsMapNonUnital` maps units along a ring map that need not preserve 1.
`New.exists_GL_col_mem_of_span` picks the columns of an invertible matrix from a spanning set.
-/

/-! ## Haar pushforwards and the modulus of a matrix -/

/-!
## Integral matrices, the generalised index and indices of lattices

`New.genIndex a = [R : R ∩ a R] / [a R : R ∩ a R]` for a unit `a` of `A` and a pair `R ⊆ A` with
`New.IsAdelic R`.
`New.colLattice R M` is the `R`-span of the columns of `M`. `New.submoduleIndex L L'` is the index
of `L ⊓ L'` in `L'` (`0` if infinite). `New.IsIntMatrix R M` says that `M` has entries in `R`.

* `New.one_le_genIndex`, `New.genIndex_star`: the index is at least `1` on elements of `R` that are
  units of `A`, and it is invariant under `star`.
-/

section GeneralisedIndex

open _root_.Units _root_.GRHReadable.AddSubgroup _root_.AddSubgroup
open scoped _root_.Pointwise

namespace New

variable {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Integral matrices -/

lemma IsIntMatrix.adjugate {M : Matrix n n A} (hM : IsIntMatrix R M) :
    IsIntMatrix R M.adjugate := by
  let N : Matrix n n R := fun i j ↦ ⟨M i j, hM i j⟩
  have h_adj : N.adjugate.map R.subtype = M.adjugate := R.subtype.map_adjugate N
  simp [← h_adj, IsIntMatrix]

/-! ### The generalised index for an adelic pair -/

/-! ### Indices of lattices -/

end New

end GeneralisedIndex
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.Ideles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite ideles, principal ideles and the class group; finite index of open subgroups

The finite ideles of a number field `K` are the units `(𝔸f K)ˣ` of the finite adeles. They embed in
the units of the adeles `New.𝔸 K`, the pairs of a map `NumberField.InfinitePlace K → ℂ` and a finite
adele, with component `1` at the infinite places. `New.FinPlace K` is the set of finite places, and
`New.LocField v` is the completion at `v`. The file defines principal, local and S-unit ideles and
proves their basic properties. It then relates the finite ideles to fractional ideals and the class
group, and deduces that every open subgroup containing the totally positive elements of `Kˣ` has
finite index.

## Main definitions and results

* `New.principalIdele`, `New.locIdele`, `New.ideleAt`: the principal idele of an element of `Kˣ`,
  the idele with one given component and `1` elsewhere, and the component at a place.
* `New.idelesUnitOff`: the ideles that are units outside `S`; open (`New.isOpen_idelesUnitOff`), and
  compact for `S = ∅` (`New.isCompact_idelesUnitOff_empty`).
* `New.exists_idele_divisor_hom`: the divisor map, with kernel the ideles that are units everywhere.
* `New.exists_idele_classGroup_hom`: a map to the class group whose kernel is `Kˣ` times these
  units.
* `New.exists_sup_idelesUnitOff_eq_top`: for a suitable finite `S`, every idele is a principal idele
  times a unit outside `S`.
* `New.finiteIndex_idele_subgroup_of_isOpen`: an open subgroup that contains the totally positive
  elements of `Kˣ` has finite index.

Notions from other files:
* `New.Ô K`: the integral finite adeles, whose component at every place lies in its ring of
  integers; `New.uniformizer w` is a chosen uniformiser of the completion at `w`.
* `S.unit K` (Mathlib): the `S`-units, the `x` in `Kˣ` of valuation `1` at every finite place
  outside `S`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Finite ideles: principal and local ideles, S-unit ideles, positivity

`New.mem_of_locIdele_mem` and `New.eventually_unramified` rest on
`New.exists_finset_cover_mulSupport_ideleAt`, which comes from the compactness of
`New.idelesUnitOff ∅`.
-/

section Ideles

open _root_.IsDedekindDomain _root_.GRHReadable.Set _root_.Set _root_.Units _root_.IsDedekindDomain.FiniteAdeleRing

namespace New

variable {K : Type*} [Field K] [NumberField K]

/-! ### Principal ideles, local ideles, components and ideles that are units outside `S` -/

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

/-! ### First properties: membership, openness and compactness -/

variable {S a v} {w : FinPlace K}

/-! ### Approximating an idele by finitely many components -/

/-- A homomorphism ψ with open kernel from the finite ideles of K to a commutative group is
trivial on the local units at all but finitely many finite places. -/
lemma eventually_unramified {C : Type*} [CommGroup C] (ψ : (𝔸f K)ˣ →* C) (h_open : ψ.ker.IsOpen) :
    ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ x : (LocField v)ˣ, Valued.v x.val = 1 → ψ (locIdele v x) = 1 := by
  -- a unit idele outside the kernel has a component `≠ 1` in the finite set `T`; for `v ∉ T` the
  -- idele `locIdele v x` has none
  obtain ⟨T, hT⟩ := exists_finset_cover_mulSupport_ideleAt h_open ψ.map_one
  filter_upwards [T.eventually_cofinite_notMem] with v hv x hx
  by_contra h_ne
  obtain ⟨w, hw, hw_ne⟩ : ∃ w ∈ T, ideleAt w (locIdele v x) ≠ 1 := by
    simpa using hT ⟨locIdele_mem_idelesUnitOff hx, h_ne⟩
  exact hw_ne (ideleAt_locIdele_of_ne (ne_of_mem_of_not_mem hw hv) x)

/-! ### Totally positive elements -/

end New

end Ideles

/-!
## Ideles, fractional ideals and the class group

Here `v` is `Valued.v`, the multiplicative valuation of a completion, so the order of an element
at a place is `-log (v _)`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The module of an idele, Haar measure scaling and the norm map on finite adeles

This file studies the module of an idele of a number field `E`, its relation to Haar measure, and
its behaviour under norms. Here `New.𝔸 E` has one copy of `ℂ` for each infinite place. The module
`New.ideleAbs` is therefore the product of the squared norms at the infinite places and of the norms
at the finite places. The generalised index `New.genIndex a` of a finite idele, defined through the
scaling of Haar measure, is the inverse of its module; it is `[Ô : a Ô]` when `a` is integral. For
an extension `L / K` of number fields, the algebra norm `New.adeleNorm` on finite adeles preserves
the module.

## Main definitions and results

* `New.ideleAbs`: the module is multiplicative, and it is a continuous positive character
  (`New.continuous_ideleAbs`, `New.ideleAbs_pos`).
* `New.ideleAbs_toAdele`: the product formula for the diagonal embedding `New.toAdele`, for a
  totally complex `E`.
* `New.finIdeleAbs`: the module `∏ ‖x_w‖` of a finite idele; `New.finIdeleAbs_principalIdele` is the
  finite part of the product formula.
* `New.genIndex_eq_inv_finIdeleAbs`, `New.genIndex_eq_inv_norm`: for a finite idele, or an element
  of `E_wˣ`, the index `New.genIndex` is the inverse of its module.
* `New.map_mulVec_haar_finAdele`, `New.volume_map_mulVec_adele`, `New.volume_map_mul_mul_adele`:
  pushing Haar measure forward along `x ↦ a x` or `x ↦ a x b` divides it by the module of the
  determinant of that map.
* `New.finIdeleAbs_adeleNorm`: the norm keeps the module `New.finIdeleAbs` of a finite idele.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E`, and the subring of those that are integral at
  every finite place.
* `New.FinPlace E`, `New.LocField w`: the finite places of `E` and the completion `E_w`; `w.q` is
  the order of the residue field at `w`, and `w.below K` is the place of a subfield `K` below `w`.
* `New.locIdele w x`: the finite idele with component `x` at `w` and `1` elsewhere.
* `New.idelesUnitOff S`: the finite ideles that are units at all places outside `S`.
* `New.genIndex a`: the inverse of the factor by which multiplication by a unit `a` scales Haar
  measure, and `0` for a non-unit.

## Relation to the literature

Known result: the module of an idele, the product formula and the scaling of Haar measure.

Part of a known result: functoriality of ideles under the norm map, restricted here to the module
and to supports.
-/

/-!
## The module of an idele and the product formula

* `New.ideleAbs_star`, `New.ideleAbs_eq_one_of_mem_unitary`: for a CM field, the module is invariant
  under conjugation, and unitary ideles have module `1`.
-/

/-!
## Scaling of Haar measure by the module

The index `New.genIndex` is first compared with the module. Both are multiplicative, so at a single
place `w` it is enough, by `New.eq_norm_inv_of_uniformizer`, to treat uniformisers, whose index is
the order `w.q` of the residue field.

Conventions: `v` is the multiplicative valuation, `exp (-1)` on uniformisers.
-/

/-!
## The generalised index of a field element

* `New.genIndex_natCast`: for a natural number `k` and a CM field `E` it is `(k ^ r) ^ 2`, with
  `r` the number of infinite places of `E`.
-/

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

/-!
## Preservation of the module by the norm, and local norms

* `New.norm_localNorm`, `New.v_localNorm`: for an idele with one component `y` at `w`
  (`New.locIdele`), the norm at the place below has absolute value `‖y‖` and valuation `v y ^ f`,
  where `f` is the residue degree.

The local statements follow from the global one, which rests on the product formula and the
finiteness of the class group.
-/

section NormAbsValue

open _root_.NumberField _root_.WithZeroMulInt _root_.NumberField.FinitePlace _root_.Algebra _root_.Valued _root_.NumberField.HeightOneSpectrum

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {w : FinPlace L}

/-- Let `f` be the residue degree of `w` over `K`, that is, the residue field orders satisfy
`(w.below K).q ^ f = w.q`. The norm of the idele that is `y` at `w` and `1` elsewhere has
valuation `v y ^ f` at the place below `w` (valuations are written multiplicatively). -/
lemma v_localNorm {f : ℕ} (hf : (w.below K).q ^ f = w.q) (y : (LocField w)ˣ) :
    v (localNorm K w y).val = v y.val ^ f := by
  -- The absolute value at a place is its valuation read in base `q`, and `w.q` is the `f`-th power
  -- of the `q` below; so this is `norm_localNorm`.
  refine (toNNReal_strictMono (one_lt_absNorm_nnreal (w.below K))).injective (NNReal.eq ?_)
  simpa [norm_def, toNNReal_neg_apply, ← hf, ← zpow_natCast, zpow_comm] using norm_localNorm (K := K) y

end New

end NormAbsValue
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Hilbert90.TameActions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hilbert 90 for GL_n and units under tame actions on Artinian, finite or profinite rings

This file gives versions of Hilbert's theorem 90, with congruence conditions, for a ring
endomorphism `σ` of finite order of a finite, Artinian or profinite ring. It proves Hilbert 90 for
`GL n` and for units at level `m`, and the surjectivity of the norm onto fixed units `≡ 1 mod m`.
`New.IsTameAtLevel σ p m` means: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1`
modulo `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
`New.IsProfiniteRing R` means: every sequence `x` has a unique `L` with `x N ≡ L` modulo each
natural number `M ≠ 0`, for `N` in a set of the hyperfilter.
`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` of `δ` in a monoid.

## Main definitions and results

* `New.IsTameAtLevel.hilbert90_gl`, `New.IsTameAtLevel.hilbert90_unit`: a cocycle `≡ 1 mod m` is a
  coboundary of an element `≡ 1 mod m`, for `GL n` and for units.
* `New.IsTameAtLevel.exists_prod_range_pow_apply_eq`: a fixed unit `≡ 1 mod m` is the norm of a unit
  `≡ 1 mod m`.
* `New.IsProfiniteRing.exists_algHom_semiconj`, `New.IsProfiniteRing.finite_quotient_natCast`,
  `New.isTameAtLevel_quotientNatMap`, bundled in
  `New.IsTameAtLevel.exists_algHom_semiconj_quotientNatMap`: a limit map from the finite quotients
  `R ⧸ (N !)` reduces the profinite case to the finite one.

## Relation to the literature

Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence level.
This is done over Artinian, finite or profinite rings, where the action need only be free away from
an invariant element m and have an element of trace one modulo m. Cocycles, coboundaries and units
are congruent to 1 modulo m. Source: A. Speiser 1919;
J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison, A. Rosenberg,
Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the norm on O[γ],
P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013, Lemma 2.2.
-/

section TameDescent

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.MulEquiv _root_.Algebra _root_.Ideal.Algebra

namespace New

variable {R n B V : Type*} [CommRing R] [CommRing B] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {p : ℕ} {m x : R} {θ : B →+* B} [AddCommGroup V] [Module R V]

/-! ### The five conditions of a tame action -/

/-! ### Norms, traces and examples of tame actions -/

/-- If Gal(L/K) is finite, every K-automorphism σ of the field L is tame (`New.IsTameAtLevel`) at
level 1, with exponent the order of σ. -/
lemma isTameAtLevel_gal {K L : Type*} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K))
    [Finite Gal(L/K)] :
    IsTameAtLevel (R := L) σ (orderOf σ) 1 := by
  -- At level `1` the first two conditions are trivial.
  refine ⟨map_one _, ⟨0, by simp⟩, ?_, orderOf_pos σ, ?_⟩
  · -- `(σ : L →+* L) ^ k` acts as `σ ^ k`, and `σ ^ orderOf σ = 1` in `Gal(L/K)`
    ext y
    simp [← AlgEquiv.coe_pow]
  · -- the only prime of the field `L` is `⊥`, so `σ ^ i = 1`, which `0 < i < orderOf σ` excludes
    intro i ⟨hi_pos, hi_lt⟩ P _ h_triv
    have h_id : σ ^ i = 1 := by
      ext y
      simpa [eq_bot_of_prime P, sub_eq_zero, ← AlgEquiv.coe_pow] using h_triv y
    exact absurd h_id (pow_ne_one_of_lt_orderOf hi_pos.ne' hi_lt)

/-! ### Profinite rings -/

/-! ### Passing to finite quotients and descent at a prime -/

/-! ### Hilbert 90 and norms at level `m` -/

end New

end TameDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Hilbert90.UnitaryGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hilbert 90 for unitary groups over profinite rings and for finite ideles

This file proves Hilbert 90 for the unitary group over a profinite ring, with a congruence modulo
`m`. On the way it constructs fixed units in `O[X]/Q`
(`New.exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow`) and orthonormal frames fixed by `τ` for
invertible hermitian matrices (`New.exists_fixed_orthonormal_frame`). It also proves Hilbert 90 for
the finite ideles of `L`, for an automorphism `σ` of `L/K` acting through `New.adeleMap`. This
follows from Galois descent for the semilinear map `x ↦ u * σ x`, together with the fact that two of
its fixed points have a common divisor that is again fixed.

The main results `New.exists_fixed_orthonormal_frame` and `New.unitary_hilbert90_at_level` share
these hypotheses: `New.IsProfiniteRing O` (`O` is profinite); `New.IsTameAtLevel τ p 0`, which says
that `τ ^ p = 1`, `0 < p` and some element has trace `1`; `τ` commutes with `star` and fixes `c`,
and `c - star c` is a unit.

The lemmas before them concern the polynomial `X * (-w) ^ k`, for an inverse `w` of `1 + m X` modulo
`Q`, and endomorphisms of `O[X]/Q`; they state their own hypotheses.

## Main definitions and results

* `New.unitary_hilbert90_at_level`: Hilbert 90 for the unitary group, with a congruence modulo `m`.
* `New.hilbert90_finite_idele`: Hilbert 90 for the finite ideles, for an automorphism of `L/K`.

Notions from other files:
* `New.IsTameAtLevel σ p m`: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1` modulo
  `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
* `New.IsProfiniteRing R`: every sequence has a unique limit modulo each natural number `M ≠ 0`,
  along the hyperfilter.

## Relation to the literature

Known; see `Lib.GaloisRep.Hilbert90.TameActions` for sources.
-/

/-!
## Hilbert 90 for unitary groups over profinite rings
-/

/-!
## Hilbert 90 for finite ideles

`New.hilbert90_finite_idele` is Hilbert's Theorem 90 for the finite adeles of `L` and an
automorphism `σ` of `L/K`, acting through `New.adeleMap`. It follows from Galois descent for the
semilinear map `x ↦ u * σ x`, together with the fact that two of its fixed points have a common
divisor that is again fixed.
-/

section IdeleHilbert90

open _root_.AlgEquiv _root_.Valued

namespace New

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] {σ : Gal(L/K)} {u : 𝔸f L}

/-- Hilbert's Theorem 90 for finite ideles. Let `σ ∈ Gal(L/K)` have order `n`, and let the finite
adele `u` of `L` have norm `∏_{i < n} σ ^ i u = 1`. Then `u * σ c = c` for some invertible finite
adele `c`. -/
lemma hilbert90_finite_idele [NumberField K]
    (hu : ∏ i ∈ Finset.range (orderOf σ), adeleMap (↑(σ ^ i) : L →+* L) u = 1) :
    ∃ c : 𝔸f L, IsUnit c ∧ u * adeleMap (σ : L →+* L) c = c := by
  -- By Galois descent `1` lies in the `L`-span of the solutions of `u * σ c = c`. Any two solutions
  -- have a common divisor that is a solution, so a single solution divides `1`.
  let τ : 𝔸f L →ₛₗ[(σ : L →+* L)] 𝔸f L :=
    { toFun x := u * adeleMap σ x
      map_add' x y := by rw [map_add, mul_add]
      map_smul' r x := by simp [Algebra.smul_def, mul_left_comm] }
  -- `τ^[n] x = (∏ i < n, σ ^ i u) * σ ^ n x`; for `n = orderOf σ` this is `x`, by `hu`.
  have τ_order (x : 𝔸f L) : τ^[orderOf σ] x = x := by
    simp [τ, iterate_mul_apply, adeleMap_gal_pow, aut_one, hu]
  -- Descent (`σ` is tame at level `1`) at the prime `⊥` of the field `L`.
  obtain ⟨r, hr, h_span⟩ :=
    (isTameAtLevel_gal σ).exists_smul_mem_span_fixedPoints τ τ_order ⊥ one_ne_zero
  -- Every element of the span of the solutions is divisible by a solution.
  have divisible (x : 𝔸f L) (hx : x ∈ Submodule.span L (Function.fixedPoints τ)) :
      ∃ c : 𝔸f L, c ∣ x ∧ u * adeleMap σ c = c := by
    induction hx using Submodule.span_induction with
    | mem c hc => exact ⟨c, dvd_rfl, hc⟩
    | zero => exact ⟨0, dvd_refl 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha_dvd, ha⟩ := hx
      obtain ⟨b, hb_dvd, hb⟩ := hy
      obtain ⟨c, hca, hcb, hc⟩ := exists_dvd_dvd_mul_adeleMap_eq ha hb
      exact ⟨c, dvd_add (hca.trans ha_dvd) (hcb.trans hb_dvd), hc⟩
    | smul r x _ hx =>
      obtain ⟨c, hc_dvd, hc⟩ := hx
      exact ⟨c, dvd_smul_of_dvd r hc_dvd, hc⟩
  have one_mem : (1 : 𝔸f L) ∈ Submodule.span L (Function.fixedPoints τ) := by
    simpa [smul_smul, Ideal.mem_bot.not.mp hr] using h_span (r⁻¹ • 1)
  obtain ⟨c, hc_dvd, hc⟩ := divisible 1 one_mem
  exact ⟨c, isUnit_of_dvd_one hc_dvd, hc⟩

end New

end IdeleHilbert90
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

section QuasiReflection

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing

namespace New

variable {R n k : Type*} [DecidableEq k] [CommRing R] [Fintype n] [DecidableEq n]
  (O : Subring R) (X : Matrix n k R) [StarRing R] {J : Matrix n n R}

/-- The submodule of R^n spanned by the columns of the matrix X. -/
abbrev colSpan [Fintype k] : Submodule R (n → R) := X.mulVecLin.range

/-- The matrix X has entries in the subring O and a left inverse with entries in O. -/
def IsPrimitiveMatrix : Prop := IsIntMatrix O X ∧ ∃ L : Matrix k n R, IsIntMatrix O L ∧ L * X = 1

end New

end QuasiReflection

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

section WittAdelic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField

namespace New

variable {E n k : Type*} [Field E] [NumberField E] [IsCMField E]
variable [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]

/-- A square matrix is primitive over the subring `O` (it and some left inverse have entries in `O`)
iff it is invertible and both it and its inverse have entries in `O`. -/
lemma isPrimitiveMatrix_iff {R : Type*} [CommRing R] {O : Subring R} {g : Matrix n n R} :
    IsPrimitiveMatrix O g ↔ ∃ x ∈ intGL n O, x.val = g := by
  constructor
  · -- a left inverse `L` of a square matrix is its inverse: `g` is the inverse of the unit `L`
    rintro ⟨hg, L, hL, hLg⟩
    exact ⟨(Units.mkOfMulEqOne L g hLg)⁻¹, mem_intGL.2 ⟨hg, hL⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx_int, hx_inv_int⟩ := mem_intGL.1 hx
    exact ⟨hx_int, ↑x⁻¹, hx_inv_int, x.inv_mul⟩

end New

end WittAdelic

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
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.ComponentsAndBlockSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Components of unitary adelic points at places; sums and moves of hermitian spaces

Elements of the finite adelic unitary group `New.Gf` of a CM field are studied through their
components `g.atPlace w`. The component at `w̄` is determined by the one at `w`, and is `1` exactly
when that one is, so supports have the form `S ∪ S̄`. Elements are cut along the idempotent
`New.idem` of a set of places. A hermitian space with a point `New.Space E n s` is a matrix `J` over
`E` together with `x` in `GL n (𝔸 E)` such that `xᴴ J x` is the diagonal matrix of the signs `s` at
infinity and `1` at the finite places.

## Main definitions and results

* `New.Gf.componentOn`: keeps the components at `S ∪ S̄` and replaces the others by `1`.
* `New.Gf.exists_supportedOn_mul_trivialOn`: splitting into a part supported on `S ∪ S̄` and one
  trivial there.
* `New.Gf.mem_of_stdLevel_le_of_supportedOn_le`: `New.stdLevel` and the elements supported at one
  pair `w, w̄` generate the group.
* `New.range_ofSplitPlace`, `New.ofSplitPlaces`: elements with prescribed components at split
  places.
* `New.U.sum`, `New.G.sum`, `New.Space.sum`: block diagonal sums.
* `New.G.neg`, `New.Space.neg`: passing from signs `s` to `-s` (and from `J` to `-J`).
* `New.signedSpace`: the standard space with matrix `diag(s)`.

Notions from other files:
* `New.idem`: The finite adele with component 1 at the places of a set and 0 elsewhere.
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄.
* `New.G`: The adelic unitary group G = G_∞ × G_f (an element `g` has adelic matrix `g.adeleMatrix`)
  for signs s at the infinite places and the identity matrix at the finite places.
* `New.stdForm`: The diagonal adelic matrix that is diag(s) at infinity and 1 at the finite places.
-/

noncomputable section

/-!
## Components at sets of places and elements at split places

Conventions: `star` is complex conjugation, on places too; `New.Gf.supportedOn` is the subgroup
trivial outside `S ∪ S̄` and `New.Gf.trivialOn` the one trivial on `S`; `New.localIntGL` is
`GL_n(O_w)`, and `New.stdLevel` is the subgroup of `New.Gf` of integral matrices with integral
inverse.
-/

namespace New

open _root_.GRHReadable.New.Gf _root_.NumberField _root_.Filter _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MonoidHom _root_.MonoidHom

section ComponentsAtPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

variable [IsCMField E] (S : Set (FinPlace E)) {g k : Gf E n} {u : FinPlace E} (w : FinPlace E)

lemma _root_.GRHReadable.Set.Finite.conjClosure (hS : S.Finite) : S.conjClosure.Finite := hS.union hS.star

/-! ### Integrality and supports in the unitary group -/

/-! ### The part supported on `S ∪ S̄`, and generation by local elements -/

end ComponentsAtPlaces

end New

/-!
## Constructions on hermitian spaces with a point

Negation of spaces and the standard spaces need an element of norm `-1` in the integral finite
adeles (`New.Weil.normNegOne`), which exists under the hypothesis `New.HasPrimitiveRoot5040`: the
field contains a primitive root of unity of order `5040`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Sigma.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication

Let `L` be a period pair with lattice Λ, Weierstrass function ℘ and invariants g₂, g₃. The sigma
function `PeriodPair.σ` is built as an odd theta function for the form H(l, z) = (π/A)·l̄·z, where A
is the area of Λ; it differs from the classical sigma function by a factor exp(cz²). Its addition
formula and the description of the theta functions for twice the form give the duplication formula
of σ and the classical facts on ℘.

## Main definitions and results

* `New.IsAppellHumbert.theta_eq_zero_iff_mem_lattice`, `New.IsAppellHumbert.deriv_theta_ne_zero`,
  `New.IsAppellHumbert.thetaSpace_two_eq_span_pair`: a theta function f ≠ 0 for (H, χ) with
  f(0) = 0 has simple zeros exactly on Λ, and ℘f² and f² span the theta functions for (2H, χ²);
  `New.IsAppellHumbert.thetaSpace_two_eq_span` collects the three.
* `PeriodPair.σ`, `New.sigma_add_mul_sigma_sub`: for u and v outside Λ,
  σ(u + v)σ(u − v) = (℘(v) − ℘(u))σ(u)²σ(v)².
* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: the duplication formula `σ(2z) = -℘'(z) σ(z)⁴`.
* `New.CMLattice d`: a lattice `Λ` with a point `t` of order two such that `℘''(t) = 2` and a
  square root `a₁` of `12 ℘(t)`. For `d ≠ 0` the lattice is also stable under multiplication by
  `New.quadInt d`, and neither `ω t` nor `ω̄ t` lies in it, where `ω = New.quadGen d`.
* `New.exists_lattice_eq_mul_tau`: every lattice is a(ℤτ + ℤ) with τ in the upper half plane.
* `New.g₂_eq_eisenstein`, `New.g₃_eq_eisenstein`, `New.g₂_pow_three_sub_g₃_sq_eq_discriminant`: g₂,
  g₃ and g₂³ − 27 g₃² of that lattice in terms of E₄(τ), E₆(τ) and Δ(τ).
* `New.exists_lattice_of_g₂_g₃`: conversely, every pair (a, b) with a³ − 27 b² ≠ 0 is (g₂, g₃) of a
  lattice (uniformization). The proof finds τ as a zero of a form of weight 12 that tends to 1 at
  the cusp: without a zero, its inverse would be a nonzero modular form of negative weight.

Notions from other files:
* `New.RealComplexForm.thetaSpace` Λ B χ: the entire f with f(z + l) = χ(l)·exp(B(l, z) + B(l,
  l)/2)·f(z) for l ∈ Λ. A `New.ThetaTori.LatticeForm Λ` is a form B that carries Λ in its type.
* `New.RealComplexForm.riemannForm`: the Riemann form of B, E(u, v) = Im(B(u, v) − B(v, u))/(2π).
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on Λ one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)).

## Relation to the literature

Known result: Sigma and theta functions of a lattice, their addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
-/

noncomputable section

/-!
## The sigma function of a lattice and its addition formula

The sigma function is not defined by the Weierstrass product.
-/

section SigmaFunction

open _root_.Complex _root_.ComplexConjugate _root_.Module _root_.Basis _root_.Module.Basis _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.IsAppellHumbert

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

namespace New

variable {L}

/-- At every point `z` of the period lattice of `L`, the derivative of the sigma function `L.σ` is
non-zero, so the zeros of `L.σ` are simple. -/
lemma deriv_sigma_ne_zero {z : ℂ} (hz : z ∈ L.lattice) : deriv L.σ z ≠ 0 :=
  deriv_theta_ne_zero sigma_mem_thetaSpace sigma_ne_zero sigma_apply_zero hz

end New

end SigmaFunction

/-!
## Points of the Weierstrass cubic and derivatives of ℘

* `New.deriv_derivWeierstrassP`: `℘'' = 6 ℘² - g₂/2` off the lattice.
-/

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

section CMLatticeDefs

open _root_.Complex _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.ComplexConjugate _root_.NumberField

namespace New

/-! ### Taylor series -/

/-- The Taylor series of f at 0 with the ring homomorphism ι : ℂ → K applied to its
coefficients. -/
abbrev taylorVia {K : Type*} [Semiring K] (ι : ℂ →+* K) (f : ℂ → ℂ) : PowerSeries K :=
  (taylorAtZero f).map ι

/-! ### Lattices with complex multiplication -/

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) (m : ℕ)

/-! ### Sections and the functions θ, x, y -/

/-- The period lattice Λ ⊂ ℂ of `C`. -/
abbrev Λ : Submodule ℤ ℂ := C.lattice

/-- The twisted translation T of degree m by the point y, for the form mH with
H = `C.hermitianForm`: (T f)(z) = exp(−mπ(zȳ + |y|²/2)/A)·f(z + y), A the area of Λ. -/
abbrev twistedTranslate (y : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := (m • C.hermitianForm).thetaShift y f

/-- The multiplier χ : l ↦ ±exp(2πi E(l,t)), with sign + exactly when l/2 ∈ Λ, and E the Riemann
form of H = `C.hermitianForm`. -/
def multiplier (l : ℂ) : ℂ := sigmaSign C.periodPair l * C.hermitianForm.riemannPhase l C.t

/-- The sections of degree m: theta functions for the lattice Λ with hermitian form mH and
multiplier χ^m. -/
abbrev sections : Submodule ℂ (ℂ → ℂ) := (m • C.hermitianForm).thetaSpace (C.multiplier ^ m)

/-- The function z ↦ (T_tσ)(z)/(T_tσ)(0): the twisted translate of the sigma function by the
2-torsion point t, normalised to 1 at 0. -/
def θ (z : ℂ) : ℂ := C.twistedTranslate 1 C.t C.σ z / C.twistedTranslate 1 C.t C.σ 0

/-- The entire function G = σ·(σ′θ − σ·(θ′ + ½a₁θ)), written as a pointwise product of functions. It
equals yθ³ off t + Λ, with y = `C.translatedY`. -/
def translatedYThetaCube : ℂ → ℂ := C.σ * (deriv C.σ * C.θ - C.σ * (deriv C.θ + (C.a₁ / 2) • C.θ))

end CMLattice

end New

end CMLatticeDefs

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants

* `New.weierstrass_disc_ne_zero`: g₂³ − 27 g₃² ≠ 0, because Δ has no zero.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.KummerCyclicClasses
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cup products, Hilbert 90, Kummer cocycles and cyclic symbols in Galois cohomology

This file studies the Galois cohomology of `Ωˣ` for a group Γ acting on a field Ω. The group `Ωˣ` is
written additively (`New.DiscreteUnits`, with action `New.unitsRep`). In the last two sections Γ is
the profinite Galois group of Ω/K (`New.IsProGalois`). Take a continuous character χ : Γ → ℚ/ℤ with
kernel U and a Γ-invariant w in `Ωˣ`. The symbol (χ, w) = `New.cyclicClass ρ χ w` is the class in H²
of (g, h) ↦ carry(χ(g), χ(h))·w. The file first treats cup products of 1-cocycles, annihilators of
pairings, and a descent lemma for semilinear actions. Finally it shows that the classes vanishing on
U are the symbols (χ, w), and that (χ, w) = 0 exactly when w is a norm from U, that is, a field norm
from the field cut out by χ.

## Main definitions and results

* `New.cupProduct`, `New.cupProduct_flip`: the cup product of 1-cocycles, with values in `H²`, and
  its anticommutativity; `New.DiscreteModule.evalCup` is the case of the evaluation pairing.
* `New.Period.mem_span_fixed`: for a semilinear action, a vector fixed by a subgroup U of finite
  index is a linear combination of invariant vectors, provided every element outside U moves some
  U-fixed scalar. The invariant vectors are traces over the finitely many cosets, and Dedekind's
  independence of characters shows that their span contains the vector.
* `New.hilbert90_unitsRep`: Hilbert 90, every continuous 1-cocycle with values in `Ωˣ` is a
  coboundary.
* `New.exists_kummer_cocycle`: if `Γ` fixes the `n`-th roots of unity (`ζ ^ k` is
  `New.rootPowHom Ω n k` for a chosen primitive `n`-th root of unity `ζ`), an invariant `x = a ^ n`
  gives a homomorphism `f : Γ → ℤ/n` with `g a / a = ζ ^ f g`.
* `New.mk_eq_neg_cyclicClass_ofZModCocycle`: the cup product of `g ↦ g a / a` with `ξ : Γ → ℤ/n` is
  minus the cyclic class of `ξ / n` and `a ^ n`.
* `New.QZChar.cyclicClass_spec`: the classes in `H²(Γ, Ωˣ)` that die on `U` are the symbols `(χ, w)`
  of `New.cyclicClass` with `w` in `Kˣ` (embedded in `Ωˣ` by `New.DiscreteUnits.ofBase`), and
  `(χ, w) = 0` exactly when `w` is a norm from `U`. The two hard directions are
  `New.QZChar.exists_eq_cyclicClass_of_resH2_eq_zero` and
  `New.QZChar.exists_corestrictH0_eq_of_cyclicClass_eq_zero`.

Notions from other files:
* `New.DiscreteModule R Γ`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of Γ; `New.Z1 ρ` and `New.Z2 ρ` are its continuous 1- and 2-cocycles.
* `New.unitsRep`: the ℤ-linear representation of Γ on Ω^× (written additively) coming from the
  action of Γ on the field Ω by ring automorphisms.
* `New.DiscreteModule.H2`: The continuous cohomology H²(Γ,A) of a discrete Γ-module A: 2-cocycles
  modulo the functions (g,h) ↦ g c(h) − c(gh) + c(g) with c continuous.
* `New.QZ` is ℚ/ℤ. `New.QZ.carry`: for a, b in ℚ/ℤ, the integer part (0 or 1) of the sum of their
  representatives in [0,1); `New.cyclicClass ρ χ w` is the class of the cocycle (g,h) ↦ carry(χ(g),
  χ(h))·w.
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known result: the parts of Galois cohomology in degrees ≤ 2 listed above, namely cup products,
Hilbert 90, Kummer cocycles and the symbols of cyclic extensions. Only explicit continuous cocycles
are used. Shapiro's lemma and corestriction (summation of functions on a coset space) come from
`Lib.ClassField.GaloisCohomology.ShapiroCorestriction`. Source: J.-P. Serre, Galois Cohomology
(1997); Neukirch–Schmidt–Wingberg, Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI;
Atiyah–Wall in Cassels–Fröhlich (1967), IV §8.
-/

noncomputable section

/-!
## Elementary lemmas on the multiplicative group written additively

`New.DiscreteUnits Ω` is the group `Ωˣ` written additively, and `(x.toMul : Ω)` is the field element
underlying `x`.
-/

/-!
## Cup products, Hom modules and orders of annihilators

Orders are `Nat.card`, which is `0` for infinite groups.

* `New.DiscreteModule.cartierDual`: additive maps `M → Ωˣ` for finite `M`, with
  `g • f = g ∘ f ∘ g⁻¹`.
-/

namespace New

open _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.QuotientAddGroup _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.DFunLike _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.DiscreteModule

variable {R R' S : Type}
  (Γ : Type) [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [TopologicalSpace Γ]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsAlgClosed Ω]
  [IsProGalois Γ K Ω] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- For Ω algebraically closed, `Ωˣ` written additively is divisible by every non-zero integer,
since every unit has `n`-th roots (`New.DiscreteUnits.exists_nsmul`). -/
instance instDivisibleByDiscreteUnitsInt : DivisibleBy (DiscreteUnits Ω) ℤ :=
  @AddGroup.divisibleByIntOfDivisibleByNat _ _
    (divisibleByOfSMulRightSurj _ _ (swap (·.exists_nsmul)))

/-! ### Annihilators -/

/-! ### Hom modules and cup products -/

end New

/-! ## Galois descent from a subgroup of finite index -/

/-!
## Hilbert 90, Kummer cocycles and their cup products

`Ωˣ` is written additively (`New.DiscreteUnits`), so `n • a` is `a ^ n` and `g a - a` is `g a / a`;
`New.unitsModule Γ` is `Ωˣ` as a discrete `Γ`-module, with the action `New.unitsRep`. `New.Z1` of a
trivial module consists of the continuous homomorphisms.
-/

/-!
## Symbols of cyclic extensions and norms

Let `χ : Γ → ℚ/ℤ` be a continuous character with kernel `U`. The proofs use Hilbert's Theorem 90
(`New.hilbert90_unitsRep`) for `U` and Shapiro's lemma.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of U(1) of a CM field: existence, weights and conjugates

This file studies characters of the idele group and of the unitary group `U(1)` of a CM field `E`.
Here `U(1)(𝔸)` is `unitary (𝔸 E)`, the group of adeles `u` with `u ū = 1`, and `(u : 𝔸 E).fst` and
`(u : 𝔸 E).snd` are the archimedean and finite components of `u`. `New.integralU1 S` denotes the
points with integral finite part that are 1 modulo the places of a finite set `S`. `μ.HasWeight e ψ`
says that `μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for integral `u` and that `ψ_w = 1` for almost
all `w`.

## Main definitions and results

* `New.AutChar`: continuous unitary characters of `U(1)(𝔸) = {u | u ū = 1}` trivial on the elements
  that come from `E`.
* `New.AdelicU1ClassGroup`, `New.finite_u1_classGroup`: the class group of level `S`, the quotient
  of `U(1)(𝔸)` by the join of the rational points `New.rationalU1` and `New.integralU1 S`, is
  finite.
* `New.AutChar.exists_hasWeight_of_prod_eq_one`: a character of weight `e` and tame part `ψ` exists
  if the formula defining `μ.HasWeight e ψ` is trivial on the integers of `E` of norm one (these
  integers are roots of unity, by `New.pow_torsionOrder_eq_one`).
* `New.AutChar.tameChars`, `New.AutChar.exists_mem_tameChars`,
  `New.AutChar.exists_classGroup_char_eq_of_hasWeight_zero`, `New.AutChar.finite_tameChars`: the
  characters of weight 0 and level `S` are those of the class group, and they are finitely many.
* `New.AutChar.finite_setOf_hasWeight`: there are finitely many characters of a given weight and
  tame part.
* `New.AutChar.HasWeight.exists_conj`: for an automorphism σ of ℂ that permutes the embeddings of
  the CM type, σ ∘ μ on points with archimedean component 1 extends to a character with permuted
  weight and tame part σ ∘ ψ.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the ring `𝔸f E` of
  finite adeles (whose units are the finite ideles): the adele ring of E when E is totally complex.
* `New.Ô`: The ring of finite adeles of E that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Hecke characters and characters of U(1), with base change

* `New.HeckeChar`: unitary Hecke characters, trivial on principal ideles.
-/

/-!
## Rational and integral points of U(1) and its class group

* `New.integralU1`: the points with integral finite part that are 1 modulo each place of a finite
  set S; an open subgroup (`New.isOpen_integralU1`).
* `New.exists_snd_div_divStar_finIdeleIncl_eq_one`: by Hilbert 90, the finite part of every point is
  y / ȳ for a finite idele y.
* `New.exists_eq_mul_star`, `New.divStar_surjective`: Hilbert 90 for a field with an involution,
  and for the ideles.
-/

section CharacterLevels

open _root_.NumberField _root_.NumberField.IsCMField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup

namespace New

variable {E : Type*} [Field E] [CMType E]
  (S : Finset (FinPlace E)) (u : unitary (𝔸 E))

open _root_.Prod

/-- Membership in `integralU1 S`: the finite part of `u` is integral and reduces to `1` modulo every
place of `S`. -/
lemma mem_integralU1_iff {S : Finset (FinPlace E)} {u : unitary (𝔸 E)} :
    u ∈ integralU1 S ↔
      ∃ h : (u : 𝔸 E).snd ∈ Ô E, ∀ w : FinPlace E, w ∈ S → reduceAt w ⟨(u : 𝔸 E).snd, h⟩ = 1 :=
  Iff.rfl

/-- The subgroup `integralU1 S` of U(1)(𝔸) is open. -/
lemma isOpen_integralU1 : (integralU1 S).IsOpen := by
  -- An integral `x` reduces to `1` modulo `w` exactly if `v (x_w - 1) < 1`, an open condition.
  have h_eq : SetLike.coe (integralU1 S) = (fun u : unitary (𝔸 E) ↦ (u : 𝔸 E).snd) ⁻¹'
      (Ô E ∩ ⋂ w ∈ S, {x : 𝔸f E | Valued.v (x w - 1) < 1}) := by
    ext u
    simp [mem_integralU1_iff, reduceAt_eq_one_iff]
  rw [Subgroup.IsOpen, h_eq]
  exact (isOpen_Ô.inter (isOpen_biInter_finset fun w _ ↦
    (isOpen_v_lt w 1).preimage ((continuous_evalAt w).sub continuous_one))).preimage (by fun_prop)

/-- A point of U(1)(𝔸) with finite part `1` lies in `integralU1 S`. -/
lemma mem_integralU1_of_snd_eq_one {S : Finset (FinPlace E)} (hu : (u : 𝔸 E).snd = 1) :
    u ∈ integralU1 S := by
  simp [mem_integralU1_iff, reduceAt_eq_one_iff, hu]

/-- Every `u` in U(1)(𝔸) has a finite idele `y` such that `u / divStar (finIdeleIncl y)` has finite
part `1`. In other words, the finite part of `u` equals y / ȳ; here `finIdeleIncl y` is the idele
with archimedean part 1 and finite part `y`.

A consequence of Hilbert's Theorem 90. Only finite parts are matched, for norm-one adeles of a CM
field over its real subfield. -/
lemma exists_snd_div_divStar_finIdeleIncl_eq_one :
    ∃ y : (𝔸f E)ˣ, ((u / divStar (finIdeleIncl y) : unitary (𝔸 E)) : 𝔸 E).snd = 1 := by
  -- Hilbert 90 for the finite part of `u`, whose norm `u ū` is `1`, gives an idele `c` with
  -- `u c̄ = c`.
  have h_norm : adeleMap (complexConj E) (u : 𝔸 E).snd * (u : 𝔸 E).snd = 1 :=
    congrArg Prod.snd (Unitary.star_mul_self_of_mem u.property)
  obtain ⟨c, hc_unit, hc⟩ : ∃ c : 𝔸f E,
      IsUnit c ∧ (u : 𝔸 E).snd * adeleMap (complexConj E : E →+* E) c = c :=
    hilbert90_finite_idele
      (by simpa [orderOf_complexConj, Finset.range, AlgEquiv.aut_one] using h_norm)
  refine ⟨hc_unit.unit, ?_⟩
  -- The finite part of `u / (c / c̄)` is `u c̄ c⁻¹ = c c⁻¹`.
  have h_fin : ((divStar (finIdeleIncl hc_unit.unit) : unitary (𝔸 E)) : 𝔸 E).snd =
      c * star (↑(hc_unit.unit⁻¹) : 𝔸f E) := rfl
  change (u : 𝔸 E).snd * star ((divStar (finIdeleIncl hc_unit.unit)).val : 𝔸 E).snd = 1
  have h_star_c : star c = adeleMap (complexConj E : E →+* E) c := rfl
  rw [h_fin, star_mul', star_star, ← mul_assoc, h_star_c, hc]
  exact hc_unit.mul_val_inv

/-- Hilbert's Theorem 90 for the ideles: every `u` with `u ū = 1` is `y / ȳ` for an idele `y`. -/
lemma divStar_surjective : Function.Surjective (divStar : (𝔸 E)ˣ →ₜ* unitary (𝔸 E)) := by
  intro u
  -- `exists_snd_div_divStar_finIdeleIncl_eq_one` settles the finite part; at each infinite place
  -- use the theorem for `ℂ`.
  obtain ⟨y, hy⟩ := exists_snd_div_divStar_finIdeleIncl_eq_one u
  set w : unitary (𝔸 E) := u / divStar (finIdeleIncl y) with hw
  have h_circle (τ : InfinitePlace E) : ∃ b : ℂ, b ≠ 0 ∧ b = (w : 𝔸 E).fst τ * star b := by
    have h_norm : (w : 𝔸 E).fst τ * star ((w : 𝔸 E).fst τ) = 1 :=
      congrFun (congrArg Prod.fst (Unitary.mul_star_self_of_mem w.property)) τ
    exact exists_eq_mul_star Complex.I_ne_zero Complex.conj_I h_norm
  choose b hb_ne hb using h_circle
  let z : (𝔸 E)ˣ := .mkOfMulEqOne (b, 1) (fun τ ↦ (b τ)⁻¹, 1)
    (Prod.ext (funext fun τ ↦ mul_inv_cancel₀ (hb_ne τ)) (one_mul 1))
  have h_finite : (1 : 𝔸f E) = (w : 𝔸 E).snd * star 1 := by rw [hy, star_one, one_mul]
  have h_z_eq : (z : 𝔸 E) = (w : 𝔸 E) * star (z : 𝔸 E) := Prod.ext (funext hb) h_finite
  refine ⟨z * finIdeleIncl y, ?_⟩
  rw [map_mul, divStar_eq_of_eq_mul_star h_z_eq, hw, div_mul_cancel]

/-- Base change is injective: a character `μ` of `U(1)(𝔸)` is determined by `x ↦ μ(x / x̄)`, since
every point of `U(1)(𝔸)` is of the form `y / ȳ` (`divStar_surjective`). -/
lemma AutChar.baseChange_injective :
    Function.Injective (AutChar.baseChange : AutChar E →* HeckeChar E) := by
  intro α β h_eq
  ext u
  obtain ⟨y, rfl⟩ := divStar_surjective u
  exact congrArg (fun χ : HeckeChar E ↦ (χ.val y : ℂ)) h_eq

/-- For `x` in `Eˣ` with finite idele `y`, the point `y / ȳ` of U(1)(𝔸) is a rational point times a
point that has integral finite part and is 1 modulo the places of `S`. -/
lemma divStar_principalIdele_mem_sup (x : Eˣ) :
    divStar (finIdeleIncl (principalIdele x)) ∈ rationalU1 ⊔ integralU1 S := by
  -- It is the rational point `x / x̄` times a point with finite part `1`.
  have h_rat : divStar (x.map toAdele.toMonoidHom) ∈ rationalU1 :=
    (toAdele (E := E)).range.mul_mem ⟨x, rfl⟩ (by simp)
  have h_snd : ((divStar (finIdeleIncl (principalIdele x)) /
      divStar (x.map toAdele.toMonoidHom) : unitary (𝔸 E)) : 𝔸 E).2 = 1 := by
    rw [← map_div, coe_divStar]
    simp [toAdele, div_eq_mul_inv, ← map_mul]
  exact mem_sup.2 ⟨_, h_rat, _, mem_integralU1_of_snd_eq_one _ h_snd, mul_div_cancel _ _⟩

/-- Every class in the class group of `U(1)` of tame level `S`, the quotient of U(1)(𝔸) by the join
of `New.rationalU1` and `New.integralU1 S`, is the class of `y / ȳ` for a finite idele `y`. -/
lemma exists_mk_divStar_eq (q : unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 S) :
    ∃ y : (𝔸f E)ˣ, (divStar (finIdeleIncl y) : unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 S) = q := by
  -- By Hilbert 90, every `u` has the finite part of some `y / ȳ`.
  obtain ⟨u, rfl⟩ := mk_surjective q
  obtain ⟨y, hy⟩ := exists_snd_div_divStar_finIdeleIncl_eq_one u
  exact ⟨y, (eq_iff_div_mem.2 (mem_sup_right (mem_integralU1_of_snd_eq_one _ hy))).symm⟩

/-- The class group of `U(1)` of tame level `S` is finite.

This is the analogue for `U(1)` of a CM field of the finiteness of ray class groups of a number
field, for a tame level given by a finite set of finite places. -/
instance finite_u1_classGroup : Finite (unitary (𝔸 E) ⧸ rationalU1 ⊔ integralU1 S) := by
  -- `f x = x / x̄` maps the finite ideles onto the class group, through a finite quotient.
  let f : (𝔸f E)ˣ →* unitary (𝔸 E) := divStar.1.comp finIdeleIncl
  have h_cont : Continuous f := divStar.2.comp (.units_map _ (.prodMk_right 1))
  have h_open : IsOpen (SetLike.coe ((rationalU1 ⊔ integralU1 S).comap f)) :=
    (isOpen_mono le_sup_right (isOpen_integralU1 S)).preimage h_cont
  -- An open subgroup of the finite ideles that contains `Eˣ` has finite index.
  have h_index : ((rationalU1 ⊔ integralU1 S).comap f).FiniteIndex :=
    finiteIndex_idele_subgroup_of_isOpen _ h_open fun x _ ↦ divStar_principalIdele_mem_sup S x
  refine .of_surjective (map _ _ f le_rfl) fun q ↦ ?_
  obtain ⟨y, hy⟩ := exists_mk_divStar_eq S q
  exact ⟨y, hy⟩

end New

end CharacterLevels

/-!
## Characters of given weight and tame part

* `New.AutChar.HasWeight.exists_pow_eq_prod`: a power of a value at a finite idele is algebraic,
  explicitly.
-/

section CharacterExistence

open _root_.NumberField _root_.Units _root_.NumberField.Units _root_.QuotientGroup _root_.Unitary _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Circle _root_.CStarRing _root_.Function

namespace New

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ} (u : unitary (𝔸 E)) {S : Finset (FinPlace E)}

/-! ### Elements of norm one -/

/-- A point `u` of `New.integralU1 S` reduces to `1` modulo every place `w` of `S`. -/
lemma reduceAt_eq_one_of_mem_integralU1 {S : Finset (FinPlace E)} {u : unitary (𝔸 E)}
    (hu : u ∈ integralU1 S) {w : FinPlace E} (hw : w ∈ S) :
    reduceAt w ⟨(u : 𝔸 E).snd, snd_mem_Ô_of_mem_integralU1 hu⟩ = 1 :=
  hu.2 w hw

/-- Every complex embedding `φ` of `E` sends an element `γ` of `E` with `γ γ̄ = 1` to the unit
circle. -/
lemma norm_map_unitary (φ : E →+* ℂ) (γ : unitary E) : ‖φ (γ : E)‖ = 1 := by
  -- `φ` commutes with complex conjugation, so it maps `U(1)(E)` to `U(1)(ℂ)`.
  let φ_star : E →⋆* ℂ := ⟨φ.toMonoidHom, fun x ↦ by simp⟩
  exact norm_coe_unitary (map φ_star γ)

/-- Kronecker's theorem in a CM field `E`: an algebraic integer `γ` of `E` with `γ γ̄ = 1` satisfies
`γ ^ n = 1`, where `n = torsionOrder E` is the number of roots of unity in `E`. -/
lemma pow_torsionOrder_eq_one (γ : unitary E) (h : IsIntegral ℤ (γ : E)) :
    (γ : E) ^ torsionOrder E = 1 := by
  -- Read γ as a unit of the ring of integers; it has absolute value 1 at every infinite place,
  -- so it is a torsion unit.
  let γ_int : 𝓞 E := ⟨γ, h⟩
  have h_unitary : γ_int ∈ unitary (𝓞 E) :=
    mem_iff_star_mul_self.mpr (Subtype.ext (star_mul_self_of_mem γ.property))
  let ε : (𝓞 E)ˣ := toUnits ⟨γ_int, h_unitary⟩
  have h_tors : ε ∈ torsion E :=
    (mem_torsion E).mpr fun w ↦ (w.norm_embedding_eq _).symm.trans (norm_map_unitary _ γ)
  have h_pow : (⟨ε, h_tors⟩ : torsion E) ^ torsionOrder E = 1 := pow_card_eq_one'
  exact congrArg (fun x : torsion E ↦ ((x.val : 𝓞 E) : E)) h_pow

end

variable {E : Type*} [Field E] [CMType E] {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  (u : unitary (𝔸 E)) {S : Finset (FinPlace E)} {μ ν : AutChar E} {e e' : InfinitePlace E → ℤ}

/-- A rational point `u` of `U(1)(𝔸)` is the image of an element `y` of `E` with `y ȳ = 1`. -/
lemma exists_unitary_of_mem_rationalU1 {u : unitary (𝔸 E)} (hu : u ∈ rationalU1) :
    ∃ y : unitary E, toAdele (y : E) = (u : 𝔸 E) := by
  obtain ⟨y, hy⟩ : ∃ y : E, toAdele y = (u : 𝔸 E) := hu
  -- `toAdele` is injective and commutes with conjugation, so `y` is unitary with its image.
  have h_image : toAdele (star y * y) = toAdele 1 := by
    rw [map_mul, ← star_toAdele, hy, star_mul_self_of_mem u.property, map_one]
  exact ⟨⟨y, mem_iff_star_mul_self.mpr (toAdele.injective h_image)⟩, hy⟩

namespace AutChar

/-! ### Weight and tame part under the group operations -/

/-- The trivial character has weight 0 and trivial tame part. -/
instance HasWeight.one : HasWeight (1 : AutChar E) 0 1 where
  finite_ramification := by simp
  apply_eq := by simp [MulChar.one_apply]

/-- If `μ` has weight `e` and tame part `ψ`, then `μ⁻¹` has weight `-e` and tame part `ψ⁻¹`. -/
instance HasWeight.inv [h : μ.HasWeight e ψ] : μ⁻¹.HasWeight (-e) ψ⁻¹ where
  finite_ramification := by simpa using h.finite_ramification
  apply_eq := by simp +contextual [apply_eq, MulChar.inv_apply_eq_inv', finprod_inv_distrib, field]

/-! ### Existence and finiteness -/

end AutChar

end New

end CharacterExistence

/-! ## Galois conjugates of characters of U(1) -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LongExactSequences
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
namespace GRHReadable.New.Variety.piAbFunctor end GRHReadable.New.Variety.piAbFunctor
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Long exact sequences, four and five lemmas, and Ext with disjoint unions and products

Long exact sequences of abelian groups are packaged as a structure, so that diagram chases, among
them the four and five lemmas, are proved once for all cohomology sequences. In the category
`New.Variety.AbFunctor C` of functors from `C` to abelian groups, with `New.Variety.H N F n`
denoting Ext^n(N, F), short exact sequences in either variable give long exact Ext sequences, and
comparison maps give morphisms between them.

## Main definitions and results

* `New.Variety.LongExactSeq`, `New.Variety.LongExactSeq.Hom`: the sequences and their morphisms.
* `New.Variety.LongExactSeq.Hom.four_lemma` (four lemma) and
  `New.Variety.LongExactSeq.Hom.five_lemma` (five lemma).
* `New.Variety.LongExactSeq.contravariant`, `New.Variety.LongExactSeq.covariant`: the long exact Ext
  sequences of a short exact sequence in the first and in the second variable;
  `New.Variety.Comparison.pull_hom_contravariant` and `New.Variety.Comparison.pull_hom_covariant`
  say that comparison maps give morphisms between them.
* `New.Variety.isCohomEquiv_iff_subsingleton`: in a short exact sequence 0 → X₁ → X₂ → X₃ → 0, the
  map X₁ → X₂ is an equivalence for F iff the quotient X₃ has no cohomology with values in F.
* `New.Variety.H.sigma_bijective`: the cohomology `New.Variety.H (freeAb.obj Y) F n` of a disjoint
  union `Y = New.Variety.sigma X` of set-valued functors is the product of the cohomology groups of
  the `X i`, by pull-back (`New.Variety.H.map`) along the inclusions.
* `New.Variety.H.pi_bijective`: the map Ext^n(N, ∏ F_i) → ∏ Ext^n(N, F_i) is bijective, for the
  objectwise product `New.Variety.piAbFunctor`.

Notions from other files:
* `New.Variety.IsCohomEquiv`: α: N' → N is an equivalence for F: the pull-back
  Ext^n(N,F) → Ext^n(N',F) is bijective for every n; `New.Variety.AllBijective f` says that every
  map f n is bijective.
-/

/-!
## Long exact sequences, their morphisms and their rotation

* `New.Variety.LongExactSeq.rotate`: the same sequence with a `0` put in front, so that the terms
  `C (n - 1)`, `A n`, `B n` take the three places; a statement about one place then applies to the
  other two. `New.Variety.LongExactSeq.Hom.rotate` does the same for a morphism of sequences.
-/

/-!
## Four and five lemmas and the long exact Ext sequences
-/

/-! ## Cohomology of disjoint unions -/

/-!
## Acyclic covers and Ext of products of coefficients

* `New.Variety.exists_acyclic_cover`: each `M` is a quotient of the free abelian functor on a
  disjoint union of representable functors, with surjective connecting maps in `Ext`; this allows
  dimension shifting.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.piAbFunctor _root_.GRHReadable.New.Variety.LongExactSeq _root_.Function _root_.AddCommGrpCat

variable {C : Type 1} [Category C]
  {N : AbFunctor C} {I : Type} {F : I → AbFunctor C} {M G : AbFunctor C} (β : M ⟶ G)

/-- Every functor M from C to abelian groups is a quotient, by some map g, of the free abelian
functor ℤ[⊔ h_{c_i}] on a disjoint union of representable functors h_{c_i} = `reprBy (c i)`, such
that, for K = ker g (the first term of the short exact sequence `kerComplex g`), the connecting map
Ext^n(K,F) → Ext^{n+1}(M,F) of the Ext sequence `contravariant` is surjective for all F and n. -/
lemma exists_acyclic_cover (M : C ⥤ Ab) :
    ∃ (ι : Type 1) (c : ι → C) (g : freeAb (sigma fun i : ι ↦ reprBy (c i)) ⟶ M)
      (h_ses : (kerComplex g).ShortExact),
      ∀ (F : AbFunctor C) (n : ℕ), Surjective ((contravariant h_ses F).δ n) := by
  -- Take one copy of h_A for each object A and each element x of M(A), mapped to M by Yoneda.
  let c : (Σ A : C, M.obj A) → C := fun x ↦ x.1
  let g : freeAb.obj (sigma fun x ↦ reprBy (c x)) ⟶ M :=
    (freeAb.homEquiv ..).symm (sigma.desc fun x ↦ pointMap x.2)
  have hg (A : C) : Surjective (g.app A) := by
    intro x
    -- `x` is the image of the identity of A in the copy indexed by (A, x)
    refine ⟨FreeAbelianGroup.of ⟨⟨A, x⟩, ULift.up (𝟙 A)⟩, ?_⟩
    calc g.app A (FreeAbelianGroup.of ⟨⟨A, x⟩, ULift.up (𝟙 A)⟩)
      _ = (pointMap (Y := M ⋙ forget Ab) x).app A (ULift.up (𝟙 A)) :=
        FreeAbelianGroup.lift_apply_of _ _
      _ = x := (uliftCoyonedaEquiv (F := M ⋙ forget Ab)).apply_symm_apply x
  refine ⟨Σ A : C, M.obj A, c, g, kerComplex_shortExact hg, fun F n x ↦ ?_⟩
  -- on each summand ℤ[h_A] the pull-back of `x` vanishes, as this summand is projective
  have h_pullback : (mk₀ g).comp x (zero_add _) = 0 := (H.sigma_bijective _ F (n + 1)).injective <|
    funext fun _ ↦ (eq_zero_of_projective _).trans (eq_zero_of_projective _).symm
  -- so, by exactness, `x` is in the image of the connecting map
  exact contravariant_sequence_exact₃ _ F x h_pullback (add_comm 1 n)

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.BijectiveUpTo end GRHReadable.New.Variety.BijectiveUpTo
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.IsCohomEquiv end GRHReadable.New.Variety.IsCohomEquiv
namespace GRHReadable.New.Variety.IsPointwiseSurjective end GRHReadable.New.Variety.IsPointwiseSurjective
namespace GRHReadable.New.Variety.cech end GRHReadable.New.Variety.cech
namespace GRHReadable.New.Variety.fibreProd end GRHReadable.New.Variety.fibreProd
namespace GRHReadable.New.Variety.sigma end GRHReadable.New.Variety.sigma
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Criteria for comparison maps of Ext cohomology of functors of points to be bijective

For a set-valued functor of points `Y` on a category `C` with coefficients `F`, cohomology is
`Hⁿ(Y, F) = New.Variety.H (freeAb.obj Y) F n`, an `Ext` group in functors to abelian groups, where
`ℤ[Y]` is the free abelian functor on `Y`; `reprBy A` is the functor `B ↦ (A ⟶ B)` (lifted), and a
point `y` of `Y A` gives `pointMap y : reprBy A ⟶ Y`, `f ↦ Y.map f y`. A comparison `c = (φ, β)`
with `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'`, together with a map `u : Y' ⟶ φ ⋙ Y`, gives maps
`c.pull (freeAbMap u) n : Hⁿ(Y, F) → Hⁿ(Y', F')`. The file gives criteria for these maps to be
bijective. The tools are dévissage and Čech descent along covers, and pointwise descriptions of
bijections and pull-back squares. The file also builds cocycle classes from witnesses of a relation
`R ⊆ V × L`, relative to a subfunctor `U ⊆ V`, by a Čech-type complex.

## Main definitions and results

* `New.Variety.witnessed.universalClass`, `New.Variety.witnessed.cocycleClass`: splicing the short
  exact sequences into which the complex of points with witnesses splits gives a universal class;
  its push-forward along a cocycle with values in `F` is a class in `Extⁿ(ℤ[V]/ℤ[U], F)`.
* `New.Variety.cech_descent_step`, `New.Variety.Devissage.allBijective_freeAb_range_of_cech`: Čech
  descent of bijectivity from `E` and its fibre powers `New.Variety.cech p m` to the image of
  `p : E ⟶ Y`.
* `New.Variety.IsCover`: `p` is a cover for `F`, that is, the inclusion of its image induces
  bijections on all `Extⁿ(ℤ[-], F)`; pointwise surjections are covers
  (`New.Variety.IsPointwiseSurjective.isCover`).
* `New.Variety.Comparison.IsBijective`: for a natural map `α : N' ⟶ c.functor ⋙ N`, the maps
  `c.pull α n : Extⁿ(N, F) → Extⁿ(N', F')` are bijective in all degrees; for `α = freeAbMap u` these
  are the maps `Hⁿ(Y, F) → Hⁿ(Y', F')`.
* `New.Variety.Comparison.isBijective_of_fibres`: it is enough to test on the fibres over the points
  of `Y`; the proof is Čech descent (`New.Variety.Comparison.bijectiveUpTo_of_cech_pred`), one
  condition of `New.Variety.BijectiveUpTo` at a time.
* `New.Variety.Comparison.HasUniversalPoints.isBijective`: representable fibres with equal
  coefficients (`New.Variety.Comparison.IsUnivPoint`) suffice;
  `New.Variety.Comparison.isBijective_of_adj` is the case of an adjunction.

Notions from other files:
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups;
  `H.map F α n` is the pull-back along α: N' → N and `H.push N β n` the push-forward along β:
  F → F'.
* `New.Variety.Comparison`: A comparison from F on C to F' on C' is a functor φ: C' → C with a map
  β: F∘φ → F'. For α: N' → N∘φ, `Comparison.pull` is the map Ext^n(N,F) → Ext^n(N',F') that
  restricts along φ, pushes by β and pulls by α.
* `New.Variety.BijectiveUpTo`: For maps f_n: A_n → B_n, the first r of the conditions: f₀ injective,
  f₀ surjective, f₁ injective, f₁ surjective, and so on.
* `New.Variety.IsCohomEquiv`: α: N' → N is an equivalence for F: the pull-back
  Ext^n(N,F) → Ext^n(N',F) is bijective for every n.
* `New.Variety.freeAbMap`: For u: Y' → Y∘φ, the induced map of free abelian group functors
  Z[Y'] → Z[Y]∘φ.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` and `Lib.Cohomology.Etale.FilteredLimits` for
sources.
-/

noncomputable section

namespace New.Variety

/-!
## Witnesses, a Čech-type resolution and the universal cocycle class

Cohomology classes from witnesses. A relation `R ⊆ V × L` between functors of points gives each
point `x` of `V` a set of witnesses `l`. A subfunctor `U ⊆ V` consists of points that have one. The
chains on tuples `(x, l₁, …, lₘ)` form a Čech-type complex, exact in positive degrees.
-/

/-!
## Closed classes, dévissage, Čech descent and covers

* `New.Variety.IsClosedClass`: the class P of functors D → Ab contains 0 and, along a short exact
  sequence whose subobject is in P, contains the middle term exactly when it contains the quotient.
* `New.Variety.Devissage`: the five and four lemmas for a family of maps f_{N,n};
  `New.Variety.Comparison.devissage` shows that comparison maps of Ext groups have them.

`New.Variety.cech p m` is the (m+1)-fold fibre power of `E` over `Y`.
-/

/-!
## Pointwise bijections and pull-back squares of set-valued functors

* `New.Variety.IsCohomEquiv.of_bijective`: a map that is bijective at every object induces
  bijections on all `Extⁿ(ℤ[-], F)`.
* `New.Variety.isPullback_iff`: a square is a pull-back exactly when it commutes and is a pull-back
  of sets at every object; fibre products and fibre powers give such squares.
-/

/-! ## Bijective comparisons: representable case, fibres, universal points -/

section BijectiveComparisons

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.cech _root_.CategoryTheory.Arrow _root_.GRHReadable.New.Variety.BijectiveUpTo _root_.GRHReadable.New.Variety.sigma _root_.GRHReadable.New.Variety.IsPointwiseSurjective _root_.GRHReadable.New.Variety.fibreProd _root_.CategoryTheory.Iso

/-! ### Bijective comparisons and representable functors -/

namespace Comparison

attribute [instance] subsingleton_of_projective

end Comparison

end BijectiveComparisons

section ComparisonDescent

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.cech _root_.CategoryTheory.Arrow _root_.GRHReadable.New.Variety.BijectiveUpTo _root_.GRHReadable.New.Variety.sigma _root_.GRHReadable.New.Variety.IsPointwiseSurjective _root_.GRHReadable.New.Variety.fibreProd _root_.CategoryTheory.Iso

variable {C C' : Type 1} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'}
  {Y E : C ⥤ Type 1} {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} {c : Comparison F F'}
  {u : Y' ⟶ c.functor ⋙ Y} {v : E' ⟶ c.functor ⋙ E} {p : E ⟶ Y} {p' : E' ⟶ Y'}

namespace Comparison

/-! ### Descent: covers and fibres -/

/-- Let `u : Y' ⟶ c.functor ⋙ Y` and `t : E ⟶ Y`, and let `v : E' ⟶ c.functor ⋙ E`, with
`p' : E' ⟶ Y'`, be the pull-back of `u` along `t`. Suppose that for every point `x` of `E A` the
comparison is bijective in all degrees along the projection to `c.functor ⋙ reprBy A` of the fibre
product of `u` with the point `reprBy A ⟶ Y` given by `t x`. Then it is bijective along `v`. -/
lemma isBijective_of_fibres (t : E ⟶ Y) (h_pb : IsPullback v p' (c.functor.whiskerLeft t) u)
    (h_fibre : ∀ (A : C) (x : E.obj A),
      c.IsBijective (freeAbMap (snd u (whiskerLeft c.functor (pointMap (t A x)))))) :
    c.IsBijective (freeAbMap v) := by
  -- Induction on the number `r` of conditions, for all base changes at once, by Čech descent
  -- along the cover `q` of `E` by the representable functors of all its points and the cover `q'`
  -- of `E'` by the fibres of `v` over these points.
  refine allBijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_
  induction r generalizing Y Y' E E' with
  | zero => simp [BijectiveUpTo]
  | succ r ih =>
    -- The fibre of `v` over `x` is the fibre of `u` over `t x`, by pasting of pull-backs.
    have h_fib (A : C) (x : E A) :
        c.IsBijective (freeAbMap (snd v (whiskerLeft _ (pointMap x)))) := by
      have h_fibre_tx : c.IsBijective (freeAbMap (snd u (whiskerLeft _ (pointMap x ≫ t)))) := by
        rw [pointMap_comp x t]
        exact h_fibre A x
      let i : c.functor ⋙ reprBy A ⟶ c.functor ⋙ E := whiskerLeft c.functor (pointMap x)
      have h_pasted : IsPullback (snd v i) (fst v i ≫ p') (i ≫ whiskerLeft c.functor t) u :=
        isPullback_fibreProd.paste_vert h_pb
      exact h_fibre_tx.precomp_of_bijective _
        (h_pasted.isoIsPullback_hom_fst _ _ isPullback_fibreProd)
        fun B ↦ (Iso.app _ B).toEquiv.bijective
    let repr (x : E.Elements) : C ⥤ Type 1 := reprBy x.fst
    let fib (x : E.Elements) : C' ⥤ Type 1 := fibreProd v (whiskerLeft _ (pointMap x.snd))
    let q : sigma repr ⟶ E := desc fun x ↦ pointMap x.snd
    let q' : sigma fib ⟶ E' := desc fun x ↦ fst v (whiskerLeft _ (pointMap x.snd))
    have hq : IsPointwiseSurjective q := fun A y ↦ ⟨⟨⟨A, y⟩, ⟨𝟙 A⟩⟩, E.map_id_apply A y⟩
    -- a point `y` of `E'` is hit by the point `(y, 𝟙)` of the fibre of `v` over `v y`
    have hq' : IsPointwiseSurjective q' := fun B y ↦
      ⟨⟨⟨_, v B y⟩, (y, ⟨𝟙 _⟩), (E.map_id_apply ..).symm⟩, rfl⟩
    -- On the disjoint unions the comparison is the product of the bijections `h_fib`
    -- (`sigma_bijective`: cohomology turns disjoint unions into products).
    let v₁ : sigma fib ⟶ c.functor ⋙ sigma repr :=
      desc fun x ↦ snd v (whiskerLeft _ (pointMap x.snd)) ≫ whiskerLeft _ (ι repr x)
    have hv₁ : c.IsBijective (freeAbMap v₁) := by
      intro n
      refine (bijective_iff_of_comm_sq (fun z ↦ funext fun x ↦ (map_pull_eq_pull_map ?_ n z).symm)
        (sigma_bijective ..) (sigma_bijective ..)).mpr (.piMap fun x ↦ h_fib x.fst x.snd n)
      -- on the summand `x`, the map `v₁` is the second projection of the fibre over `x`
      exact freeAb.hom_ext fun _ _ ↦ rfl
    have h_sq : q' ≫ v = v₁ ≫ whiskerLeft _ q := by
      -- a point of a fibre product has the same image under both of its projections
      ext B ⟨x, ⟨_, h_lies⟩⟩
      exact h_lies
    -- The map of the fibre powers is a base change of `v`, so `ih` applies to it.
    have h_cech_pullback (m : ℕ) :
        IsPullback ((cechFunctor m).map (homMk' v₁ v h_sq.symm)) (proj q' m 0 ≫ q')
          (c.functor.whiskerLeft (proj q m 0 ≫ q)) v := by
      refine isPullback_iff.mpr
        ⟨fun B z ↦ (z.val 0).snd.property.symm, fun B y g hg ↦ ⟨?_, ?_, ?_⟩⟩
      · -- over a point `y` of `E'` and a tuple `g` lies the tuple that puts `y` beside each
        -- `g i`: each `g i` has the image of `g 0` in `E`, which is `v y`
        exact ⟨fun i ↦ ⟨(g.val i).fst, (y, (g.val i).snd), hg.symm.trans (g.property 0 i)⟩,
          fun _ _ ↦ rfl⟩
      · -- this tuple lies over `y` and over `g`
        exact ⟨rfl, rfl⟩
      · -- it is the only one: the points of `E'` in a tuple of the fibre power are all equal
        rintro z ⟨⟨⟩, ⟨⟩⟩
        refine Subtype.ext (funext fun i ↦ ?_)
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (z.property i 0) rfl)))
    exact bijectiveUpTo_of_cech_pred h_sq hq.isCover hq'.isCover hv₁ fun m ↦
      ih (proj q m 0 ≫ q) (h_cech_pullback m) fun A z ↦ h_fib A _

/-! ### Universal points -/

/-- If u: Y' → Y∘φ has universal points (`New.Variety.Comparison.HasUniversalPoints`), then for
every t: E → Y the comparison is bijective in all degrees along the pull-back v: E' → E∘φ of u along
t, with p': E' → Y'. Indeed, for every point y of E the fibre of v over y is the fibre of u over
t y, which is represented by a universal point over t y. -/
lemma HasUniversalPoints.isBijective_of_isPullback (h_points : c.HasUniversalPoints u)
    (p' : E' ⟶ Y') (t : E ⟶ Y) (h_pb : IsPullback v p' (c.functor.whiskerLeft t) u) :
    c.IsBijective (freeAbMap v) := by
  -- The fibre of `u` over `t y` is represented by the universal point `(x, f)`.
  refine isBijective_of_fibres t h_pb fun A y ↦ ?_
  obtain ⟨B, x, f, h_univ⟩ :
      ∃ (B : C') (x : Y'.obj B) (f : A ⟶ c.functor.obj B), c.IsUnivPoint u (t A y) x f :=
    h_points A (t A y)
  refine isBijective_of_repr ⟨(x, ⟨f⟩), h_univ.apply_eq_map⟩
    (fun D ↦ (bijective_iff_existsUnique _).mpr fun z ↦ ?_) h_univ.coeff_bijective
  -- A point `z` of the fibre comes from `(x, f)` by exactly one map `B ⟶ D`.
  refine (Equiv.ulift.existsUnique_congr fun g ↦ ⟨?_, ?_⟩).mpr
    (h_univ.existsUnique_hom D _ _ z.property)
  · -- the map `g` carries the universal point to its image
    rintro rfl
    exact ⟨rfl, rfl⟩
  · -- the two equations determine the point of the fibre
    rintro ⟨h_map, h_comp⟩
    exact Subtype.ext (Prod.ext h_map (ULift.down_injective h_comp))

/-- If there are universal points on which the coefficients agree, the comparison along `u` is
bijective in all degrees. -/
lemma HasUniversalPoints.isBijective (h_points : c.HasUniversalPoints u) :
    c.IsBijective (freeAbMap u) :=
  h_points.isBijective_of_isPullback _ (𝟙 _) .of_id_snd

/-- If the comparison c has universal points for u: Y' → Y∘φ
(`New.Variety.Comparison.HasUniversalPoints`), then for every subfunctor U of Y the comparison is
bijective in all degrees along the restricted map u⁻¹(U∘φ) → U∘φ. -/
lemma HasUniversalPoints.isBijective_subfunctor (h_points : c.HasUniversalPoints u)
    (U : Subfunctor Y) :
    c.IsBijective (freeAbMap (Y := toFunctor U) ((U.whisker c.functor).fromPreimage u)) := by
  -- the map from the preimage of `U` to `U` is the base change of `u` along the inclusion
  refine h_points.isBijective_of_isPullback (Subfunctor.ι _) U.ι (isPullback_iff.mpr ?_)
  aesop (add simp [ExistsUnique, toFunctor])

/-- With universal points, a subfunctor `U` of `Y` has the cohomology of `Y` for `F` if and only
if its preimage `S` in `Y'` has the cohomology of `Y'` for `F'`. -/
lemma HasUniversalPoints.isCohomEquiv_incl_iff (h_points : c.HasUniversalPoints u)
    (U : Subfunctor Y) {S : Subfunctor Y'} (hS : S = (U.whisker c.functor).preimage u) :
    IsCohomEquiv F (freeAb.map U.ι) ↔ IsCohomEquiv F' (freeAb.map S.ι) := by
  subst hS
  -- the comparison is bijective on `Y` and on `U`, and commutes with the two restrictions
  have h_comm : freeAb.map ((U.whisker c.functor).preimage u).ι ≫ freeAbMap u =
      freeAbMap ((U.whisker c.functor).fromPreimage u) ≫ whiskerLeft c.functor (freeAb.map U.ι) :=
    freeAb.hom_ext fun _ _ ↦ rfl
  exact forall_congr' fun n ↦ bijective_iff_of_comm_sq (map_pull_eq_pull_map h_comm n)
    (h_points.isBijective n) (h_points.isBijective_subfunctor U n)

end Comparison

end ComparisonDescent

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.DenseSubfunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.IsCohomEquiv end GRHReadable.New.Variety.IsCohomEquiv
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Dense subfunctors, Mayer–Vietoris and partitions along idempotents

This file studies the cohomology Hⁿ(Y) = Extⁿ(ℤ[Y], F) of a set-valued functor Y on a category C
with coefficients in a functor F : C → Ab, where ℤ[Y] = `New.Variety.freeAb` Y. A map is an
equivalence for F (`New.Variety.IsCohomEquiv`) if it induces bijections on all Extⁿ(-, F). A
subfunctor U of Y is dense (`New.Variety.IsCohomDense`) if, over every point h_A → Y with h_A =
Hom(A,−), the inclusion of the preimage of U is an equivalence. The Mayer–Vietoris sequence, the
calculus of dense subfunctors and closed classes of functors are used to cut functors into pieces.
When ι attaches commutative rings to objects and `New.Variety.HasPartitions ι F` holds, partitions
along idempotents are dense. Locally constant coefficients on test rings satisfy
`New.Variety.HasPartitions`.

## Main definitions and results

* `New.Variety.mayer_vietoris_shortExact`: 0 → ℤ[U ∩ V] → ℤ[U] ⊕ ℤ[V] → ℤ[U ∪ V] → 0 is short exact.
* `New.Variety.IsCohomDense.isCohomEquiv`: the inclusion of a dense subfunctor is an equivalence.
* `New.Variety.IsClosedClass.freeAb_iSup`: if a closed class contains ℤ[V] for all V in a set of
  subfunctors closed under intersection, it contains ℤ[-] of their finite unions (Mayer–Vietoris).
* `New.Variety.HasPartitions.isCohomDense_partition`: for an idempotent `e`, the maps that kill `e`
  or `1 - e` are dense.
* `New.Variety.HasPartitions.hasZariskiDescent`: Zariski descent for rings `κ` that receive an
  injective map from `ι`, when any two elements of `κ` are comparable for divisibility after a cut
  along an idempotent of `ι`.
* `New.Variety.IsCohomDense.isCohomEquiv_of_fromPreimage`: a map is an equivalence if it is one over
  a dense subfunctor.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsClosedClass`: a class of functors C → Ab that contains every zero functor and, for
  a short exact sequence whose first term lies in it, contains the middle term exactly when it
  contains the last.
* `New.Variety.HasPartitions`: Each idempotent e ≠ 1 of ι(A) has a `New.Variety.IsQuotientByElem`
  A → B, and ι(A) ≅ ι(B₁) × ι(B₂) via maps A → B₁, B₂ implies F(A) ≅ F(B₁) × F(B₂).

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` for sources.
-/

/-! ## Mayer–Vietoris sequence and the calculus of dense subfunctors -/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.GRHReadable.New.Variety.Comparison _root_.Types _root_.CategoryTheory.Types _root_.CategoryTheory.Limits.Types _root_.CategoryTheory.Limits.biprod _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.IsPushout

variable {C : Type _} [Category C] {F} {Y E : C ⥤ Type 1} {U V : Subfunctor Y} {g : E ⟶ Y}

namespace IsCohomDense

/-! ### Dense subfunctors -/

/-- If the subfunctor U of Y is dense for F, then the inclusion U → Y is an equivalence: it
induces bijections H^n(Y,F) → H^n(U,F) for all n. -/
lemma isCohomEquiv (h : IsCohomDense F U) : IsCohomEquiv F (freeAb.map U.ι) := by
  -- It suffices to test on the fibres over the points `y` (`isBijective_of_fibres`); such a fibre
  -- injects into the representable h_A with image the preimage of `U`.
  refine (isBijective_of_fibres (𝟙 _) .of_id_snd fun A y ↦ IsCohomEquiv.bij ?_).eqv
  -- written in the form of the goal that `isBijective_of_fibres` leaves, so that `exact` matches it
  have h_range : range (fibreProd.snd U.ι
        ((Comparison.id F).functor.whiskerLeft (pointMap (NatTrans.app (𝟙 Y) A y)))) =
      U.preimage (pointMap y) := by
    aesop (add simp [toFunctor, fibreProd, fibreProd.snd])
  -- the projection is a monomorphism as a pullback of `U.ι`
  exact (isCohomEquiv_iff_range (hg := isPullback_fibreProd.mono_fst_of_mono) h_range).mpr (h A y)

/-- Let U, V be subfunctors of Y. If V is dense in Y for F (`h`) and U ∩ V, the preimage of U in V,
is dense in V (`k`), then U is dense in Y. -/
lemma trans (h : IsCohomDense F V) (k : IsCohomDense F (U.preimage V.ι)) : IsCohomDense F U := by
  -- Over a point `y`, compare the preimages `U_y` and `V_y` in h_A through `U_y ⊓ V_y`.
  intro A y
  let U_y : Subfunctor (reprBy A) := U.preimage (pointMap y)
  let V_y : Subfunctor (reprBy A) := V.preimage (pointMap y)
  -- `U_y ⊓ V_y ⊆ V_y` is an equivalence by `k`, and `V_y ⊆ h_A` is one by `h`.
  have h_inf : IsCohomEquiv F (freeAb.map (U_y ⊓ V_y).ι) := by
    have h_comp : IsCohomEquiv F
        (freeAb.map ((U.preimage V.ι).preimage (V.fromPreimage (pointMap y))).ι ≫
          freeAb.map V_y.ι) :=
      (k.preimage (fromPreimage V (pointMap y))).isCohomEquiv.comp_iff.mpr (h A y)
    -- the composite of the two inclusions is injective with image `U_y ⊓ V_y`
    rwa [← freeAb.map_comp, isCohomEquiv_iff_range (U := U_y ⊓ V_y) (by aesop (add simp toFunctor))]
      at h_comp
  -- `U_y ⊓ V_y ⊆ U_y` is an equivalence by `h`, so `U_y ⊆ h_A` is one by cancellation.
  refine (h.preimage (U_y.ι ≫ pointMap y)).isCohomEquiv.comp_iff.mp ?_
  -- again the composite of the two inclusions has image `U_y ⊓ V_y`
  rwa [← freeAb.map_comp, isCohomEquiv_iff_range (U := U_y ⊓ V_y) (by aesop (add simp toFunctor))]

/-- A subfunctor that contains a dense subfunctor is dense. -/
lemma mono (h : IsCohomDense F U) (hU : U ≤ V) : IsCohomDense F V := by
  -- the preimage of `V` in the dense subfunctor `U` is all of `U`
  exact h.trans (of_top_le fun A x _ ↦ hU A x.prop)

/-- A subfunctor W of E that contains the preimage under p : E → Y of a dense subfunctor is
dense. -/
lemma of_preimage_le (h : IsCohomDense F U) (p : E ⟶ Y) {W : Subfunctor E}
    (hW : U.preimage p ≤ W) : IsCohomDense F W :=
  (h.preimage p).mono hW

lemma inf (h : IsCohomDense F U) (hV : IsCohomDense F V) : IsCohomDense F (U ⊓ V) := by
  -- in `U`, the preimage of `U ⊓ V` contains the preimage of `V`, which is dense
  exact h.trans (hV.of_preimage_le U.ι fun A x hx ↦ ⟨x.prop, hx⟩)

end IsCohomDense

end New.Variety

/-!
## Closed classes of functors

Properties of closed classes of functors C → Ab (`New.Variety.IsClosedClass`), used to prove a
property of ℤ[Y] for many set-valued functors Y by cutting them up.
-/

/-!
## Locally constant coefficients on test rings

`New.Variety.hasPartitions_locConstCoeff`: test rings (`New.Variety.IsTest`) can be cut along
idempotents, and the coefficient `New.Variety.locConstCoeff Λ` of locally constant functions
`Spec A → Λ` turns a product of two rings into a product of groups.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.RelativeChains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- The subgroup of locally zero elements of N(A): the s such that the maps A → B killing s form
a subfunctor of h_A that is dense for F. -/
def locallyZero (F N : AbFunctor C) (A : C) : AddSubgroup (N.obj A) :=
  AddSubgroup.ofSub {s : N.obj A | IsCohomDense F ((zeroSection N).preimage (pointMap s))}
    -- `0` is locally zero: every map kills it.
    ⟨0, IsCohomDense.of_top_le fun _ _ _ ↦ map_zero (N.map _).hom⟩
    -- a difference dies where both sections die, and that intersection is dense
    fun _ hs _ ht ↦ (hs.inf ht).mono fun _ _ h_both ↦ (N.map _).hom.ker.add_mem h_both.1 (by aesop)

/-- If every section of N is locally zero for F (`New.Variety.locallyZero`), then Ext^n(N, F) = 0
for all n. -/
theorem cohomology_eq_zero_of_locallyZero {N : AbFunctor C}
    (h_zero : ∀ (A : C) (s : N.obj A), s ∈ locallyZero F N A) (n : ℕ) (x : H N F n) :
    x = 0 := by
  -- Let `M = ℤ[N] / ℤ[0]` and let `K` be the kernel of the onto map `π : M ⟶ N`. The zero section
  -- is dense in `N`, so `M` is acyclic; and `K` is again locally zero. Induct on `n`, for all `N`
  -- at once, along the long exact sequence of `0 ⟶ K ⟶ M ⟶ N ⟶ 0`.
  induction n using Nat.strong_induction_on generalizing N with | _ n ih
  let M := relFreeAb (zeroSection N)
  let π : M ⟶ N := abCoker.desc (freeAb.desc (fun _ ↦ id) (by simp))
    (freeAb.hom_ext fun _ s ↦ (add_zero _).trans s.property)
  have π_surj (A : C) : Surjective (π.app A) := fun s ↦ ⟨relFreeAb.mk _ s, add_zero _⟩
  have zero_dense : IsCohomDense F (zeroSection N) := fun A s ↦ (h_zero A s).isCohomEquiv
  have M_acyclic := (relFreeAb.isCohomEquiv_iff_subsingleton_rel _).1 zero_dense.isCohomEquiv n
  have M_zero (A : C) : ∀ s : M.obj A, s ∈ locallyZero F M A :=
    relFreeAb.mem_of_mk_mem _ fun s ↦ (h_zero A s).mono fun _ _ hs ↦ relFreeAb.mk_eq_zero hs
  have K_zero (A : C) (s : (kerComplex π).X₁.obj A) : s ∈ locallyZero F _ A :=
    (M_zero A s.val).mono fun _ _ hs ↦ Subtype.ext hs
  -- `Ext^n(N, F) → Ext^n(M, F)` is injective, as `Ext^m(K, F) = 0` for `m < n`
  have inj : Injective ((LongExactSeq.contravariant (kerComplex_shortExact π_surj) F).f n) :=
    LongExactSeq.f_injective_of_g_surjective _ fun m hm y ↦
      ⟨0, (map_zero _).trans (ih m hm K_zero y).symm⟩
  exact inj (M_acyclic.elim _ _)

/-- Let `α : M → N` be a map of functors from `C` to abelian groups. Call an element `s` of `M(c)`
locally zero for `F` if the maps `c → d` that kill `s` form a subfunctor of h_c that is dense for
`F`, meaning that its inclusion into h_c, pulled back along every point h_A → h_c, induces
bijections on all `Ext^n(−, F)`. If every section of the kernel of `α` is locally zero for `F`
(`h_ker`), and so is every section of its objectwise cokernel `abCoker α` (`h_coker`), then `α`
induces bijections on all `Ext^n(−, F)`. -/
lemma isCohomEquiv_of_locallyZero
    (h_ker : ∀ (c : C) (s : M.obj c), α c s = 0 → s ∈ locallyZero F M c)
    (h_coker : ∀ (c : C) (t : N.obj c), abCoker.π α c t ∈ locallyZero F (abCoker α) c) :
    IsCohomEquiv F α := by
  -- Factor `α` through its image `I`, the kernel of `abCoker.π α`. The map onto `I` has a locally
  -- zero kernel, and the inclusion of `I` has a locally zero cokernel; both are acyclic by
  -- `cohomology_eq_zero_of_locallyZero`.
  let I := (kerComplex (abCoker.π α)).X₁
  let onto : M ⟶ I :=
    ⟨fun A ↦ ofHom ((α.app A).1.codRestrict _ fun s ↦ (eq_zero_iff _).2 ⟨s, rfl⟩), fun _ _ f ↦
      ext fun s ↦ Subtype.ext (α.naturality_apply f s)⟩
  have onto_surj (A : C) : Surjective (onto.app A) :=
    fun y ↦ ((eq_zero_iff _).1 y.property).imp fun _ ↦ Subtype.ext
  have ker_acyclic : ∀ n (x : H (kerComplex onto).X₁ F n), x = 0 :=
    cohomology_eq_zero_of_locallyZero fun A s ↦
      (h_ker A s.val (congrArg Subtype.val s.property)).mono fun _ _ hs ↦ Subtype.ext hs
  have eqv_onto : IsCohomEquiv F onto :=
    -- The ascription `( … :)` elaborates the term before unifying with the goal; without it
    -- elaboration times out.
    (isCohomEquiv_quotient_of_acyclic (kerComplex_shortExact onto_surj) ker_acyclic :)
  have cok_acyclic n : Subsingleton (H (abCoker α) F n) :=
    subsingleton_of_forall_eq 0
      (cohomology_eq_zero_of_locallyZero (fun A ↦ Quot.ind (h_coker A)) n)
  have eqv_incl : IsCohomEquiv F (kerComplex (abCoker.π α)).f :=
    (isCohomEquiv_iff_subsingleton
      (kerComplex_shortExact (α := abCoker.π α) fun _ ↦ mk_surjective)).2 cok_acyclic
  exact (eqv_onto.comp_iff.2 eqv_incl : IsCohomEquiv F (onto ≫ (kerComplex (abCoker.π α)).f))

/-- `New.Variety.isCohomEquiv_of_locallyZero`, with its two hypotheses given as one conjunction. -/
lemma LocalIso.isCohomEquiv
    (h :
      (∀ (c : C) (s : M.obj c), α c s = 0 → s ∈ locallyZero F M c) ∧
      ∀ (c : C) (t : N.obj c), abCoker.π α c t ∈ locallyZero F (abCoker α) c) :
    IsCohomEquiv F α :=
  isCohomEquiv_of_locallyZero h.1 h.2

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Divided power ideal, p-adic test rings, tilt, Witt vectors and reduction modulo p

This file sets up basic objects of the p-adic and crystalline comparison, for a prime p.
O_C = `New.OC` is the ring of integers of ℂ_p, O♭ = `New.Period.OFlat` is its tilt, and
ξ = `New.Period.xi` generates ker θ in A_inf = W(O♭). The prime p is implicit in `New.Period.OFlat`
and `New.Period.xi`. The file defines the ideal 𝔡(S) of the x with n! ∣ x^n for all n, and
categories of p-complete p-torsion-free test rings. Finally, it collects the commutative algebra of
flatness, reduction modulo an element and Witt vectors that is used throughout the p-adic
comparison.

## Main definitions and results

* `New.Variety.pdIdeal`: the ideal 𝔡(S) of the x with n! ∣ x^n for all n.
  `New.Variety.pdIdeal_le_comap`: ring maps send 𝔡(B) into 𝔡(k).
* `New.Variety.IsCompleteTorsionFree` and `New.Variety.CrysTest`: p-torsion-free p-complete rings,
  and the category of such S-algebras. `New.Variety.CrysTest.restrictScalars` restricts scalars.
* `New.Variety.baseChangeMap`, `New.Variety.HasFlatBaseChange`: the map M ⊗ H^n(N, Φ) → H^n(N,
  M ⊗ Φ), and the statement that it is bijective for flat M.
* `New.Variety.IsCell`, `New.Variety.PadicTest`: cells, and p-adic tests, which are non-empty
  products S of cells with a map from O_C = `New.OC`.
* `New.Variety.PadicTest.tilt`, `New.Variety.algCompletion`, `New.Variety.wittFunctor`,
  `New.Variety.periodAlg`: tilt, p-adic completion, Witt vectors, and the completion of T ⊗ W(b)
  over A_inf.

Notions from other files:
* `New.Variety.Comparison`: A comparison from F on C to F' on C': a functor φ: C' → C with a natural
  transformation β: F∘φ → F'.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.Completion`,
`Lib.PadicComparison.Descent.AlmostDescent` and `Lib.PadicComparison.HodgeTate.PeriodMap` for
sources.
-/

noncomputable section

namespace New.Variety

/-!
## The divided power ideal and p-complete p-torsion-free test rings

No divided power structure is chosen.
-/

/-!
## The test category and coefficient functors

The test category and the coefficient functors of the p-adic comparison theorems. Cohomology
`New.Variety.H` N F n is an Ext group of functors C → Ab, and `New.Variety.moduleCoeff` makes a
functor to modules into coefficients.
-/

section PadicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AdicCompletion _root_.GRHReadable.New.Period _root_.WittVector _root_.ModuleCat _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S] (p : ℕ) [ThePrime p]
  (T M : Type) [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

/-! ### Tensor products of coefficients -/

variable {Φ}

variable (S) [Algebra Ainf T]

/-! ### Cells and p-adic tests -/

namespace PadicTest

variable {p} (c : PadicTest)

instance instAlgebraOCProdRing : Algebra OC c.ProdRing := c.structureMap.toAlgebra

instance instCategory : Category PadicTest :=
  {Hom := (·.ProdRing →ₐ[OC] ·.ProdRing), id c := .id .., comp f := (·.comp f)}

/-- The functor from p-adic tests to commutative O_C-algebras sending a test to its product ring
S with its structure map. -/
def algFunctor : PadicTest ⥤ CommAlg OC where
  obj c := CommAlgCat.of OC c.ProdRing
  map := CommAlgCat.ofHom

/-- The functor from p-adic tests to commutative O^♭-algebras sending a test S to its tilt S^♭. -/
def tilt : PadicTest ⥤ CommAlg OFlat where
  obj c := CommAlgCat.of OFlat c.TiltRing
  map {c c'} f :=
    CommAlgCat.ofHom ⟨tiltMap (RingHomClass.toRingHom (F := c.ProdRing →ₐ[OC] c'.ProdRing) f),
      fun a ↦ by
        have h_comp : f.toRingHom.comp c.structureMap = c'.structureMap := f.comp_algebraMap
        exact (tiltMap_comp c.structureMap _ a).symm.trans
          (congrArg (fun g ↦ tiltMap g a) h_comp)⟩
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun a ↦ tiltMap_id a)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun a ↦ tiltMap_comp _ _ a)

end PadicTest

open _root_.GRHReadable.New.Variety.PadicTest _root_.Int

/-! ### Completion, Witt vectors and functors of points -/

end PadicTests

/-!
## Flatness, reduction modulo an element and Witt vectors

* `New.Variety.pFlat`: the nonzero nonunit p♭ = ξ mod p of O♭. `New.Variety.IsPerfectTorsionFree` is
  the class of perfect, p♭-torsion-free O♭-algebras.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.NoetherNormalization
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Projective Noether normalisation and homogeneous coordinates of embedded points

Let k be a field. For a tuple `g : ι → L`, `New.Variety.CutsOutLocus.IsHomogeneousSolution k g w`
says that every homogeneous polynomial over k that vanishes at g also vanishes at w. The file proves
projective Noether normalisation by linear forms in characteristic zero and constructs its Galois
closure.

## Main definitions and results

* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the linear forms `Λ₀, …, Λ_d` are a Noether
  normalisation of the cone, that is, their values at `g` are independent and the cone is integral
  over them.
* `New.Variety.CutsOutLocus.exists_isNoetherNormalization`: such forms exist for a non-zero finite
  tuple `g` over a field `k` of characteristic zero.
* `New.Variety.CutsOutLocus.IsNoetherNormalization.GaloisClosure`,
  `New.Variety.CutsOutLocus.IsNoetherNormalization.nonempty_galoisClosure`: the Galois closure of
  the normalisation, a finite algebra `B` over `k[X₀, …, X_d]` with points `b σ` of the cone,
  indexed by a finite group.
* `New.Variety.IsCoordsWithUnit.exists_universal_chart`,
  `New.Variety.IsCoordsWithUnit.exists_mem_open_of_isUnit`: a point ξ over a field F with
  coordinates g spreads out and specialises to the vectors w with w i (resp. aeval w b) a unit that
  satisfy the homogeneous relations of g.
* `New.Variety.IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution`: over an
  algebraically closed k, a global function takes one constant value on all such specialisations.

Notions from other files:
* `New.LineBundle.IsHomogeneousCoords`: v is a vector of homogeneous coordinates of the point t for
  L: t lands in U_j exactly when v_j is a unit, and then g_jk(t) = v_k/v_j.
* `New.Variety.IsOpenSubfunctor`: V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A
  such that, for φ: A → B, φ(x) ∈ V(B) iff φ(I)B = B.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

/-!
## Noether normalisation of a cone by linear forms

Noether normalisation is stated for coordinate vectors instead of varieties. A tuple `g : ι → L`
stands for the cone cut out by the homogeneous polynomials over `k` that vanish at `g`.
-/

section NoetherNormalization

open _root_.Fin _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Function _root_.GRHReadable.Finite _root_.Finite _root_.IsScalarTower _root_.FaithfulSMul _root_.Algebra _root_.IsScalarTower.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.RingHom _root_.Algebra.RingHom

namespace New.Variety.CutsOutLocus

variable {k L ι A B C : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
  {u : A} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  {g : ι → B} {v : ι → A} {d : ℕ} (Λ : Fin (d + 1) → homogeneousSubmodule ι k 1)
  {F : MvPolynomial ι k} (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L)

/-! ### The cone of a coordinate vector -/

lemma IsHomogeneousSolution.refl : IsHomogeneousSolution k v v := by tauto

/-! ### Noether normalisation -/

end New.Variety.CutsOutLocus

end NoetherNormalization

/-!
## Homogeneous coordinates of points of an embedded variety

Points of a scheme Y over Spec R with values in k-algebras A (`New.Variety.PointsIn`) are described
by homogeneous coordinates for a line bundle L that embeds Y (`New.LineBundle.IsProjEmbedding`,
finite index set ι).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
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

section TensoringClasses

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.AddCommGrpCat

variable {C : Type 1} [Category.{0} C] {N K : AbFunctor C}
set_option backward.isDefEq.respectTransparency false

/-- Let `N` and `K` be functors with flat values and `ξ` a class in `Ext² (N, K)`. Then `ξ` can
be tensored with every functor, flat or not, compatibly: there is a family of classes in
`Ext² (S ⊗ φ^* N, S ⊗ φ^* K)`, for every functor `φ : D ⥤ C` and every `S` on `D`, that commutes
with classes between the `S`, is the restricted and tensored `ξ` for `S` with flat values, and is
compatible with restriction (`New.Variety.IsTensorClass`). -/
lemma exists_isTensorClass [HasFlatValues N] [HasFlatValues K] (ξ : H N K 2) :
    ∃ h : TensorClassFamily N K, IsTensorClass ξ h := by
  -- Cover N twice by sums of representables: ξ is the product of two extension classes and a map u.
  -- The two sequences stay exact after restricting and tensoring, which defines the new classes.
  -- `g M` is the cover of `M`; its extension class maps Extⁿ(ker, F) onto Extⁿ⁺¹(M, F) (`h_onto`).
  have h_cover : ∀ M : AbFunctor C, ∃ (ι : Type 1) (c : ι → C)
      (g : freeAb.obj (sigma fun i : ι ↦ reprBy (c i)) ⟶ M) (h_ses : (kerComplex g).ShortExact),
      ∀ (F : AbFunctor C) (n : ℕ),
        Function.Surjective ((LongExactSeq.contravariant h_ses F).δ n) :=
    fun M ↦ exists_acyclic_cover M
  choose ι c g h_exact h_onto using h_cover
  -- the values of the kernel of a cover are subgroups of free groups, so flat
  have h_flat_ker (M : AbFunctor C) : HasFlatValues (kerComplex (g M)).X₁ :=
    ⟨fun A ↦
      have := HasFlatValues.flat A (F := freeAb.obj (sigma fun i ↦ reprBy (c M i)))
      inferInstanceAs (Module.Flat ℤ ((g M).app A).hom.toIntLinearMap.ker)⟩
  let N₁ : AbFunctor C := (kerComplex (g N)).X₁
  -- ξ comes from degree 1 on the kernel N₁ and that from degree 0, so from a map u (`h_onto`)
  obtain ⟨u, rfl⟩ : ∃ u : (kerComplex (g N₁)).X₁ ⟶ K,
      (h_exact N).extClass.comp ((h_exact N₁).extClass.comp (.mk₀ u) rfl) rfl = ξ :=
    (h_onto N K 1).comp ((h_onto N₁ K 0).comp (Ext.mk₀_bijective _ K).surjective) ξ
  -- the cover of a flat M, restricted along φ, stays exact after tensoring with any functor
  have h_ses_tensor {D : Type 1} [Category.{0} D] (φ : D ⥤ C) (M : AbFunctor C) [HasFlatValues M]
      (S : AbFunctor D) :
      (ShortComplex.mk
        ((abTensor.flip.map (φ.whiskerLeft (kerComplex (g M)).f)).app S)
        ((abTensor.flip.map (φ.whiskerLeft (g M))).app S)
        (((kerComplex (g M)).map (restrictAlong φ)).map (abTensor.obj S)).zero).ShortExact :=
    abTensor_shortExact (G := φ ⋙ M) (G' := φ ⋙ (kerComplex (g M)).X₁)
      ((h_exact M).map_of_exact (restrictAlong φ)) S
  refine ⟨fun D _ φ S ↦ (h_ses_tensor φ N S).extClass.comp
      ((h_ses_tensor φ N₁ S).extClass.comp
        (.mk₀ ((abTensor.flip.map (φ.whiskerLeft u)).app S)) rfl) rfl,
    { comm := ?_, eq_of_flat := ?_, restrict := ?_ }⟩
  · intro D instD φ S S' y
    induction y using DirectSum.induction_on with
    | of a y =>
      -- y passes each extension class with the sign (-1) ^ a (`extClass_sign_comm`), and the two
      -- signs cancel; it passes the map induced by u by `naturality`
      -- (`map_of` and the `flip` simp lemmas are excluded)
      simp [N₁, ← comp_of, comp_assoc, naturality, smul_smul,
        comp_assoc_of_eq (extClass_sign_comm (h_ses_tensor φ _) _), ← mul_pow,
        -map_of, -Functor.flip_obj_obj, -Functor.flip_map_app]
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']
  · intro D instD φ S instS
    -- exact functors respect Yoneda products, extension classes and `mk₀`; then both sides are the
    -- same class, written with `abTensor.flip` or `abTensor`
    simp only [map_of, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_mk₀]
    rfl
  · intro D instD φ S E instE ψ
    -- likewise
    simp only [map_of, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_mk₀]
    rfl

end TensoringClasses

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

/-! ### Total cohomology over a slice -/

/-! ### Tests over a ring, coefficients, families of ideals, theories -/

variable {A : Type} [CommRing A] {ℓ : ℕ} [InvertsPrime A ℓ] (g : C ⥤ TestOver A)
  (ι : C ⥤ CommRingCat.{0})

variable {g : C ⥤ TestOver A} {ι : C ⥤ CommRingCat.{0}} (I : IdealFamily ι)

/-! ### The theory of locally constant functions -/

variable (Θ : Theory g) (I : IdealFamily (ringOf g)) (M : TorsionCoeff g)

/-- For a coefficient M along g and a set-valued functor X on C, the restriction of M to the
category of elements of X along the projection (c, x) ↦ c. -/
protected def TorsionCoeff.onElements : TorsionCoeff (elementsProj X ⋙ g) where
  functor := elementsProj X ⋙ M.functor
  prime_smul_eq_zero a := M.prime_smul_eq_zero a.1
  zariski_descent Y U hU a y := by
    -- Maps out of the point `a` are maps out of `a.1` (`hasUniversalPoints_reprBy_elements`), so it
    -- suffices to show that the sieve `V` of the `f` out of `a.1` that carry `y` into `U` is dense
    -- for `M.functor`.
    let V : Subfunctor (reprBy a.1) :=
      { obj d := {f | ⟨⟨f.1, rfl⟩⟩ ∈ (U.preimage (pointMap y)).obj ⟨_, X.map f.1 a.2⟩}
        map g f hf := (U.preimage (pointMap y)).map (CategoryOfElements.homMk
          ⟨_, X.map f.1 a.2⟩ ⟨_, X.map (f.1 ≫ g) a.2⟩ g (X.map_comp_apply ..).symm) hf }
    -- `V` is locally everything, because `U` is so at the image of `y` under `f`.
    have hV : IsZariskiLocallyTop (ringOf g) V :=
      fun d f m hm ↦ by
        obtain ⟨r, hr, h_mem⟩ := hU ⟨_, X.map f.1 a.2⟩ (Y.map ⟨f.1, rfl⟩ y) m hm
        exact ⟨r, hr, fun e k hk ↦ by
          simpa only [← Y.map_comp_apply] using!
            h_mem ⟨_, X.map (f.1 ≫ k) a.2⟩ ⟨k, (X.map_comp_apply ..).symm⟩ hk⟩
    refine ((hasUniversalPoints_reprBy_elements a).isCohomEquiv_incl_iff V ?_).1
      (M.zariski_descent hV).isCohomEquiv
    -- `V` pulls back to the preimage of `U`.
    ext @⟨d, x⟩ ⟨f : a.1 ⟶ d, rfl : X.map f a.2 = x⟩
    rfl

end Theories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ChernClass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

section TateModule

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.Polynomial _root_.Module _root_.GRHReadable.New.Variety.TotalH _root_.Function _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.NeZero _root_.AddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  (g : C ⥤ TestOver A)

/-! ### The Kummer sequence and the Tate module -/

/-- The Kummer short complex 𝕋 → Hom(ℚ, G_m) → G_m of functors along g, formed by evaluation at
1 and its kernel 𝕋, the Tate module. -/
abbrev kummerSeq : ShortComplex (AbFunctor C) :=
  -- the kernel sequence of evaluation at 1 on homomorphisms from `ℚ` to the units
  kerComplex
    (M :=
      CategoryTheory.Functor.mk (fun c ↦ of (ℚ →+ (ringOf g ⋙ Gm) c)) fun f ↦
        ofHom (AddMonoidHom.compHom ((ringOf g ⋙ Gm).map f).hom))
    (G := ringOf g ⋙ Gm) {app _ := ofHom (AddMonoidHom.eval 1)}

/-- The Tate module 𝕋 of the multiplicative group along g: its value at c is the group of
homomorphisms χ from ℚ to the units of g(c) with χ(1) = 1. It is the first term `X₁` of the
Kummer complex `New.Variety.kummerSeq`, that is, the kernel of evaluation at 1,
Hom(ℚ, G_m) → G_m. A member χ is a compatible system χ(1/n) of n-th roots of unity for all
n ≥ 1, so all primes are included, not only ℓ. -/
abbrev tateModule : AbFunctor C := (kummerSeq g).X₁

instance instHasFlatValuesTateModule : HasFlatValues (tateModule g) where
  flat c := by
    -- Homomorphisms from `ℚ` form a `ℚ`-vector space, so their subgroups are torsion-free.
    let : Module ℚᵐᵒᵖ (ℚ →+ (ringOf g ⋙ Gm) c) := AddMonoidHom.instDomMulActModule
    have : HasUniqueDiv (ℚ →+ (ringOf g ⋙ Gm).obj c) :=
      HasUniqueDiv.of_isTorsionFree ℚᵐᵒᵖ (ℚ →+ (ringOf g ⋙ Gm) c)
    exact inferInstanceAs (Flat ℤ (AddMonoidHom.ker _))

/-- Along a functor g to tests over A, the Kummer sequence 0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0, with
last map evaluation at 1, is short exact. -/
lemma shortExact_kummerSeq : (kummerSeq g).ShortExact := by
  -- Evaluation at 1 is onto: g(c) is absolutely integrally closed, so every unit has a compatible
  -- system of roots.
  refine kerComplex_shortExact fun (c : C) (y : (ringOf g ⋙ Gm).obj c) ↦ ?_
  obtain ⟨χ, hχ⟩ :=
    exists_compatible_roots (h := (g c).property.toIsAbsIntegrallyClosed) (.ofMul y.down)
  let up : Additive ((ringOf g).obj c)ˣ →+ (ringOf g ⋙ Gm).obj c := .mk' ULift.up fun _ _ ↦ rfl
  exact ⟨up.comp χ, congrArg ULift.up hχ⟩

variable [u : InvertsPrime A ℓ]

/-! ### A generator of the Tate module modulo ℓ -/

/-- For a prime ℓ invertible in a local, absolutely integrally closed ring A, there is a
homomorphism χ from ℚ to A^× with χ(1) = 1 such that χ(1/ℓ) is a root of the ℓ-th cyclotomic
polynomial. -/
def compatibleRootsOfUnity :
    {χ : Multiplicative ℚ →* Aˣ //
      χ (Multiplicative.ofAdd 1) = 1 ∧
      (cyclotomic ℓ A).IsRoot (χ (Multiplicative.ofAdd (1 / ℓ)))} :=
  Nonempty.some <| by
    -- Take a root ζ of the cyclotomic polynomial; it is a unit with ζ ^ ℓ = 1. Choose a compatible
    -- system of roots χ of ζ, with χ 1 = ζ, and rescale it to s ↦ χ (ℓ * s).
    obtain ⟨ζ, hζ⟩ : ∃ ζ : A, (cyclotomic ℓ A).IsRoot ζ :=
      IsAbsIntegrallyClosed.exists_root _ (cyclotomic.monic ℓ A)
        (by simp [natDegree_cyclotomic, pos])
    have hζ_pow : ζ ^ ℓ = 1 := isRoot_of_unity_of_root_cyclotomic (by aesop) hζ
    obtain ⟨χ, hχ⟩ :
        ∃ χ : ℚ →+ Additive Aˣ, χ 1 = Additive.ofMul (Units.ofPowEqOne ζ ℓ hζ_pow (ne ℓ)) :=
      exists_compatible_roots _
    exact ⟨(ℓ • χ).toMultiplicativeLeft, by simp [hχ], by simpa [← map_nsmul, hχ] using hζ⟩

lemma compatibleRootsOfUnity_ofAdd_one :
    (compatibleRootsOfUnity (A := A) (ℓ := ℓ)).val (Multiplicative.ofAdd 1) = 1 :=
  compatibleRootsOfUnity.property.left

lemma isRoot_cyclotomic_compatibleRootsOfUnity :
    (cyclotomic ℓ A).IsRoot
      ((compatibleRootsOfUnity (A := A) (ℓ := ℓ)).val (Multiplicative.ofAdd (1 / ℓ))) :=
  compatibleRootsOfUnity.property.right

/-- The section ε of the Tate module `New.Variety.tateModule` along g, as a map from the constant
functor ℤ (the free abelian group on the one-point functor). At c it is the homomorphism
`New.Variety.compatibleRootsOfUnity` χ: ℚ → Aˣ, with χ(1) = 1 and χ(1/ℓ) a root of the ℓ-th
cyclotomic polynomial, followed by the structure map A → g(c). -/
def tateGen : freeAb (onePointFunctor C) ⟶ tateModule g :=
  -- at `c`, the image of `compatibleRootsOfUnity` under the structure map of `g c`, which still
  -- sends 1 to 1
  freeAb.desc
    (fun c _ ↦
      ⟨AddMonoidHom.comp (AddMonoidHom.mk' ULift.up fun _ _ ↦ rfl)
          ((Units.map (algebraMap A (g c).1).1).comp compatibleRootsOfUnity.1).toAdditiveRight,
        Gm.ext.2 ((congrArg (fun x : Aˣ ↦ algebraMap A (g c).1 x)
          compatibleRootsOfUnity_ofAdd_one).trans (map_one _))⟩)
    (by
      intros
      congr
      ext
      exact Gm.ext.2 ((g.map _).1.hom.2 _).symm)

end TateModule

section TateAction

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.Polynomial _root_.Module _root_.GRHReadable.New.Variety.TotalH _root_.Function _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.NeZero _root_.AddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} [u : InvertsPrime A ℓ] {S S' P F : AbFunctor C}

/-- For t in the Tate module at c, the value t(1/ℓ) is an ℓ-th root of unity of the ring g(c):
ℓ • t(1/ℓ) = t(1), which is the unit 1 (written 0, as the group of units is written additively). -/
lemma tateModule_apply_inv_mem_rootsOfUnity {c : C} (t : tateModule g c) :
    (t.val (1 / ℓ)).down ∈ rootsOfUnity ℓ ((ringOf g).obj c) := by
  have h_pow : ℓ • t.val (1 / ℓ) = 0 := by
    calc ℓ • t.val (1 / ℓ) = (ℓ • t.val.comp (.mulRight (ℓ : ℚ)⁻¹)) 1 := by simp
      _ = t.val 1 := by rw [AddMonoidHom.nsmul_comp_mulRight_inv_natCast]
      _ = 0 := t.property
  exact congrArg ULift.down h_pow

/-- For a ring map ψ from g(c) to K, the additive map t ↦ ψ(t(1/ℓ)) from the Tate module at c to
the ℓ-th roots of unity of K, written additively. -/
def tateRoot {c : C} {K : Type} [CommRing K] (ψ : (ringOf g).obj c →+* K) :
    tateModule g c →+ Additive (rootsOfUnity ℓ K) :=
  (restrictRootsOfUnity ψ ℓ).toAdditive.comp
    (.mk' (fun t ↦ ⟨(t.val (1 / ℓ)).down, tateModule_apply_inv_mem_rootsOfUnity t⟩) fun _ _ ↦ rfl)

/-- For a ring map ψ from g(c) to a domain K, the image ψ(ε(1/ℓ)) of the section
ε = `New.Variety.tateGen` is a primitive ℓ-th root of unity. -/
lemma isPrimitiveRoot_tateRoot_tateGen {c : C} {K : Type} [CommRing K] [IsDomain K]
    (ψ : (ringOf g).obj c →+* K) :
    IsPrimitiveRoot (tateRoot ψ (tateGen g c (.of ⟨⟩))).val ℓ := by
  -- ψ(ε(1/ℓ)) is the image of a root of the ℓ-th cyclotomic polynomial, and ℓ ≠ 0 in K
  let φ : A →+* K := ψ.comp (algebraMap A (g c).obj)
  have h_unit : IsUnit (ℓ : K) := by simpa using (InvertsPrime.isUnit_prime (A := A)).map φ
  have h_ne_zero : NeZero (ℓ : K) := ⟨h_unit.ne_zero⟩
  have h_val : ((tateRoot ψ (tateGen g c (.of ⟨⟩))).val : K) =
      φ ((compatibleRootsOfUnity (A := A)).val (.ofAdd (1 / ℓ))) := by
    simp only [tateRoot, tateGen, freeAb.desc_of]
    rfl
  have h_root : (cyclotomic ℓ K).IsRoot ((tateRoot ψ (tateGen g c (.of ⟨⟩))).val : K) := by
    rw [h_val, ← map_cyclotomic ℓ φ]
    exact isRoot_cyclotomic_compatibleRootsOfUnity.map
  exact IsPrimitiveRoot.coe_units_iff.mp (isRoot_cyclotomic_iff.mp h_root)

/-- Let A be local and absolutely integrally closed, with the prime ℓ invertible in A. If ℓ kills
every value of S and F satisfies Zariski descent along g (a subfunctor that contains everything near
each maximal ideal of the rings g(c) is dense for F), then the map S → S ⊗ 𝕋, x ↦ x ⊗ ε, induces
bijections on all Ext^n(−, F). Here 𝕋 is the Tate module and ε = `New.Variety.tateGen`. -/
lemma isCohomEquiv_tensorPoint_tateGen (hS : ∀ (c : C) (x : S c), ℓ • x = 0)
    (hF : HasZariskiDescent (ringOf g) F) :
    IsCohomEquiv F (tensorPoint (tateGen g) S) := by
  -- The map is locally bijective. In the localization at a maximal ideal, a domain, ζ = ε (1 / ℓ)
  -- is a primitive ℓ-th root of unity. So s ⊗ ε = 0 forces s = 0; and every t in the Tate module
  -- is i • ε plus an element t' that is locally divisible by ℓ, so that s ⊗ t' is locally zero.
  let ε {c : C} : tateModule g c := tateGen g c (.of ⟨⟩)
  -- The localization at a maximal ideal is a local domain, absolutely integrally closed.
  have h_local {d : C} (m : Ideal ((ringOf g).obj d)) [m.IsPrime] :
      IsAbsIntegrallyClosedLocal (Localization.AtPrime m) :=
    (IsTest.exists_valuationSubring_atPrime (g d).property m).left
  -- It suffices that kernel and cokernel are locally zero; by Zariski descent this is tested near
  -- each maximal ideal m, along each map f from c.
  have h_prim {c d : C} (f : c ⟶ d) (m : Ideal ((ringOf g).obj d)) [m.IsPrime] :
      IsPrimitiveRoot (tateRoot ((algebraMap _ (Localization.AtPrime m)).comp
        ((ringOf g).map f).hom) (ε (c := c))).val ℓ :=
    isPrimitiveRoot_tateRoot_tateGen _
  refine LocalIso.isCohomEquiv ⟨?_, ?_⟩
  · -- Kernel: the discrete logarithm l to the base ζ turns s ⊗ ε = 0 into l ζ • s = 0.
    rintro c (s : S c) hs
    refine hF fun d f m hm ↦ ?_
    let ψ : (ringOf g).obj c →+* Localization.AtPrime m :=
      (algebraMap _ (Localization.AtPrime m)).comp ((ringOf g).map f.down).hom
    have hζ : IsPrimitiveRoot (tateRoot ψ ε).val ℓ := h_prim f.down m
    have h_zmod : Module (ZMod ℓ) (S c) := zmodModule (hS c)
    let l : Additive (rootsOfUnity ℓ (Localization.AtPrime m)) ≃+ ZMod ℓ :=
      (hζ.zmodEquivZPowers.trans (MulEquiv.toAdditive (MulEquiv.subgroupCongr hζ.zpowers_eq))).symm
    have hl : l (tateRoot ψ ε) ≠ 0 :=
      l.map_ne_zero_iff.mpr fun h ↦ hζ.ne_one Fact.out (congrArg Subtype.val h)
    -- pair s ⊗ t with l (tateRoot ψ t) ∈ ZMod ℓ, which acts on S c
    let pairing : S c →ₗ[ℤ] tateModule g c →ₗ[ℤ] S c :=
      ((l.toAddMonoidHom.comp (tateRoot ψ)).toIntLinearMap.smulRight 1).flip
    have h_tmul : s ⊗ₜ[ℤ] ε = 0 := hs
    have h_smul : l (tateRoot ψ ε) • s = 0 := by
      simpa [pairing] using congrArg (lift pairing) h_tmul
    obtain rfl : s = 0 := (smul_eq_zero_iff_right hl).mp h_smul
    exact ⟨1, m.one_notMem, fun b f' _ ↦ map_zero (S.map _).hom⟩
  · -- Cokernel: t (1 / ℓ) = ζ ^ i at m, so y = t' (1 / ℓ) is 1 at m for t' = t - i • ε.
    intro c t
    refine t.inductionOn (fun s t ↦ hF fun d f m hm ↦ ?_) fun _ _ ↦ add_mem
    let ψ : (ringOf g).obj c →+* Localization.AtPrime m :=
      (algebraMap _ (Localization.AtPrime m)).comp ((ringOf g).map f.down).hom
    have hζ : IsPrimitiveRoot (tateRoot ψ ε).val ℓ := h_prim f.down m
    obtain ⟨i, hi : (tateRoot ψ ε).val ^ i = (tateRoot ψ t).val⟩ :=
      hζ.zpowers_eq.ge (tateRoot ψ t).property
    let t' : tateModule g c := t - i • ε
    let y : (ringOf g).obj c := (t'.val (1 / ℓ)).down.val
    have h_ker : tateRoot ψ t' = 0 := by
      rw [map_sub, map_zsmul, show i • tateRoot ψ ε = tateRoot ψ t from Subtype.ext hi, sub_self]
    -- read in the localization, ψ(t'(1/ℓ)) = 1
    have hy : ψ y = 1 :=
      congrArg (fun r : Additive (rootsOfUnity ℓ (Localization.AtPrime m)) ↦
        ((r.val : (Localization.AtPrime m)ˣ) : Localization.AtPrime m)) h_ker
    -- Hence a y = a for some a outside m, and where a is a unit, y = 1.
    obtain ⟨a, ha⟩ :
        ∃ a : m.primeCompl, (a : (ringOf g).obj d) * (ringOf g).map f.down y = a * 1 :=
      Localization.isLocalization.exists_of_eq (hy.trans (map_one _).symm)
    refine ⟨a, a.property, fun b f' h_unit ↦ ?_⟩
    have hy_map : (ringOf g).map (f.down ≫ f') y = 1 := by
      rw [(ringOf g).map_comp_apply, ← h_unit.mul_eq_left, ← map_mul, ha, mul_one]
    -- There, for the image τ of t', τ (· / ℓ) lies in the Tate module, so τ is divisible by ℓ,
    -- which kills S.
    let τ : tateModule g b := (tateModule g).map (f.down ≫ f') t'
    let τ' : tateModule g b := ⟨τ.val.comp (.mulRight (ℓ : ℚ)⁻¹), Gm.ext.mpr hy_map⟩
    have hτ : τ = ℓ • τ' := Subtype.ext (AddMonoidHom.nsmul_comp_mulRight_inv_natCast τ.val ℓ).symm
    have h_zero : S.map (f.down ≫ f') s ⊗ₜ[ℤ] τ = 0 := by rw [hτ, ← smul_tmul, hS, zero_tmul]
    -- In the cokernel s ⊗ t and s ⊗ t' agree, as they differ by (i • s) ⊗ ε.
    have h_sub : (i • s) ⊗ₜ[ℤ] ε = s ⊗ₜ[ℤ] t - s ⊗ₜ[ℤ] t' := by simp [t', tmul_sub, smul_tmul]
    have h_class : (abCoker.π ((tensorPoint (tateGen g)).app S)).app c (s ⊗ₜ[ℤ] t) =
        (abCoker.π ((tensorPoint (tateGen g)).app S)).app c (s ⊗ₜ[ℤ] t') :=
      QuotientAddGroup.eq_iff_sub_mem.mpr ⟨i • s, h_sub⟩
    calc _ = (abCoker ((tensorPoint (tateGen g)).app S)).map (f.down ≫ f')
          ((abCoker.π ((tensorPoint (tateGen g)).app S)).app c (s ⊗ₜ[ℤ] t')) :=
        congrArg ((abCoker ((tensorPoint (tateGen g)).app S)).map (f.down ≫ f')) h_class
      _ = 0 := congrArg _ h_zero

/-! ### The action on coefficients and the product with a class -/

variable (M K : TorsionCoeff g) (φ : C' ⥤ C) (M' : TorsionCoeff (φ ⋙ g))
  (T : TotalH (φ ⋙ K.functor) M'.functor)

/-- The action of the Tate module 𝕋 on a coefficient M: the class in Ext⁰(M ⊗ 𝕋, M) whose
pull-back along x ↦ x ⊗ ε, ε = `New.Variety.tateGen`, is the identity. -/
def TorsionCoeff.tateAction : H ((abTensor.flip.obj (tateModule g)).obj M.functor) M.functor 0 :=
  surjInv (isCohomEquiv_tensorPoint_tateGen M.prime_smul_eq_zero M.zariski_descent 0).2
    (Abelian.Ext.mk₀ (𝟙 ((𝟭 (AbFunctor C)).obj M.functor)))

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

/-- The projective line over the tests of `g`. -/
abbrev projLineAlong : C ⥤ Type 1 := ringOf g ⋙ projLine

namespace projLine

variable {B B' : CommRingCat} (f : B ⟶ B') (q : projLine B)

/-- The unit by which `f` rescales the row of a point (`unimodularRow_map`), extended additively
to the free abelian group on the points. -/
def rowUnit : FreeAbelianGroup (projLine B) →+ Gm B' :=
  lift fun q : projLine B ↦ ⟨(exists_unit_smul_unimodularRow (q.1.out.map f f)).choose⟩

/-- The image under `f` of the chosen row of `q` is the unit `New.Variety.projLine.rowUnit` times
the chosen row of the image point of `q`. -/
lemma unimodularRow_map :
    (unimodularRow q).map f f =
      (rowUnit f (FreeAbelianGroup.of q)).down.toMul.val • unimodularRow (projLine.map f q) := by
  -- `rowUnit f q` is the unit chosen for the image of the representative of `q`.
  have h_unit : (rowUnit f (FreeAbelianGroup.of q)).down.toMul =
      (exists_unit_smul_unimodularRow (q.down.out.map f f)).choose :=
    congrArg (fun u : Gm B' ↦ u.down.toMul) (lift_apply_of _ q)
  rw [h_unit, map_eq_mk_map_out, ← (exists_unit_smul_unimodularRow _).choose_spec]
  simp [unimodularRow]

/-- If `f` maps `a` times the row of `q` to `b` times a row, then `b` is the product of `f a` and
the unit `rowUnit f q`. -/
lemma add_rowUnit_eq {q' : projLine B'} {a : Bˣ} {b : B'ˣ}
    (h_row : (a.val • unimodularRow q).map f f = b.val • unimodularRow q') :
    Gm.map f ⟨a⟩ + rowUnit f (FreeAbelianGroup.of q) = ⟨b⟩ := by
  -- Write the image of `a • unimodularRow q` in two ways as a unit times a row; the unit is unique.
  have h_smul : (Gm.map f ⟨a⟩ + rowUnit f (FreeAbelianGroup.of q)).down.toMul.val •
      unimodularRow (projLine.map f q) = b.val • unimodularRow q' := by
    change (f a.val * (rowUnit f (FreeAbelianGroup.of q)).down.toMul.val) •
      unimodularRow (projLine.map f q) = _
    rw [mul_smul, ← unimodularRow_map, ← h_row]
    ext <;> simp
  exact Gm.ext.mpr (congrArg Units.val (eq_and_eq_of_smul_unimodularRow_eq h_smul).left)

/-- The 1-cocycle from ℤ[P¹] to G_m along g sending a morphism f and a point q to the transition
unit `New.Variety.projLine.rowUnit` of the chosen rows. -/
def cocycle : Cocycle (freeAb (projLineAlong g)) (ringOf g ⋙ Gm) where
  component f := ofHom (rowUnit ((ringOf g).map f))
  cocycle_comp _ _ := by
    -- Both sides are the unit by which `unimodularRow` changes along the composite map.
    ext : 2
    symm
    apply add_rowUnit_eq
    erw [← unimodularRow_map, ← unimodularRow_map]
    aesop

end projLine

open _root_.GRHReadable.New.Variety.projLine

/-! ### The class `η` -/

/-- The class `η` in `Ext²(ℤ[ℙ¹], T)`, with `T` the Tate module: the product of the extension class
of the cocycle of `O(1)` and the extension class of the Kummer sequence. -/
@[irreducible]
def etaClass : H (freeAb (projLineAlong g)) (tateModule g) 2 :=
  (cocycle g).shortExact_extension.extClass.comp (shortExact_kummerSeq g).extClass rfl

/-! ### The product with `η` on a coefficient, and the line formula -/

/-- A family of classes in `Ext²(S ⊗ ℤ[ℙ¹], S ⊗ T)`, with `T` the Tate module, one for each functor
`φ` to tests over `A` and each functor `S` from `D` to abelian groups, not only torsion
coefficients. It is chosen by `exists_isTensorClass` for the class `η` on the category of all tests
over `A`. -/
abbrev TorsionCoeff.etaTensor (D : Type 1) [Category.{0} D] (φ : D ⥤ TestOver A) (S : AbFunctor D) :
    H (abTensor.flip (φ ⋙ freeAb (projLineAlong (𝟭 (TestOver A)))) S)
      (abTensor.flip (φ ⋙ tateModule (𝟭 (TestOver A))) S) 2 :=
  (exists_isTensorClass (etaClass (𝟭 (TestOver A)))).choose D φ S

/-- The class `S ⊗ η` in `Ext²(S ⊗ ℤ[ℙ¹], S ⊗ T)`, defined for every coefficient `S`, flat or not.
It is used through `etaTensorClass_naturality`, `etaTensorClass_of_hasFlatValues` and
`map_restrictAlong_etaTensorClass`. -/
def etaTensorClass (S : AbFunctor C) :
    H (abTensor.flip (freeAb (projLineAlong g)) S) (abTensor.flip (tateModule g) S) 2 :=
  TorsionCoeff.etaTensor C g S

end LineChernClass

section EtaProduct

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.FreeAbelianGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.projLine

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} {S : AbFunctor C} {Y : C ⥤ Type 1} (φ : C' ⥤ C)

namespace TorsionCoeff

variable [InvertsPrime A ℓ]
  (M K : TorsionCoeff g) (M' : TorsionCoeff (φ ⋙ g)) (T : TotalH (φ ⋙ K.functor) M'.functor)

/-- The product with `η` at `b : ℤ[pt] ⟶ ℤ[ℙ¹]`, an additive map in `b`: the class in `Ext²(M, M)`
of the composite `M → M ⊗ ℤ[ℙ¹] → (M ⊗ T)[2] → M[2]` of `x ↦ x ⊗ b` (`tensorPoint b`), of `M ⊗ η`
(`etaTensorClass`) and of the action `M.tateAction` of the Tate module `T`. -/
@[irreducible]
def etaAt : (freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) →+ H M.functor M.functor 2 :=
  AddMonoidHom.mk'
    (fun b ↦ H.map M.functor (tensorPoint b M.functor) 2
      ((etaTensorClass g M.functor).comp M.tateAction rfl))
    fun a b ↦ by
      have h_add : tensorPoint (a + b) M.functor = tensorPoint a M.functor + tensorPoint b
        M.functor := by
        ext
        apply TensorProduct.tmul_add
      simp [H.map, h_add, Ext.mk₀_add]

/-- The product with `η` on the category of points of the line: `etaAt` at the tautological
point. -/
abbrev cupClass :
    H (M.onElements (X := projLineAlong g)).functor (M.onElements (X := projLineAlong g)).functor
      2 :=
  M.onElements.etaAt (freeAb.map (tautologicalSection (X := projLineAlong g)))

/-- The degrees of the classes `1` (index `true`) and `η` (index `false`). -/
abbrev lineDegree : Bool → ℕ
  | true => 0
  | false => 2

/-- The two classes `1` (index `true`, degree 0) and `η` (index `false`, degree 2) on the category
of points of the line. -/
def lineBasis : ∀ i : Bool, H (restrictAlong (elementsProj (projLineAlong g)) M.functor)
    (elementsProj (projLineAlong g) ⋙ M.functor) (lineDegree i)
  | true => Ext.mk₀ (𝟙 (elementsProj (projLineAlong g) ⋙ M.functor))
  | false => M.cupClass

/-- The projective line formula `H(ℙ¹ × S) = H(S) ⊕ η H(S)`: the classes `1` and `η` are a basis
over the cohomology of every `S`. -/
def HasLineFormula : Prop := ∀ S : AbFunctor C, IsLerayHirschBasis M.lineBasis S

end TorsionCoeff

end EtaProduct

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GeometricPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Geometric points, specialisation, separating products and integral abelian varieties

Let `k` be an algebraically closed field. For schemes and morphisms locally of finite type, points
with values in `k` detect nonempty locally closed sets and images of morphisms, and this is used to
spread properties over commutative group schemes.
Smooth morphisms are shown to be geometrically reduced, and abelian schemes over `k` are shown to be
integral. The file also records that flat morphisms are injective on stalks. Finally it gives
criteria for families of complex points to be separating over a stalk of the base and on a product
of flat schemes.

## Main definitions and results

* `New.exists_section_mem`, `New.exists_point_mem`: a nonempty locally closed set in a scheme
  locally of finite type over `k` contains a `k`-point.
* `New.IsDenseFamily.of_fibres`: if the complex points `η i` are dense in `S` and `A` is smooth over
  `S`, a family containing every complex point of `A` over the `η i` is dense in `A`.
* `New.AddObj.property_of_isOpenImmersion`: take a commutative group scheme (`New.AddObj`) locally
  of finite type over `k`. A property induced by a property of ring maps spreads from a nonempty
  open part to the whole scheme, by translation.
* `New.AddObj.smoothOfRelativeDimension_of_fibres`: the relative dimension of an abelian scheme can
  be read off the fibres through a dense family of points.
* `New.isSeparatingFamily_stalk`: for `A` and `S` reduced and dense points of `A` with finitely many
  images in `S`, the lifts of those that factor through a stalk of `S` separate the base change of
  `A` to that stalk.
* `New.IsSeparatingFamily.prod`: separating points of `B`, paired with dense points of the fibres of
  `A` over their images in `S`, separate `A ×_S B`, for `A`, `B` flat and locally of finite type,
  `A` reduced, and `S` reduced, locally noetherian, with finitely many dense complex points.

Notions from other files:
* `New.IsDenseFamily`: the images of a family of complex points are dense.
* `New.IsSeparatingFamily`: the family is dense and the scheme is reduced.
* `New.IsAbelianScheme`: a smooth proper commutative group scheme on which multiplication by every
  `m ≠ 0` is surjective.
* `New.translation`: translation x ↦ x + z by a section z of a commutative group scheme.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

/-! ## Points over algebraically closed fields -/

section GeometricPoints

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry.Scheme _root_.CategoryTheory.Over _root_.CategoryTheory.Limits.pullback _root_.Pullback _root_.AlgebraicGeometry.Scheme.Pullback _root_.GRHReadable.Set _root_.Set

namespace New

/-- Let f : X → S be locally of finite type, k algebraically closed and t a k-point of S. If the
image of t lies in the image of f, then there is a k-point y of X over t, that is, y ≫ f = t. -/
lemma exists_point_over {k : Type*} {X : Scheme} [Field k] [IsAlgClosed k] {S : Scheme}
    (f : X ⟶ S) [LocallyOfFiniteType f] {t : Spec (.of k) ⟶ S}
    (ht : t (IsLocalRing.closedPoint k) ∈ range f) : ∃ y : Spec (.of k) ⟶ X, y ≫ f = t := by
  -- The fibre of `f` over `t` is nonempty and locally of finite type over `k`, so it has a
  -- `k`-point.
  obtain ⟨q, -⟩ : IsLocalRing.closedPoint k ∈ range (snd f t) := by rwa [range_snd]
  obtain ⟨x, hx, -⟩ := exists_section_mem (snd f t) isOpen_univ.isLocallyClosed ⟨q, mem_univ q⟩
  exact ⟨x ≫ fst f t, by rw [Category.assoc, condition, reassoc_of% hx]⟩

/-- Let `f : A ⟶ S` be smooth and `η i` complex points with dense images in `S`
(`New.IsDenseFamily`). If every complex point of `A` over some `η i` is one of the points `ξ z`,
then the `ξ z` have dense images in `A`. -/
lemma IsDenseFamily.of_fibres {A S : Scheme} {κ Z : Type} {η : κ → (Spec (.of ℂ) ⟶ S)}
    (hη : IsDenseFamily η) (f : A ⟶ S) [s : Smooth f] {ξ : Z → (Spec (.of ℂ) ⟶ A)}
    (h_all : ∀ (i : κ) (y : Spec (.of ℂ) ⟶ A), y ≫ f = η i → ∃ z : Z, ξ z = y) :
    IsDenseFamily ξ := by
  -- As `f` is open, the points of `A` over the `η i` are dense; so it suffices to see that each
  -- of them lies in the closure of the `ξ z`.
  refine (hη.preimage f.isOpenMap).induction (fun x ⟨i, hx⟩ ↦ mem_closure_iff.2 fun U hU hxU ↦ ?_)
    isClosed_closure
  -- An open neighbourhood `U` of `x` contains a complex point over `η i`, which is some `ξ z`.
  let V : A.Opens := ⟨U, hU⟩
  obtain ⟨y, hy⟩ : ∃ y : Spec (.of ℂ) ⟶ V, y ≫ V.ι ≫ f = η i :=
    exists_point_over (V.ι ≫ f) ⟨⟨x, hxU⟩, hx.symm⟩
  obtain ⟨z, hz⟩ := h_all i (y ≫ V.ι) hy
  exact ⟨(y ≫ V.ι) (IsLocalRing.closedPoint ℂ), (y _).2, z, by simp only [hz]⟩

end New

end GeometricPoints

/-!
## Geometric reducedness of smooth morphisms and integral abelian varieties

Two instances. A smooth morphism of schemes is geometrically reduced (locally it is étale over a
polynomial ring, `New.Variety.isReduced_of_algebra_etale`). An abelian scheme over an algebraically
closed field is integral. Here `New.IsAbelianScheme` asks a commutative group scheme to be smooth,
proper and divisible (multiplication by each `m ≠ 0` is onto); divisibility takes the place of the
usual connectedness of the fibres, and the second instance recovers it.
-/

/-!
## Specialisation to geometric points and flat morphisms on stalks

`New.Variety.AllSpecializeTo S Q` says that every point of `S` specialises to a geometric point with
the property `Q`.
-/

/-!
## Separating families of points over a stalk and on products of flat schemes

A family of complex points of a scheme is separating (`New.IsSeparatingFamily`) if the scheme is
reduced and the points are dense (`New.IsDenseFamily`); regular functions are then determined by
their values there.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermiteForm
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hermite forms over valuation pairs and integral matrices over valued fields

We reduce the columns and rows of matrices over a ring `A` by invertible matrices over a subring
`R`, under the hypothesis `New.IsValuationPair`. It says that any two elements `a, b` of `A` are
`R`-multiples of `a - e * (a - b)` for some idempotent `e` of `R`. It holds for a valuation domain
`A` with `R = ⊤`. For a field with a valuation into `ℤᵐ⁰`, we bound the entries of matrix products
and give a determinant test for integral invertible matrices.

## Main definitions and results

* `New.IsValuationPair.hermite`: Hermite form `y = U_ι * D` with `U ∈ GL_n(R)`, `D` block
  triangular.
* `New.IsValuationPair.exists_isPrimitiveMatrix_mul`: a matrix with a left inverse becomes primitive
  (`New.IsPrimitiveMatrix`) after multiplication by an invertible block triangular matrix.
* `New.IsValuationPair.exists_mul_clear_cols`: the transposed form, clearing the columns outside
  the image of `ι`.
* `New.mem_intGL_iff_det`: `g` lies in `New.intGL n 𝒪[F]` (the image of `GL n 𝒪[F]` in `GL n F`) iff
  its entries are integral and `v (det g) = 1`.

Notions from other files:
* `New.intGL n R`: the subgroup `GL_n(R)` of `GL_n(A)` of matrices that have their entries and
  those of their inverse in the subring `R`.
* `New.transvectionGL`: for distinct indices `i, j` and `a` in `A`, the element `1 + aE_{ij}` of
  `GL_n(A)`, with inverse `1 − aE_{ij}`.
* `New.IsPrimitiveMatrix R X`: `X` has entries in `R` and a left inverse with entries in `R`.

## Relation to the literature

The property `New.IsValuationPair` and the Smith normal form are in
`Lib.General.LinearAlgebra.IntegralLattices`.
-/

/-!
## Hermite forms over valuation pairs

`New.intGL` is `GL_n(R)` inside `GL_n(A)`; `wt` orders the columns, and an embedding `ι` picks the
pivot row of each column.
-/

section Hermite

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ValuationRing

namespace New

variable {A n k : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

/-- The transvection `1 + a E_{ij}` with `a` in the subring `R` lies in `GL_n(R)`. -/
lemma transvectionGL_mem_intGL {i j : n} {a : A} (hij : i ≠ j) (ha : a ∈ R) :
    transvectionGL hij a ∈ intGL n R := by
  -- the entries of `1 ± a E_{ij}` are `0`, `1` or `±a`
  refine mem_intGL.2 ⟨fun r c ↦ ?_, fun r c ↦ ?_⟩ <;>
    aesop (add simp [one_apply, single, transvection, transvectionGL])

/-- Let `(A, R)` be a valuation pair: any `u, v` in `A` are `R`-multiples of `u - e * (u - v)` for
some idempotent `e` of `R`. For rows `i₀ ≠ i` of a matrix `y` over `A` and a column `a`, some `W`
in `GL_n(R)` makes the entry `(i, a)` of `W * y` zero, changes no row other
than `i₀` and `i`, and changes no column in which both rows vanish. -/
lemma IsValuationPair.exists_row_op (hR : IsValuationPair R) {i₀ i : n} (hne : i₀ ≠ i)
    (y : Matrix n k A) (a : k) :
    ∃ W ∈ intGL n R,
      (W.val * y) i a = 0 ∧
      (∀ (r : n) (j : k), r ≠ i₀ → r ≠ i → (W.val * y) r j = y r j) ∧
      ∀ (r : n) (j : k), y i₀ j = 0 → y i j = 0 → (W.val * y) r j = y r j := by
  -- both entries are multiples of the combination `g = y i₀ a - e * (y i₀ a - y i a)`
  obtain ⟨e, e_idem, ⟨x, hx, y₀_eq⟩, he, z, hz, y_eq⟩ :
      ∃ e : A, e * e = e ∧ (∃ x ∈ R, y i₀ a = (y i₀ a - e * (y i₀ a - y i a)) * x) ∧ e ∈ R ∧
        ∃ z ∈ R, y i a = (y i₀ a - e * (y i₀ a - y i a)) * z := by
    simpa using hR (y i₀ a) (y i a)
  -- adding `e - e * x` times row `i` puts `g` at `(i₀, a)`; then subtract `z` times row `i₀`
  let W : GL n A := transvectionGL hne.symm (-z) * transvectionGL hne (e - e * x)
  have g_eq : y i₀ a + (e - e * x) * y i a = y i₀ a - e * (y i₀ a - y i a) := by
    linear_combination e * y₀_eq - x * (y i₀ a - y i a) * e_idem
  have row_i₀ (j : k) : (W.val * y) i₀ j = y i₀ j + (e - e * x) * y i j := by
    simp [W, Matrix.mul_assoc, hne]
  have row_i (j : k) : (W.val * y) i j = y i j - z * (y i₀ j + (e - e * x) * y i j) := by
    simp [W, Matrix.mul_assoc, hne.symm, sub_eq_add_neg]
  have other_rows (r : n) (j : k) (hr₀ : r ≠ i₀) (hr : r ≠ i) : (W.val * y) r j = y r j := by
    simp [W, Matrix.mul_assoc, hr₀, hr]
  refine ⟨W, mul_mem (transvectionGL_mem_intGL _ (neg_mem hz))
    (transvectionGL_mem_intGL _ (sub_mem he (mul_mem he hx))), ?_, other_rows, fun r j _ _ ↦ ?_⟩
  · linear_combination row_i a + y_eq - z * g_eq
  · -- `r` is `i`, `i₀` or neither: each new entry is then the old one
    grind [eq_or_ne r i, eq_or_ne r i₀]

/-- Let `(A, R)` be a valuation pair (any `u, v` in `A` are `R`-multiples of `u - e * (u - v)` for
some idempotent `e` of `R`). For a matrix `y` over `A`, a column `a`, a row `i₀` and a
finite set `t` of other rows, some `W` in `GL_n(R)` makes the entries of `W * y` in column `a` and
rows `t` zero, and changes no column in which `i₀` and all rows in `t` vanish. -/
lemma IsValuationPair.exists_clear_col (hR : IsValuationPair R) (y : Matrix n k A) (a : k)
    {i₀ : n} {t : Finset n} (hi₀ : i₀ ∉ t) :
    ∃ W ∈ intGL n R, (∀ i ∈ t, (W.val * y) i a = 0) ∧
      ∀ j : k, y i₀ j = 0 → (∀ i ∈ t, y i j = 0) → ∀ r : n, (W.val * y) r j = y r j := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, by simp⟩
  | insert i t hi ih =>
    obtain ⟨hne, hi₀⟩ : i₀ ≠ i ∧ i₀ ∉ t := by simpa using hi₀
    obtain ⟨W, hW, W_zero, W_keep⟩ := ih hi₀
    obtain ⟨V, hV, V_zero, V_other, V_keep⟩ := hR.exists_row_op hne (W.val * y) a
    refine ⟨V * W, mul_mem hV hW, fun r hr ↦ ?_, fun j hj₀ hjt r ↦ ?_⟩ <;>
      rw [Units.val_mul, Matrix.mul_assoc]
    · -- row `i` is cleared by `V`; the rows in `t` are cleared by `W` and kept by `V`
      obtain rfl | hrt := mem_insert.1 hr
      · exact V_zero
      · rw [V_other r a (ne_of_mem_of_not_mem hrt hi₀) (ne_of_mem_of_not_mem hrt hi), W_zero r hrt]
    · -- `W` keeps column `j`, hence so does `V`
      obtain ⟨hji, hjt⟩ : y i j = 0 ∧ ∀ r ∈ t, y r j = 0 := by simpa using hjt
      have W_col : ∀ r : n, (W.val * y) r j = y r j := W_keep j hj₀ hjt
      rw [V_keep r j ((W_col i₀).trans hj₀) ((W_col i).trans hji), W_col]

variable [Fintype k]

/-- Hermite form: let `(A, R)` be a valuation pair (any `u, v` in `A` are `R`-multiples of
`u - e * (u - v)` for some idempotent `e` of `R`), and let `ι` embed `k` in `n`.
Then an `n × k` matrix `y` over `A` is `U_ι * D` with `U ∈ GL_n(R)` and `U_ι` its columns at `ι`.
Here `D` is the rows at `ι` of `U⁻¹ * y`, and it is block upper triangular for the weight `wt`. -/
lemma IsValuationPair.hermite (hR : IsValuationPair R) (ι : k ↪ n) (y : Matrix n k A)
    (wt : k → ℕ := 0) :
    ∃ᵉ (U ∈ intGL n R) (D : Matrix k k A),
      -- (a) `D` is block triangular for the weight
      D.BlockTriangular wt ∧
      -- (b) `y` is the product of the columns `ι` of `U` with `D`
      y = U.val.submatrix id ι * D ∧
      -- (c) `D` consists of the rows `ι` of `U⁻¹ * y`
      U⁻¹.val.submatrix ι id * y = D := by
  classical
  -- Treat the columns in order of increasing weight. In each column `j ∈ s` of a reduced `U * y`,
  -- only the rows `ι b` with `b ∈ s` and `wt b ≤ wt j` may be non-zero.
  let IsReduced (s : Finset k) (U : GL n A) : Prop :=
    ∀ j ∈ s, ∀ i : n, (∀ b ∈ s, i = ι b → wt j < wt b) → (U.1 * y) i j = 0
  have exists_reduced (s : Finset k) : ∃ U ∈ intGL n R, IsReduced s U := by
    induction s using Finset.induction_on_max_value wt with
    | empty => exact ⟨1, one_mem _, by simp [IsReduced]⟩
    | insert a s ha hmax ih =>
      obtain ⟨U, hU, hs⟩ := ih
      -- in the new column `a`, clear the rows outside `ι (insert a s)`
      obtain ⟨W, hW, hcol, hkeep⟩ := hR.exists_clear_col (U.1 * y) a (i₀ := ι a)
        (t := ((insert a s).map ι)ᶜ) (by simp)
      -- these rows and `ι a` vanish in the columns of `s`, so these columns do not change
      have s_cols : ∀ j ∈ s, ∀ r : n, (W.1 * (U.1 * y)) r j = (U.1 * y) r j := by grind [mem_compl]
      refine ⟨W * U, mul_mem hW hU, fun j hj r hr ↦ ?_⟩
      rw [Units.val_mul, Matrix.mul_assoc]
      obtain rfl | hjs := mem_insert.1 hj
      · -- as `wt j` is maximal, `r` is not in `ι (insert j s)`
        exact hcol r (by grind [mem_compl])
      · exact (s_cols j hjs r).trans (hs j hjs r (by grind))
  obtain ⟨U, hU, hzero⟩ := exists_reduced univ
  refine ⟨U⁻¹, inv_mem hU, (U.1 * y).submatrix ι id,
    fun i j hij ↦ hzero j (mem_univ j) (ι i) (by simpa), ?_, rfl⟩
  -- only the rows at `ι` of `U * y` contribute to the product `y = U⁻¹ * (U * y)`
  have hrows (i : n) (hi : i ∉ Set.range ι) (j : k) : (U.1 * y) i j = 0 :=
    hzero j (mem_univ j) i (by grind)
  calc y = U⁻¹.1 * (U.1 * y) := by simp [← Matrix.mul_assoc]
    _ = U⁻¹.1.submatrix id ι * (U.1 * y).submatrix ι id := ext fun i j ↦
      (Fintype.sum_of_injective ι ι.injective _ _ (by simp +contextual [hrows]) fun _ ↦ rfl).symm

end New

end Hermite

/-!
## Integral invertible matrices

A fact on matrices over a field `F` with a valuation `v` into `ℤᵐ⁰`, written multiplicatively
(`v x ≤ 1` on the integers `𝒪[F]`): a determinant test for membership in `GL_n(𝒪[F])`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.SUnitsAndClassNumber
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal ideal powers, S-units and a class number bound

For every ideal `I` of a ring of integers of a number field some power `I ^ n` with `n ≠ 0` is
principal. For ideals of norm greater than 1 the generators can be chosen large at every complex
embedding.

## Main definitions and results

* `New.ThetaTori.exists_pow_eq_span_inv_lt`: for an ideal of norm greater than 1, some power is
  principal with a non-unit generator of arbitrarily large absolute value at every complex
  embedding.
* `New.SUnit.dirichlet_unit_theorem`: for a finite set `S` of finite places of a number field `K`,
  the `S`-units are finitely generated of rank `#S + #(infinite places) - 1`. This follows from
  Mathlib's unit theorem and the finiteness of the class number, in the form
  `New.exists_valuation_eq_exp_mul`. Valuations are multiplicative, with values in `ℤᵐ⁰`, and a
  uniformiser has valuation `exp (-1)`.
* `New.eq_zero_of_forall_norm_lt_one`: an algebraic integer of absolute value below `1` at every
  infinite place is `0`. Here `Φ v`, from an instance of `New.PlaceEmbedding`, is a chosen complex
  embedding that induces the infinite place `v`.
* `New.classNumber_le`: a number field of degree `n` and discriminant `d` has class number at most
  `(2 ^ n * |d|) ^ (n + 1)`.

Minkowski's bound is at most `2 ^ n * |d|` (`New.minkowski_bound_le_two_pow_mul_discr`), so each
class has an integral ideal of norm `k ≤ 2 ^ n * |d|` as a member. Such an ideal is generated by
`k` and one more element, and the proof counts the possible pairs.

* `New.conj_mem_quadInt`: for a prime `d ≡ 7` mod `8`, the ring `New.quadInt d`, the image of the
  ring of integers of ℚ(√−d) in ℂ, is stable under complex conjugation.

## Relation to the literature

Dirichlet's `S`-unit theorem is deduced from the unit theorem in Mathlib, and the class number bound
is a crude explicit form of the finiteness of the class number, deduced from Minkowski's bound in
Mathlib.
-/

/-! ## Principal powers of ideals of a ring of integers -/

/-! ## Generators of ideal powers large at every complex embedding -/

/-!
## The ring of integers of an imaginary quadratic field in ℂ

The ring `New.quadInt d` (the integers of K = ℚ(√−d), inside ℂ) contains
ω = `New.quadGen d` = (1 + i√d)/2 and is stable under complex conjugation; ω + ω̄ = 1. For
membership in `quadInt d`, d is assumed to be a prime ≡ 7 mod 8 (`New.PrimeSevenModEight`).
-/

namespace New

variable {d : ℕ} [PrimeSevenModEight d]

/-- For a prime d ≡ 7 mod 8, ω = (1 + i√d)/2 lies in the image of the ring of integers of ℚ(√−d)
in ℂ: it is the image of the algebraic integer `New.QuadField.betaK d` of ℚ(√−d). -/
lemma CMLattice.quadGen_mem_quadInt : quadGen d ∈ quadInt d := ⟨QuadField.betaK d, rfl⟩

end New

/-! ## Dirichlet's S-unit theorem -/

/-! ## Nonzero algebraic integers are large at some infinite place -/

open _root_.NumberField in

/-- Let `x` be an algebraic integer in a number field `E`, each infinite place `v` of which comes
with a chosen complex embedding `Φ v` inducing it (`PlaceEmbedding E`). If `‖Φ v x‖ < 1` for every
infinite place `v`, then `x = 0`. -/
lemma New.eq_zero_of_forall_norm_lt_one {E : Type*} [Field E] [NumberField E] [PlaceEmbedding E]
    {x : E} (hx_int : IsIntegral ℤ x) (h_small : ∀ v : InfinitePlace E, ‖Φ v x‖ < 1) : x = 0 := by
  have h_embedding (σ : E →+* ℂ) : ‖σ x‖ < 1 := by
    rw [← InfinitePlace.apply σ x, ← PlaceEmbedding.mk_Φ (.mk σ), InfinitePlace.apply]
    exact h_small (.mk σ)
  have h_house : house x < 1 := by simpa [house, pi_norm_lt_iff] using h_embedding
  exact by_contra fun hx ↦ (one_le_house_of_isIntegral hx_int hx).not_gt h_house

/-! ## A crude upper bound for the class number -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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
# p-adic tests: tilts, Fontaine's map, covers by tests and flat base change

A cell is a p-complete, absolutely integrally closed valuation ring in which p is neither zero nor a
unit. A p-adic test c is a non-empty product S = `c.ProdRing` of cells over O_C. Its tilt is
S♭ = `c.TiltRing`. ξ generates the kernel of Fontaine's map θ : W(S♭) → S, and
π = `New.Variety.pFlat` is ξ mod p. The file computes the tilt and the kernel of θ for tests. For
perfect b, it identifies algebra maps b → S♭ with algebra maps O_C ⊗ W(b) → S (`wittFunctor` sends b
to W(b) over A_inf, and `algBaseChange OC` is O_C ⊗_{A_inf} –), so tilting is fully faithful on
tests. It also produces cells over primes and covers by tests, and proves flat base change for
ℤ[Y∘ι], for ι full, faithful and with covering points, when Y is affinely covered.

## Main definitions and results

* `New.Variety.PadicTest.tiltPiEquiv`, `New.Variety.PadicTest.isPerfectTorsionFree_tilt`: S♭ is the
  product of the tilts of the cells; it is perfect and has no π-torsion.
* `New.Variety.PadicTest.ker_theta`: the kernel of Fontaine's θ : W(S♭) → S is generated by ξ.
* `New.Variety.PadicTest.thetaIso`: O_C ⊗_{A_inf} W(S♭) ≅ S, naturally in the test.
* `New.Variety.homTiltIso`: for perfect `b`, algebra maps `b → c.TiltRing` correspond to algebra
  maps `O_C ⊗ W(b) → c.ProdRing` by `f ↦ θ ∘ W(f)`, naturally in the test `c`.
* `New.Variety.hasCoveringPoints_padic`: if an algebra has a point in some test, then all its points
  in tests factor through a single point.
* `New.Variety.IsAffinelyCovered.hasFlatBaseChange`, `New.Variety.hasFlatBaseChange_of_iso_reprBy`:
  ℤ[Y∘ι] has flat base change (`New.Variety.HasFlatBaseChange`: its base change maps are bijective
  in all degrees) for affinely covered Y, when ι is full, faithful and has covering points. ℤ[Y] has
  flat base change for Y isomorphic to the points of an O_C-algebra.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Variety.PadicTest.algFunctor`: The functor from p-adic tests to commutative O_C-algebras
  sending a test to its product ring S with its structure map; `reprBy B` is the functor of points
  R ↦ (algebra maps B → R), and `Sigma F` is the type of pairs (c, point of `F c`).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsAffinelyCovered`: `X` is separated and, after restriction along `ι`, covered by one
  affine: there are a `k`-algebra `B` and a point `y` of `X(B)` such that, for every object `c`,
  each point of `X(ι c)` is the image of `y` under some map `B → ι c`.

## Relation to the literature

Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
products of p-complete absolutely integrally closed valuation rings over O_C are treated, and such a
ring is recovered from the Witt vectors of its tilt. Tilting is fully faithful, and maps from a
perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.

See also `Lib.PadicComparison.Descent.AlmostDescent` and `Lib.Cohomology.Etale.FilteredLimits`.
-/

noncomputable section

namespace New.Variety

/-!
## Tilts of tests and the kernel of Fontaine's map

* `New.Variety.PadicTest.exists_isQuotientByElem`: the quotient of S by an idempotent e ≠ 1 is again
  a test.
-/

section TestProperties

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period _root_.CategoryTheory.ConcreteCategory _root_.Perfection _root_.WittVector _root_.RingHom

variable {p : ℕ} [ThePrime p] (c : PadicTest)

namespace PadicTest

/-- The product ring of a p-adic test c is a test ring: reduced, absolutely integrally closed,
and any a, b admit an idempotent e with a ∣ eb and b ∣ (1 − e)a. -/
lemma isTest : IsTest c.ProdRing :=
  IsTest.pi fun _ ↦ isTest_of_preValuationRing

instance instIsAbsIntegrallyClosedProdRing : IsAbsIntegrallyClosed c.ProdRing := c.isTest.toIsAbsIntegrallyClosed

/-- The tilt of a p-adic test c is a perfect O^♭-algebra without `pFlat`-torsion, in the sense of
`New.Variety.IsPerfectTorsionFree`. -/
lemma isPerfectTorsionFree_tilt : IsPerfectTorsionFree (tilt c) := by
  -- If `pFlat • y = 0` then `p * y.untilt = p * (0 : c.TiltRing).untilt`, as the untilt of `pFlat`
  -- divides `p`; cancel `p`.
  change IsPerfectTorsionFree (.of _ c.TiltRing)
  refine ⟨inferInstance, .of_right_eq_zero_of_smul fun y hy ↦ ?_⟩
  obtain ⟨e, he⟩ : ∃ e : OC, (p : OC) = e * xi.constantCoeff.untilt :=
    exists_eq_mul_left_of_dvd untilt_constantCoeff_xi_dvd_p
  have h_mul (z : c.TiltRing) :
      (p : c.ProdRing) * z.untilt = c.structureMap e * PreTilt.untilt (pFlat • z) := by
    rw [← map_natCast c.structureMap, he, map_mul, ← untilt_tiltMap, mul_assoc, ← map_mul]
    rfl
  have h_untilt : (0 : c.TiltRing).untilt = y.untilt := c.isLeftRegular_p (by simp [h_mul, hy])
  exact zero_dvd_iff.mp (c.dvd_of_untilt_dvd h_untilt.dvd)

end PadicTest

end TestProperties

/-! ## Maps into the tilt and full faithfulness of tilting -/

/-!
## Cells over primes, covers by tests and flat base change

* `New.Variety.IsAffinelyCovered.devissage_bijective`: dévissage from representable to affinely
  covered functors.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.LineIntegration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-!
## Integration over the line and compared cohomology theories

`New.Variety.lerayHirsch θ` is the map `w ↦ ∑ Φ (w i) · θ i` for an exact functor `Φ`, here a
restriction, where x · y = `New.Variety.TotalH.comp x y` is the Yoneda product (x followed by y).
-/

section ComparedTheories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.Functor.Elements _root_.Finsupp
open _root_.Function hiding comp comp_id id_comp

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category C] {ℓ : ℕ} {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {N N' : AbFunctor (TestOver A)} {d : ℕ} {ι : Type*} [Fintype ι]

/-! ### Compared theories and natural operations -/

variable (A) in
/-- A functor g (the field `toTestOver`) from a category C (the field `Base`) to tests over A, a
theory Θ (the field `theory`) along g satisfying the projective line formula, and d compatible
points of P¹ over the rings g(c). -/
structure LineStage (d : ℕ) where
  /-- The category on which the stage lives. -/
  {Base : Type 1}
  /-- The category structure on `Base`. -/
  [category : Category Base]
  /-- The functor from `Base` to tests over `A`. -/
  {toTestOver : Base ⥤ TestOver A}
  /-- A theory along `toTestOver`. -/
  theory : Theory toTestOver
  /-- The theory satisfies the projective line formula. -/
  line_formula : theory.HasLineFormula
  /-- A compatible family of points of `(ℙ¹)^d` over the rings of the tests `toTestOver.obj c`. -/
  points : (ringOf toTestOver ⋙ projLinePow (Fin d)).sections

attribute [instance] LineStage.category

end ComparedTheories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.TangentCoordinates
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Étale coordinates at zero, infinitesimal points and unramified torsion

Let A be a commutative group scheme over S with an action of a ring O. The file studies the tangent
space of A at 0 through coordinate functions evaluated at points that vanish modulo a square-zero
ideal.

## Main definitions and results

* `New.IsSqZeroExt`, `New.IsInfinitesimal`, `New.tangentCoords`: square-zero extensions ψ, points
  that vanish modulo ker ψ, and their coordinates z(y) − z(0).
* `New.IsEtaleChart`, `New.exists_isEtaleChart`: étale coordinates; they exist on a smooth scheme.
* `New.IsLieChart`, `New.exists_isLieChart`: coordinates at 0 that are additive on infinitesimal
  points and in which O acts by matrices.
* `New.HasSignature`, `New.HasSignature.of_points`: the rank-one signature condition for ρ, b, b' on
  these matrices passes from a jointly injective family of ring maps to every map φ into a local
  ring for which φ(ρ b − ρ b') is a unit.
* `New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero`: torsion of invertible order in an abelian
  scheme over a local ring is unramified. The ideal I cutting out the locus where the section
  vanishes satisfies I ≤ I² by
  `New.IsInfinitesimal.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero`, so I = 0 by Nakayama's
  lemma.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

noncomputable section

/-!
## Étale coordinates at 0, the Lie action and infinitesimal points

The tangent space at 0 of a commutative group scheme A over S, through coordinates. The coordinate
functions are sections over an open V. They are evaluated at ring-valued points through
`New.PointFn.ofSection`. `New.LandsIn t V` says that the point t lands in the open V, `AddObj A`
makes A a commutative group scheme over S (group structures on all Hom(T, A), functorial in T), and
`New.ModuleObj O A` is an action of the ring O on A (O-module structures on all groups Hom(T, A),
functorial in T).
-/

section TangentCoords

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TrivSqZeroExt _root_.CommRingCat _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing

namespace New

section Definitions

variable {S X : Scheme} {A : Over S} {ι O R M : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  (f : X ⟶ S) [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} (ψ : C ⟶ C') (z : ι → Γ(A.1, V))
  (y : Over.mk t ⟶ A) [CommRing O] [ModuleObj O A] [Fintype ι] [DecidableEq ι] [CommRing R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

/-! ### Square-zero extensions, charts and the conditions on the Lie action -/

variable (A) in
/-- The functions z are coordinates at 0 over s : Spec B → S in which O acts by the matrices m:
(a) the z_i are étale coordinates on V; for every ring map φ : B → C, with t : Spec C → S the
induced point, (b) the zero C-point of A lies in V, and, for C-points y, x that vanish modulo a
square-zero ideal and dz = `New.tangentCoords z`, (c) dz(ay) = φ(m(a)) dz(y) for a in O and
(d) dz(y + x) = dz(y) + dz(x). -/
def IsLieChart (s : Spec B ⟶ S) (V : A.left.Opens) (z : ι → Γ(A.left, V)) (m : O → Matrix ι ι B) :
    Prop :=
  IsEtaleChart A.hom V z ∧
  ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
    LandsIn (0 : mk t ⟶ A).left V ∧
    ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      (∀ a : O, tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y) ∧
      ∀ x : mk t ⟶ A, IsInfinitesimal ψ x →
        tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x

end Definitions

/-! ### Existence of charts; the signature condition -/

/-! ### Coordinates at 0 -/

end New

end TangentCoords

/-! ## Unramified torsion sections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AdelicFrames
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic frames over a CM field, torsion classes, period lattices and period maps

This file develops the linear algebra over a CM field `E` used to count points. `New.CMBase E` fixes
a CM type `Φ` and a base infinite place `v₀`, where the signature condition is imposed.
`New.AdelicTorsion E n` is `(𝔸f E / Ô E)ⁿ`, an adelic model of `(E / 𝓞 E)ⁿ`. Here `𝔸f E` is the ring
of finite adeles and `Ô E` the ring of integral finite adeles. `New.Variety.torsionClass` is the
class map. Adelic frames give lattices of rational vectors in `(E ⊗ ℝ)ⁿ`, which are shown to be
discrete and full. A complex matrix gives a complex structure on this space.

## Main definitions and results

* `New.Variety.IsFrameFor β x`: `xᴴ β x` is a scalar matrix `ε • 1` with `ε` a unit of `Ẑ = Ô ℚ`.
* `New.Variety.IsSignedFrame x J`: `x` is a frame of some `β` that is positive definite at every
  infinite place other than `v₀`, with `β J` positive definite at `v₀`.
* `New.Variety.ModuliPoint`: points `(x, J, P)` at infinite level, with the action
  `New.Variety.ModuliPoint.act` and the isomorphisms `New.Variety.ModuliPoint.IsLevelIso` at a level
  `K`.
* `New.Variety.IsPeriodMap`: a map onto a complex vector space that carries the complex structure
  `i J` at `v₀` and `i` at the other infinite places to multiplication by `i`.
* `New.Variety.exists_matrix_torsionClass_eq`: an `𝓞 E`-linear map `Eⁿ → AdelicTorsion E n` is
  `y ↦ torsionClass (h y)` for an adelic matrix `h`, found by compactness of `Ô`.

Notions from other files:
* `𝔸f E`, `Ô E`: the finite adeles of `E` and the integral ones (the product of the completions of
  `𝓞 E`); `finAdeleIncl ℚ E` maps the finite adeles of `ℚ` into those of `E`.
* `New.CMType E`: a CM type, a complex embedding `Φ w` for every infinite place `w` of `E`;
  `FinComplexSpace V`: `V` is a finite-dimensional complex vector space with its topology.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.IntegralModel.TowerExistence`
for sources.
-/

noncomputable section

/-!
## Adelic frames, the similitude group and the signature condition

* `New.Variety.GU`, `New.Variety.GUPlus`: the finite adelic similitudes, and those whose inverse is
  integral.
* `New.Variety.IsSignedFrame.mul`: `New.Variety.IsSignedFrame x J` is kept by
  `(x, J) ↦ (z x g, z J z⁻¹)` for `z ∈ GL_n(E)` and a similitude `g`.
-/

section Frames

open _root_.NumberField _root_.ConjAct _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.ComplexOrder _root_.Pointwise

namespace New

export CMBase (v₀)

variable (E : Type) [Field E] [NumberField E] (n : Type) [Fintype n] [IsCMField E]

namespace Variety

variable {E n} [DecidableEq n] (β : Matrix n n E) (x : GL n (𝔸f E))

/-! ### Frames and similitudes -/

/-- Let `x` be a frame for `β`. Then `x g` is a frame for `c β` exactly when `g` is a frame for
the scalar form `c • 1`. -/
lemma IsFrameFor.mul_iff {c : E} {g : GL n (𝔸f E)} (hx : IsFrameFor β x) :
    IsFrameFor (c • β) (x * g) ↔ IsFrameFor (c • 1) g := by
  -- Both sides say that `c • gᴴ g` is a unit scalar, the left one after multiplication by the
  -- unit `ε`.
  obtain ⟨ε, hε⟩ : ∃ ε : (Ô ℚ)ˣ,
      (x.val)ᴴ * β.map (algebraMap E (𝔸f E)) * x.val = finAdeleIncl ℚ E ε • 1 := hx
  refine (Equiv.mulLeft ε⁻¹).exists_congr' fun δ ↦ ?_
  have h_unit : IsUnit (finAdeleIncl ℚ E ε) := (ε.isUnit.map (Ô ℚ).subtype).map _
  -- `-conjTranspose_mul` leaves `(x g)ᴴ … (x g)` to `gram_mul`; without it `simpa` gets stuck.
  simpa [map_smul', gram_mul, -conjTranspose_mul, hε, mul_smul, smul_comm c] using
    h_unit.smul_left_cancel

variable (E n)

/-- The number |n| times the number of infinite places of E; for a CM field E this is
|n|·[E⁺:ℚ], with E⁺ the maximal real subfield. -/
def abelianDim : ℕ := Fintype.card n * Fintype.card (InfinitePlace E)

/-- The unitary similitudes: the `g ∈ GL_n(𝔸f E)` with `c • gᴴ g = ε • 1` for some rational
`c > 0` and unit `ε` of `Ẑ`, that is, the frames of the scalar forms `c • 1`. Every finite
idele of `ℚ` has the form `ε / c`, so this says that `gᴴ g` is a scalar finite idele of `ℚ`. -/
def GU : Subgroup (GL n (𝔸f E)) :=
  Subgroup.ofDiv {g : GL n (𝔸f E) | ∃ c : ℚ, IsScalarFrame g c} ⟨1, 1, rfl, 1, by simp⟩ <| by
    rintro g ⟨c, hc, hg⟩ g' ⟨c', hc', hg'⟩
    -- By `IsFrameFor.mul_iff`, `g g'⁻¹` is a frame of `c'⁻¹ • c • 1` if `g'⁻¹` is one of
    -- `c'⁻¹ • 1`, that is, if `g' g'⁻¹ = 1` is one of `c'⁻¹ • c' • 1 = 1`.
    refine ⟨c'⁻¹ * c, by bound, ?_⟩
    simpa [mul_smul, hg.mul_iff, ← hg'.mul_iff, hc'.ne'] using ⟨1, by simp⟩

end Variety

end New

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n]
  {β : Matrix n n E} (x : GL n (𝔸f E)) (z : GL n E) (J : Matrix n n ℂ)

/-- `E` is a subfield of `ℂ` through the embedding `Φ v₀` at the base place. -/
instance instAlgebraComplex_solutions : Algebra E ℂ := (Φ v₀).toAlgebra

/-! ### Reflections and the signature condition -/

end New.Variety

end Frames

/-!
## Torsion classes of adelic vectors

* `New.torsionClass_eq_iff`: two vectors have the same class exactly when their difference is
  integral at every entry.
-/

/-!
## Points at infinite level, period lattices and period maps

The dictionary between adelic data and complex tori.
-/

/-!
## Lattices of rational vectors with given torsion class

Rational vectors `y ∈ Eⁿ` have a torsion class `New.Variety.frameTorsionClass g y`, the class of
`g⁻¹ y` in `(𝔸_f / Ô)ⁿ`, and an image `New.Variety.toRealVectors y` in `(E ⊗ ℝ)ⁿ` by the CM type.
-/

section PeriodLattice

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Function _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

namespace New.Variety

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {g : GL n (𝔸f E)}

/-! ### Torsion classes of rational vectors -/

/-- For the trivial frame `g = 1`, the vectors `y` of `Eⁿ` whose class in `(𝔸f / Ô)ⁿ` vanishes are
those with all coordinates in `𝓞 E` (the submodule `1` of `E` over `𝓞 E`). -/
lemma ker_frameTorsionClass_one : (frameTorsionClass (1 : GL n (𝔸f E))).ker = Submodule.pi ⊤ 1 := by
  -- An element of `E` that is integral at every finite place is integral.
  simp [SetLike.ext_iff, IsIntegralClosure.isIntegral_iff (A := 𝓞 E), frameTorsionClass,
    frameCoords]

end

/-! ### The embedding by the CM type and the lattices -/

end New.Variety

end PeriodLattice

/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`New.Variety.RealVectors E n` onto a complex vector space.

* `New.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

section PeriodMultiplication

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.Module _root_.Matrix.Module _root_.Fintype

namespace New.Variety

variable (E : Type _) (n : Type) [Field E] [CMBase E] [Fintype n]

/-- The complex vector space `ℂ ^ (n − 1)` (`n` the number of indices), which contains the parameter
domains of the families of periods. -/
abbrev BallBase : Type := Fin (card n - 1) → ℂ

/-- The complex vector space `ℂ × ℂ ^ (n − 1) × ∏_v ℂ ^ n`, the product over the infinite places
`v` of `E` other than `v₀`. -/
abbrev BallFibre : Type _ := (ℂ × BallBase n) × ({v : InfinitePlace E // v ≠ v₀} → n → ℂ)

end New.Variety

end PeriodMultiplication

/-! ## Linear maps to the adelic torsion module -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.HolomorphicFamilies
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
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

variable {O : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

instance instIsSchemeTheoreticallyDominantGenericPt : IsSchemeTheoreticallyDominant ‹ValuativeArc O›.genericPt := by
  -- `O → ℂ` is injective, so the generic point has dense range; and `Spec O` is reduced.
  have h_ker : RingHom.ker (algebraMap O ℂ) ≤ nilradical O := by
    simp [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O ℂ)]
  have h_dom : IsDominant (specMap (algebraMap O ℂ)) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr h_ker⟩
  rw [ValuativeArc.genericPt_eq]
  exact .of_isDominant _

/-- Valuative criterion of properness: for A proper over a valuation ring O with fraction field ℂ,
restriction to the generic point of Spec O is a bijection from the sections of A over O to the
ℂ-points of A above the generic point. -/
lemma bijective_restrict_genericPt [IsProper A.hom] :
    Function.Bijective fun s : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A ↦
      (toUnit (Over.mk genericPt) ≫ s : Over.mk genericPt ⟶ A) := by
  refine ⟨fun a b h_eq ↦ ?_, fun t ↦ ?_⟩
  · -- `genericPt` is dominant and `A` is separated, so a section is determined by its generic
    -- point.
    have h_over : a.left ≫ A.hom = b.left ≫ A.hom := by simp
    have h_generic : genericPt ≫ a.left = genericPt ≫ b.left := congrArg CommaMorphism.left h_eq
    exact ext (ext_of_isDominant_of_isSeparated (X := Spec (CommRingCat.of O)) A.hom h_over
      genericPt h_generic)
  · -- Existence half of the valuative criterion for the universally closed morphism `A.hom`.
    have h_closed : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    obtain ⟨h_exists, -⟩ : ValuativeCriterion.Existence A.hom ∧ QuasiCompact A.hom := h_closed
    let sq : ValuativeCommSq A.hom :=
      { R := O, K := ℂ, i₁ := t.left, i₂ := 𝟙 _, commSq := ⟨t.w.trans genericPt_eq⟩ }
    -- `l.l : Spec O ⟶ A.left` is the lift in the square formed by `t` and the identity of `Spec O`.
    obtain ⟨l⟩ : Nonempty sq.commSq.LiftStruct := (h_exists sq).exists_lift
    have h_fac : genericPt ≫ l.l = t.left :=
      calc genericPt ≫ l.l = specMap (algebraMap O ℂ) ≫ l.l := by rw [genericPt_eq]
        _ = t.left := l.fac_left
    exact ⟨homMk l.l l.fac_right, ext h_fac⟩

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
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

section FockBasic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

/-- For signs ε and indices a, b, the composite A_a∘B_b on polynomials, with A_a = X_a or −∂_a and
B_b = ∂_b or X_b according as the sign is positive or negative. -/
def glOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ := raiseOp ε a * lowerOp ε b

end New.Fock

end FockBasic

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

end New.Fock

end
end GRHReadable
end


