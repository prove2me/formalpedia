-- Prove2me | Definitions.hex_ad.hex_90.Def_GRHReadableT033
-- name    : GRHReadableT033
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:32:28.705736+00:00
-- url     : https://prove2.me/theorems/ad905812-0cde-5784-b454-cd75329450cf
-- title:
--   Definitions bundle GRHReadableT033 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 68 declarations of that development: 3 definitions, 1 inductive type or structure, 1 instance and 63 theorems. The definitions and types are `GRHReadable.New.IsNormCompatible`, `GRHReadable.New.artinAt`, `GRHReadable.New.artinMap`, `GRHReadable.New.proIwahori`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Unitary.GramMatrix`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.Adelic.Unitary.WeakApproximation`, `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.Global.AlbertBrauerHasseNoether`, `Lib.ClassField.Global.ArtinMap`, `Lib.ClassField.Global.ArtinReciprocity`, `Lib.ClassField.Local.ArtinMap`, `Lib.ClassField.Local.InvariantMap`, `Lib.ClassField.LocalDuality.DualityInequality`, `Lib.ClassField.LocalDuality.KummerFiniteness`, `Lib.ClassField.Places.DecompositionCompletion`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.LocalGL.Iwahori.ParahoricStructure`.
--
--   **Imports.** It imports the bundles `GRHReadableT022`, `GRHReadableT023` and `GRHReadableT024` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT049`, `GRHReadableT051`, `GRHReadableT053` and `GRHReadableT059`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_a1.hex_7e.Def_GRHReadableT022
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_72.hex_66.Def_GRHReadableT024

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.finiteDimensional_fixedFieldOf _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsGaloisGroupRingOfIntegers_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProGaloisAlgEquivOfIsGalois _root_.GRHReadable.New.instIsProGaloisSubtypeMemSubgroupIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isClosed_decompGroup _root_.GRHReadable.New.isClosed_inertiaGroup _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Continuous cohomology of discrete modules: cocycles, H², cyclic classes, local Artin map

This file builds the part of continuous group cohomology used in this library, using explicit
cochains. It works with a representation `ρ` of a topological group `G` on a discrete `R`-module
`M`, and with discrete modules `New.DiscreteModule R Γ`. It also defines the cyclic class of a
character into `ℚ/ℤ` and an invariant, and the basic objects of local class field theory, where `Γ`
is a Galois group of `Ω` over `K`. It then treats restriction and short exact sequences of discrete
modules, and counts continuous 1-cocycles along exact sequences.

## Main definitions and results

* `New.Z2`, `New.B2`, `New.H2`: continuous 2-cocycles, coboundaries and their quotient.
* `New.QZ`, `New.QZ.carry`, `New.QZChar`: the discrete group `ℚ/ℤ`, the carry of two representatives
  in `[0, 1)`, and continuous characters into `ℚ/ℤ`.
* `New.cyclicClass`: the class of `(g, h) ↦ carry (χ g) (χ h) • w`, additive in `χ` and in `w`.
* `New.IsClassOfInvariant`, `New.Cohomology.classOfInvariant`: the map from `ℚ/ℤ` to `H²(Γ, Ωˣ)`
  normalised on unramified cyclic classes.
* `New.IsLocalArtin`, `New.localArtin`, `New.placeOver`: the local Artin map, defined by duality
  with the cyclic classes `New.cyclicClass`, its version on the completion of a number field at a
  prime, and a chosen place over that prime.
* `New.DiscreteModule R Γ`: a discrete `R`-module with a continuous `R`-linear action of `Γ`.

Notions from other files:
* `New.DiscreteUnits Ω`: the group `Ωˣ` written additively, with the discrete topology;
  `New.unitsRep` is the action of `Γ` on it.
* `New.IsFrob A q σ`: `σ` stabilises `A` and `σ • x ≡ x ^ q` modulo the maximal ideal of `A`;
  `New.inertiaGroup Γ A` is the case `q = 1`.
* `New.IsPlaceOver A v`: the valuation subring `A` of `Ω` lies over the prime `v` of the number
  field `K`: an integer of `K` lies in the maximal ideal of `A` exactly when it lies in `v`.

## Relation to the literature

Known; see `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.Local.ArtinMap`,
`Lib.ClassField.Places.LocalFields` and `Lib.ClassField.LocalDuality.CrystallineDuality` for
sources.
-/

noncomputable section

/-!
## Continuous cocycles, H² and compatible pairs

Cochains are functions `G → M` and `G × G → M` (inhomogeneous cochains).

* `New.actionRep`, `New.charRep`: the representation given by a homomorphism into a monoid acting on
  `M`, and the one in which a character `G → Rˣ` acts by scalars.
-/

/-!
## Characters into ℚ/ℤ and the cyclic class of (χ, w)

Symbols in the second cohomology: for a character `χ` and an invariant `w`, the class of the cocycle
`(g, h) ↦ carry (χ g) (χ h) • w`. This class is defined directly by this cocycle; it is the cup
product of `w` with the image `δχ` of `χ` under the connecting map of `0 → ℤ → ℚ → ℚ/ℤ → 0`. This
identification is not proved here, and nothing in this file uses it.

* `New.QZ`: the discrete group `ℚ/ℤ`; `New.QZ.fracRep`: the representative in `[0, 1)`.
* `New.QZ.carry`: the integer `fracRep a + fracRep b - fracRep (a + b)` (`New.QZ.cast_carry`), which
  is 0 or 1 since both representatives lie in `[0, 1)`.
-/

/-!
## Definitions for local class field theory

`A` is a valuation subring of `Ω`. `A.valuation` is multiplicative and below `1` on the maximal
ideal.

Several objects are chosen by `epsilon` from their characteristic property. `New.DiscreteUnits Ω` is
`Ωˣ` written additively, with the action `New.unitsRep`.
-/

section LocalDefs

open _root_.NumberField _root_.Units _root_.NumberField.Units
open scoped _root_.Classical

namespace New

variable (Γ K : Type*) {Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (A : ValuationSubring Ω) [TopologicalSpace Γ]

variable {K} [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-! ### The local Artin map at a prime of a number field -/

/-- The restriction of `New.localArtin Γ A v` to `Kˣ` has its defining property as soon as the
restriction of some homomorphism has it. -/
lemma isLocalArtin_localArtin_comp_of_exists
    (h_exists : ∃ f : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A),
      IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
        (f.comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom))) :
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      ((localArtin Γ A v).comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom)) :=
  Classical.epsilon_spec h_exists

end New

end LocalDefs

/-!
## Discrete modules: restriction, short exact sequences, functions on a finite quotient

* `New.DiscreteModule.restrictAlong`, `New.DiscreteModule.restrictTo`: restriction along a
  continuous homomorphism, and to a subgroup.
* `New.DiscreteModule.submodule`, `New.DiscreteModule.quotient`: a stable submodule, and the
  quotient by it.
* `New.DiscreteModule.funModule`: the functions from the finite quotient `Γ ⧸ U` to `A`, with `g`
  sending `f` to `x ↦ g (f (g⁻¹ • x))`. The maps `New.DiscreteModule.const` go into it and
  `New.DiscreteModule.sum` out of it.
-/

namespace New.DiscreteModule

/-! ### Morphisms, cohomology and restriction -/

/-! ### Short exact sequences -/

end New.DiscreteModule

/-!
## Counting continuous 1-cocycles along exact sequences

* `New.DiscreteModule.Hom.mapZ1`: the map on continuous 1-cocycles given by an equivariant map.
* `New.DiscreteModule.card_eq_mul_of_exact`: for an exact sequence of groups `0 → A → B → C`, a
  subgroup `W` of `B` has as many elements as its preimage in `A` times its image in `C`.
* `New.DiscreteModule.Hom.card_eq_card_comap_mul_card_map`: the same count for a group `W` of
  continuous 1-cocycles of `N`, along `0 → Z¹(M) → Z¹(N) → Z¹(P)` for `0 → M → N → P` exact.

Cardinalities are `Nat.card`, which is `0` on infinite types.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gram matrix of a space is invertible and hermitian; group elements from isometries

Let `E` be a number field and `s : n → ℤˣ` a family of signs. The standard form `New.stdForm E s`
is its own inverse. It is hermitian when `E` has a CM type (`CMType E`), and then the Gram matrix
of a space is invertible and hermitian. For a CM field, matrices that preserve the standard form
give elements of the adelic unitary group.

## Notation

* `New.𝔸 E`: the adeles of `E`, with the diagonal embedding `New.toAdele : E →+* 𝔸 E`, given at
  the infinite places by the chosen CM type of `E`.
* `New.stdForm E s`: the diagonal adelic matrix with the signs `s` at the infinite places and `1`
  at the finite places.
* `New.Space E n s`: a matrix `J` over `E` with an invertible adelic matrix `x` such that
  `xᴴ * J.map toAdele * x` is `New.stdForm E s`.
* `New.G E s`: the adelic unitary group of the standard form; `New.G.adeleMatrix` is the matrix of
  an element.

## Main definitions and results

* `New.Space.isUnit_J`, `New.Space.isHermitian_J`: `J` is invertible and hermitian.
* `New.G.ofMatrix`: the group element given by a matrix that preserves the standard form.
-/

section SpaceGram

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

namespace Space

lemma isHermitian_J (V : Space E n s) : V.J.IsHermitian := by
  have h_adelic : V.Jᴴ.map toAdele = V.J.map toAdele := by
    simp [← conjTranspose_map_toAdele, map_J, mul_assoc]
  exact map_injective toAdele.injective h_adelic

lemma conjTranspose_J (V : Space E n s) : V.Jᴴ = V.J := V.isHermitian_J.eq

/-- The Gram matrix `J` of a space `V` is hermitian, so for matrices `X`, `Y` over `E` with rows
indexed by `n`, the matrix `Yᴴ J X` is the conjugate transpose of `Xᴴ J Y`. -/
lemma conjTranspose_mul_J_mul_swap (V : Space E n s) {a b : Type*} (X : Matrix n a E)
    (Y : Matrix n b E) :
    Yᴴ * V.J * X = (Xᴴ * V.J * Y)ᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, V.conjTranspose_J,
    Matrix.mul_assoc]

end Space

end New

end SpaceGram
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.WeakApproximation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Closed matrix embedding of adelic unitary groups, discrete rational points, weak approximation

This file concerns the adelic unitary group `New.G E s = G_∞ × G_f` over a CM field `E` (hypothesis
`IsCMField E`; the discreteness instance and the `New.Space` results assume `CMType E` instead,
which makes `E` a CM field), together with the rational points of a hermitian space `V` with signs
`s`. When all signs are `1`, the finite parts of the rational points form a discrete subgroup of
`G_f`.

## Main definitions and results

* `New.G.isClosedEmbedding_adeleMatrix`: sending `g` to its adelic matrix is a closed embedding.
  Hence a map into the group is continuous when its matrix is (`New.G.continuous_iff`), and elements
  with the same matrix are equal (`New.G.ext_adeleMatrix`).
* An instance: for a space `W` whose signs are all `1`, the group `New.Space.Γf` of finite parts of
  the rational points is discrete in `G_f`.
* `New.Space.cayleyMap`: a map from all rational matrices to the rational points, through the Cayley
  transform of a rational skew matrix.
* `New.Space.eventually_tendsto_cayleyMap`: for all but finitely many parameters `c`, the image of
  `A` under this map tends to `g` at a given place as `A + e • B` (`A` rational, `B` adelic) tends
  to `V.toRatCoords g`, if the place kills the adeles `e` and `star e`.
* `New.Space.weak_approximation`: weak approximation. The consequence that a rational translate of a
  finite adelic point is integral above a prime is `New.exists_mul_mem_integralAbove`, in
  `Lib.Adelic.AutomorphicForms.PAdicGauge`.

Notions from other files:
* `New.G E s`: the adelic unitary group for the signs `s`; `New.G.adeleMatrix g` is the `n × n`
  matrix over the adeles of its element `g`.
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
* `New.Space.ratEmbed`, `New.Space.embFin`: `γ ↦ x⁻¹ γ x` from the rational unitary group of `J` to
  `G`, and its finite part; their images are `New.Space.Γ` and `New.Space.Γf`.
* `New.Space.toRatCoords`: `g ↦ x g x⁻¹` from `G` to the adelic unitary group of `J`.

## Relation to the literature

Known result: weak approximation for unitary groups. Source: V. Platonov, A. Rapinchuk, Algebraic
Groups and Number Theory, 1994, ch. 7. Here a hermitian space comes with an adelic frame to a fixed
diagonal form, and this form is the identity at all finite places, so every space of one signature
shares one adelic group.
-/

/-! ## Closed embedding into matrices and discreteness of rational points -/

namespace New

open _root_.NumberField _root_.Topology _root_.GRHReadable.New.U

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

/-- Elements of the adelic unitary group with the same adelic matrix are equal. -/
lemma G.ext_adeleMatrix {g g' : G E s} (h : g.adeleMatrix = g'.adeleMatrix) : g = g' :=
  isClosedEmbedding_adeleMatrix.injective h

end New

/-!
## Weak approximation at infinity and finitely many finite places

Let `x` be the point of `V`. Then `V.toRatCoords g = x g x⁻¹` and `V.ratEmbed γ = x⁻¹ γ x`
translate between `New.G` and the unitary group of `V.J`.

The idea: let `γ = V.toRatCoords g` and take a rational `c` with `star c * c = 1` and `1 + c γ`
invertible at the given places. The Cayley transform of `c γ` is skew for `V.J`, rational skew
matrices `u` approach it, and the rational isometries `c⁻¹ (1 - u) (1 + u)⁻¹` approach `γ`; so
their images under `V.ratEmbed` approach `g`. The matrices `u` come from rational matrices that
approach `γ` (`New.Exchange.denseRange_rat_matrix_add`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational points and vectors of spaces under sums, moves and block embeddings

Elementary facts on adelic unitary groups and hermitian spaces.

* `New.U.mem_range_sum_left`, `New.U.mem_range_sum_right`: which unitary matrices for a block
  diagonal form come from one block.
* `New.Space.mem_Gamma_iff_range`: `g` is a rational point iff `x g x⁻¹` has rational entries.
* `New.Space.witt`: Witt's theorem for the form of a space.
* `New.Space.stdForm_vecAtPoint`: in the coordinates of the point, the form `J` becomes
  `New.stdForm`.

A space `V` (`New.Space`) is a rational matrix `J` with an adelic point `x` such that `xᴴ J x` is
the standard form of signs `s`; `New.G E s` is the adelic unitary group of that form. Rational
unitary matrices and rational vectors are read in these coordinates by `V.ratEmbed γ = x⁻¹ γ x`,
with image `V.Γ`, and `V.vecAtPoint y = x⁻¹ y`.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `g.adeleMatrix` is the adelic matrix of `g`.
* `New.Space.sum`, `New.Space.reindex`, `New.Space.move`: the block diagonal sum of two spaces, the
  relabelling of the indices, and the space `(J, x a)` for `a` in G.
* `New.signedSpace`: the standard space with matrix diag(s), defined when E has a primitive 5040th
  root of unity (`New.HasPrimitiveRoot5040`).

## Relation to the literature

Witt's extension theorem for hermitian forms is classical; `New.Space.witt` is its matrix form
`New.witt` applied to the matrix of a space.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology

namespace New

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

/-! ### Block embeddings and continuity -/

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

/-! ### Rational points and vectors of a space -/

/-! ### Sums, relabelling and moves -/

attribute [local simp] _root_.GRHReadable.New.Space.mem_Gamma_iff_range
/-- The coordinates of a concatenated rational vector at the point of a sum of two spaces are the
concatenated coordinates. -/
lemma sum_vecAtPoint (y : n → E) (z : m → E) :
    (V.sum W).vecAtPoint (y ⊕ᵥ z) = V.vecAtPoint y ⊕ᵥ W.vecAtPoint z := by
  simp [vecAtPoint, sum, blockGL, Function.comp_def, fromBlocks_mulVec]

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.QuadField.instNumberFieldSubtypeComplexMemIntermediateFieldRat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isClosed_decompGroup _root_.GRHReadable.New.isClosed_inertiaGroup _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Valuation subrings over primes, primes from p-adic embeddings, and the efg formula

Places of an extension `Ω` of a number field `K` are treated as valuation subrings of `Ω` lying over
primes of `𝓞 K`. An embedding `σ` of a number field `E` into an ultrametric normed field over `ℚ_p`
induces a prime of `E` above `p` and extends to the finite adeles of `E`. The formula
`g * (e * f) = [L : K]` is restated in terms of finite places.

## Main definitions and results

* `New.IsPlaceOver.isEquiv`, `New.IsPlaceOver.unique`: `A` induces the `v`-adic valuation up to
  equivalence, and determines `v`.
* `New.FinPlace.isPlaceOver_placeOver`, `New.exists_isPlaceOver_of_val_ne_one`: every `v` has a
  valuation subring of `New.Ω` over it; for `Ω/K` algebraic, every `A` whose valuation is not `1` at
  some nonzero element lies over some `v`.
* `New.finite_ramified`: almost all inertia groups lie in a given open subgroup of `Γ`.
* `New.IsPlaceOver.exists_smul`: the Galois group `Γ` is transitive on the `A` over `v`.
* `New.placeOfEmb`: the prime induced by `σ`; it consists of the integers with `‖σ x‖ < 1`
  (`New.mem_placeOfEmb`) and contains `p` (`New.natCast_mem_placeOfEmb`).
* `New.exists_placeOfEmb_extension`, `New.placeOfEmbExtension`: `σ` extends continuously to the
  completion of `E` at that prime.
* `New.adeleExtension`: the resulting ring homomorphism on finite adeles; it is continuous, extends
  `σ` and sends integral adeles to elements of norm at most one (`New.norm_adeleExtension_le_one`).

Notions from other files:
* `New.FinPlace K`: a nonzero prime of `𝓞 K`; `v.q` is its absolute norm; a `New.ClosurePlace` is a
  valuation subring of `New.Ω`, the algebraic closure of `ℚ`.
* `A x`, for a valuation subring `A` of `Ω`: the value `A.valuation x`; for `x : K`,
  `valuationVia K A x` is `A.valuation (algebraMap K Ω x)`.
* `New.IsProGalois Γ K Ω`: `Γ` is a profinite Galois group of `Ω / K` with open stabilisers.
* `New.inertiaGroup Γ A`: the `σ` in `Γ` that stabilise `A` and act trivially modulo its maximal
  ideal.
* `New.PadicField`: a normed field that is a normed algebra over `ℚ_p`, not necessarily complete.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Places of extensions of number fields as valuation subrings over primes

Places of an extension `Ω` of a number field `K` are handled as valuation subrings `A` of `Ω`.
`New.IsPlaceOver A v` says that an integer of `K` is in the maximal ideal of `A` exactly when it
lies in the prime `v`. The tool is the centre `New.Cohomology.centrePrime K A`, a prime ideal of
`𝓞 K`.
-/

section Places

open _root_.GRHReadable.New _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Pointwise _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Cohomology _root_.WithZero _root_.Valuation _root_.GRHReadable.Nat _root_.Nat _root_.IsScalarTower _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.IsLocalRing _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.IsGaloisGroup
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

 namespace New

variable {v v' : FinPlace K} (h : IsPlaceOver A v)
  {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

variable [NumberField K] [NumberField L]

variable (K) [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] [Algebra.IsAlgebraic K Ω]

variable {K}

/-! ### The action of the Galois group on places -/

variable (Γ)

include h

omit [Algebra.IsAlgebraic K Ω] in
/-- If `A` lies over the prime `v` of `K` (the section hypothesis `h : IsPlaceOver A v`), it lies
over some prime `u` of `L` above `v`, for `Ω / L` algebraic. -/
lemma IsPlaceOver.exists_above [Algebra.IsAlgebraic L Ω] :
    ∃ u : FinPlace L, IsPlaceOver A u ∧ u.below K = v := by
  -- The norm of `v` is nonzero and of value below `1`, so `A` lies over some place `u` of `L`.
  -- `↓`: `map_ne_zero` applies before simp unfolds the casts.
  have h_ne : algebraMap K Ω (absNorm v.asIdeal : 𝓞 K) ≠ 0 := by simp [↓map_ne_zero]
  have h_val : A.valuation (algebraMap K Ω (absNorm v.asIdeal : 𝓞 K)) < 1 :=
    (h _).mpr (absNorm_mem _)
  obtain ⟨u, hu⟩ : ∃ u : FinPlace L, IsPlaceOver A u :=
    exists_isPlaceOver_of_val_ne_one L h_ne h_val.ne
  exact ⟨u, hu, hu.isPlaceOver_below.unique h⟩

/-- The Galois group acts transitively on the places over `v`: if `A` lies over `v` (the section
hypothesis `h : IsPlaceOver A v`) and so does `A'`, then `g • A = A'` for some `g` in `Γ`. Here
`Γ` is a profinite Galois group of `Ω / K` (`G : IsProGalois Γ K Ω`) and `Ω / K` is algebraic. -/
lemma IsPlaceOver.exists_smul (hA' : IsPlaceOver A' v) : ∃ g : Γ, g • A = A' := by
  -- Some `g` carries the centre of `A` in `𝓞 Ω` to that of `A'`, both over `v`. Then `g • A` and
  -- `A'` lie over the same prime of any finite extension `F` of `K` in `Ω`, so they agree on `F`.
  -- Give `𝓞 Ω` the discrete uniformity; the action is then continuous as stabilisers are open.
  let discreteUniformity : UniformSpace (𝓞 Ω) := ⊥
  have h_cont : ContinuousSMul Γ (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
    Subgroup.isOpen_mono (fun σ hσ ↦ RingOfIntegers.ext hσ) (G.isOpen_stabilizer (x : Ω))
  obtain ⟨g, hg⟩ : ∃ g : Γ, centrePrime Ω A' = g • centrePrime Ω A :=
    IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 K) _ _
      (h.centrePrime_liesOver.over.symm.trans hA'.centrePrime_liesOver.over)
  refine ⟨g, SetLike.ext fun x ↦ ?_⟩
  -- `x` lies in the fixed field `F` of its open stabilizer, a number field.
  have h_open : Fact (IsOpen (MulAction.stabilizer Γ x : Set Γ)) := ⟨G.isOpen_stabilizer x⟩
  let F : IntermediateField K Ω := fixedFieldOf (MulAction.stabilizer Γ x)
  obtain ⟨w, hw_A', -⟩ : ∃ w : FinPlace F, IsPlaceOver A' w ∧ w.below K = v := hA'.exists_above
  have hw_gA : IsPlaceOver (g • A) w := fun y ↦ by
    -- Both sides say that the image of `y` in `𝓞 Ω` lies in the centre of `A'`, which is the
    -- centre of `A` moved by `g`.
    have h_centre : algebraMap (𝓞 F) (𝓞 Ω) y ∈ g • centrePrime Ω A ↔
        algebraMap (𝓞 F) (𝓞 Ω) y ∈ centrePrime Ω A' := by rw [hg]
    have h_coe : ((algebraMap (𝓞 F) (𝓞 Ω) y : 𝓞 Ω) : Ω) = ((y : F) : Ω) := rfl
    simpa [mem_centrePrime, ← hw_A' _, mem_pointwise_smul_iff_inv_smul_mem,
      ← smul_apply_smul_lt_one_iff g (A := A), algebraMap.smul', valuationVia,
      ← RingOfIntegers.coe_eq_algebraMap, h_coe] using h_centre
  -- Both valuations restrict on `F` to one equivalent to that of `w`; compare `x` with `1`.
  simpa using hw_gA.isEquiv.trans hw_A'.isEquiv.symm ⟨x, fun σ ↦ σ.property⟩ 1

end New

end Places

/-!
## The prime induced by a p-adic embedding and its extension to finite adeles

Conventions: `New.FinPlace E` is the type of nonzero primes of `𝓞 E`, `New.LocField w` the
completion at `w` with valuation `v`, and `New.Ô E` the ring of integral finite adeles. The field
`F` is a normed field over `ℚ_p` (`New.PadicField F p`) whose norm is ultrametric.
-/

section PadicEmbedding

open _root_.NumberField _root_.Valued _root_.NormedField _root_.Valuation _root_.ComplexConjugate _root_.IntermediateField _root_.Module _root_.IsDenseInducing _root_.NNReal

namespace New

/-! ### The prime induced by an embedding -/

/-! ### Extension to the completion and to finite adeles -/

/-! ### Compatibility with complex conjugation -/

end New

end PadicEmbedding

/-!
## The formula efg = n for Galois extensions of number fields

`New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg` restates Mathlib's formula
`g * (e * f) = [L : K]` for a finite place `w` of a Galois extension `L / K` of number fields,
counting places (`New.FinPlace`) over `w.below K` instead of prime ideals.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.KummerFiniteness
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isLocalGalois_padic
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Index of l-th powers in a local field and finiteness of Kummer 1-cocycles

Let `L` be a local field with ring of integers `O`. `New.IsLocalGalois Γ L A` makes `Γ` the absolute
Galois group of `L`, acting on an algebraic closure `Ω` and stabilising its valuation ring `A`; then
`O = A ∩ L` is `New.valRingBelow L A`, a discrete valuation ring with finite residue field. Absolute
values `|x|` are the multiplicative valuation `A.valuation x`. This file counts the `l`-th power
classes in `Lˣ` and deduces the number of continuous 1-cocycles `Γ → Ωˣ` killed by `n`.

## Main definitions and results

* `New.cokerKerIndex_local_units`: `#(Lˣ / Lˣ ^ l) / #μ_l(L) = l · #(O / l)`.
* `New.IsLocalGalois.card_kummer_cocycles`: there are `n² · #(O / n)` continuous 1-cocycles
  `Γ → Ωˣ` killed by `n`; `New.IsLocalGalois.card_ker_natCast_Z1_unitsModule` and
  `New.IsLocalGalois.finite_ker_natCast_Z1_unitsModule` state the count and the finiteness apart.
* `New.IsLocalGalois.finite_Z1`: a finite discrete `Γ`-module has finitely many continuous
  1-cocycles.

Notions from other files:
* `New.cokerKerIndex`: `#coker / #ker` of a linear map, a rational number that is `0` if either
  group is infinite.
* `New.DiscreteModule`: a discrete `Γ`-module over `R`: an `R`-module with the discrete topology
  and a continuous `R`-linear action of the topological group `Γ`.
* `New.Z1 ρ`: the continuous 1-cocycles of the representation `ρ`; `New.unitsModule Γ` is `Ωˣ`,
  written additively, as a discrete `Γ`-module.

## Relation to the literature

Known; see `Lib.ClassField.LocalDuality.CrystallineDuality` for sources.
-/

/-!
## The index of l-th powers in the multiplicative group

It rests on a form of Hensel's lemma for l-th roots, proved first in the algebraic closure and then
descended by Galois invariance.
-/

section LocalPowerIndex

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Nat _root_.Nat _root_.Polynomial _root_.Valuation _root_.IsLocalRing _root_.Function.Exact _root_.Module _root_.LinearMap

/-- The index of `l`-th powers in a field `L`, where `Γ = Gal(Ω/L)` with `Ω` algebraically closed of
characteristic 0 and `O = New.valRingBelow L A` a discrete valuation ring with finite residue field
(`New.IsLocalGalois Γ L A`). Let `l ≠ 0` and let `Y` be an additive group isomorphic to `Lˣ` (by
`y`). For multiplication by `l` on `Y`, the index `#(Y / l Y) / #Y[l]` (a) is not `0`, that is, both
groups are finite; (b) equals `l · #(O / l O)`. -/
lemma New.cokerKerIndex_local_units {Γ L Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field L]
    [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    (hLocal : IsLocalGalois Γ L A) (l : ℕ) [NeZero l] {Y : Type} [AddCommGroup Y]
    (y : Y ≃+ Additive Lˣ) :
    -- (a) both groups are finite
    cokerKerIndex (l : End ℤ Y) ≠ 0 ∧
    -- (b) the value of the index
    cokerKerIndex (l : End ℤ Y) =
      l * Nat.card (valRingBelow L A ⧸ span {(l : valRingBelow L A)}) := by
  -- The index is multiplicative in `1 → Oˣ → Lˣ → ℤ → 0`, it is `l` on `ℤ`, and `Oˣ` may be
  -- replaced by the subgroup `V = 1 + l π O` of finite index. On `V` the `l`-th power map is
  -- injective, and `a ↦ (a - 1) / (l π)` identifies its cokernel with `O / l`.
  obtain ⟨π, hπ⟩ := hLocal.exists_isUniformiser
  -- The fields of `hLocal` (discrete valuation ring, finite residue field, …) as local instances.
  have h_fields := hLocal
  obtain ⟨⟩ := h_fields
  have h_char : CharZero L := (algebraMap L Ω).charZero
  -- `w` is the absolute value of `L`.
  set w : Valuation L A.ValueGroup := A.valuation.comap (algebraMap L Ω)
  have h_finite_l : Finite (valRingBelow L A ⧸ span {(l : valRingBelow L A)}) :=
    hLocal.finite_quotient_span_singleton (by simpa using NeZero.ne l)
  have lπ_lt : w (l * π) < A.valuation l := by simp [w, hπ.valuationVia_lt_one, pos_iff, NeZero.ne]
  have div_mem {x : L} : x / (l * π) ∈ valRingBelow L A ↔ w x ≤ w (l * π) := by
    simp [div_le_one₀, w, pos_iff, NeZero.ne]
  -- The order `f : Y → ℤ`, whose kernel is the unit group.
  obtain ⟨f₀, f_surj, h_ord⟩ := hLocal.exists_surjective_ord hπ y
  let f := f₀.toIntLinearMap
  have val_ker (a : f.ker) : w (y a).toMul = 1 := by
    simpa [w] using (h_ord a 0).mpr a.property
  -- `V` is the subgroup `1 + l π O` of the unit group.
  let V : Submodule ℤ f.ker :=
    (AddSubgroup.ofSub {a : f.ker | ((y a).toMul.val - 1) / (l * π) ∈ valRingBelow L A}
      ⟨0, by simp⟩ fun a ha b hb ↦ by
        -- As `|b| = 1`, `a / b - 1` has the absolute value of `(a - 1) - (b - 1)`.
        simpa [val_ker, div_mem, ← division_def, ← sub_div, div_sub_one] using
          sub_mem ha.out hb.out).toIntSubmodule
  -- The element `1 + x` of `V`, for `x ∈ l π O`.
  let oneAdd (x : L) (hx : w x ≤ w (l * π)) : V :=
    have h_val : w (1 + x) = 1 := w.map_one_add_of_lt ((hx.trans_lt lπ_lt).trans_le (by simp))
    have h_ne : 1 + x ≠ 0 := fun h_zero ↦ by simp [h_zero] at h_val
    have h_ker : f (y.symm (.ofMul (.mk0 (1 + x) h_ne))) = 0 :=
      (h_ord _ 0).mp (by simpa [w] using h_val)
    ⟨⟨y.symm (.ofMul (.mk0 (1 + x) h_ne)), h_ker⟩, div_mem.mpr (by simp_all)⟩
  -- Reduction modulo `l π` embeds `Oˣ / V` into the finite ring `O / l π`.
  have h_finite_index : Finite (f.ker ⧸ V) := by
    refine (hLocal.finite_quotient_span_singleton (x := l * ⟨π, hπ.valuationVia_lt_one.le⟩)
      (by simpa [Subtype.ext_iff] using NeZero.ne l)).of_injective
      (fun a ↦ mk _ ⟨(y a.out).toMul, (val_ker a.out).le⟩) fun a b hab ↦ ?_
    -- Equal residues mod `l π` of representatives put their quotient in `V`.
    have h_quot : w (((y (a.out - b.out : f.ker)).toMul : L) - 1) ≤ w (l * π) := by
      simpa [mk_span_eq_iff_dvd_sub, dvd_iff_valuationVia_le, val_ker, w, div_sub_one,
        valuationVia] using hab
    exact out_equiv_out.mp (V.quotientRel_def.mpr (div_mem.mpr h_quot))
  -- An `l`-th root of unity closer to `1` than `|l|` is `1`.
  have ker_pow : LinearMap.ker (l : End ℤ V) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun a ha ↦ ?_
    have h_pow : (y a).toMul.val ^ l = 1 := by
      simpa using congrArg (fun v : V ↦ ((y v).toMul : L)) ha
    have h_close : A.valuation (algebraMap L Ω (y a).toMul - 1) < A.valuation l := by
      simpa [w] using (div_mem.mp a.property).trans_lt lπ_lt
    simpa using eq_one_of_pow_eq_one_of_valuation_sub_lt h_pow h_close
  -- `red a` is the class of `(a - 1) / (l π)` in `O / l`; it is additive by `h_defect`.
  have h_defect (s t : L) : (s * t - 1) / (l * π) - ((s - 1) / (l * π) + (t - 1) / (l * π)) =
      l * ((s - 1) / (l * π) * ((t - 1) / (l * π)) * π) := by field
  let red : V →ₗ[ℤ] valRingBelow L A ⧸ span {(l : valRingBelow L A)} :=
    (AddMonoidHom.mk' (fun a : V ↦ mk (span {(l : valRingBelow L A)}) ⟨_, a.property⟩) fun a b ↦ by
      refine mk_span_eq_iff_dvd_sub.mpr
        ⟨⟨_, a.property⟩ * ⟨_, b.property⟩ * ⟨π, hπ.valuationVia_lt_one.le⟩, Subtype.ext ?_⟩
      simpa using h_defect _ _).toIntLinearMap
  have red_surj : Function.Surjective red := by
    refine Quot.ind fun x ↦ ?_
    -- `x` is the image of `1 + x l π`.
    have h_le : w ((x : L) * (l * π)) ≤ w (l * π) := div_mem.mp (by simp [NeZero.ne])
    refine ⟨oneAdd ((x : L) * (l * π)) h_le, congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)⟩
    simp [oneAdd, NeZero.ne]
  have red_exact : Function.Exact (l : End ℤ V) red := by
    refine .of_comp_of_mem_range ?_ fun a ha ↦ ?_
    · ext
      simpa using mul_eq_zero_of_left (mk_singleton_self _) _
    · -- If `l ∣ (a - 1) / (l π)`, Hensel's lemma gives an `l`-th root of `a` in `V`.
      -- `ha`: `l` divides `(a - 1) / (l π)` in `O`, that is, `|(a - 1) / (l π)| ≤ |l|`.
      have h_near :
          A.valuation (algebraMap L Ω (y a).toMul.val - 1) ≤ A.valuation l * w (l * π) := by
        simpa [w, div_le_iff₀, NeZero.ne, valuationVia, pos_iff] using
          dvd_iff_valuationVia_le.mp ((eq_zero_iff_dvd (l : valRingBelow L A) _).mp ha)
      obtain ⟨x, hx_pow, hx⟩ :=
        exists_local_root_near_one Γ A (by simp [NeZero.ne]) lπ_lt h_near
      refine ⟨oneAdd (x - 1) (by simpa [w] using hx), Subtype.ext (Subtype.ext (y.injective ?_))⟩
      ext
      simp [oneAdd, hx_pow]
  -- Pass from `f.ker` to `V` (the inclusion has finite kernel and cokernel), and read off the
  -- kernel and the cokernel on `V`.
  have idx_units :
      cokerKerIndex (l : End ℤ f.ker) =
        Nat.card (valRingBelow L A ⧸ span {(l : valRingBelow L A)}) := by
    rw [← cokerKerIndex_natCast_eq_of_ne_zero V.subtype (by simp [ne_of_gt, cokerKerIndex]),
      cokerKerIndex, ker_pow, card_congr (red_exact.linearEquivOfSurjective red_surj).toEquiv]
    simp
  -- Split off `ℤ`, where the index is `l`.
  rw [cokerKerIndex_mul_of_exact _ f (by simp) f.exact_subtype_ker_map f_surj
      (by simp [idx_units, ne_of_gt]),
    idx_units, cokerKerIndex_eq_pow_finrank.right]
  simp [mul_comm, NeZero.ne]

end LocalPowerIndex

/-!
## Kummer count and finiteness of continuous 1-cocycles

`New.DiscreteUnits` is Ωˣ written additively, `New.unitsModule` the same as a discrete Γ-module, and
`New.Z1` the module of continuous 1-cocycles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.InvariantMap
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUOfNatMatrix _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isLocalGalois_padic
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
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
# The local invariant Br(k) ≅ Q/Z and its behaviour under restriction and maps of local fields

The invariant map of local class field theory, for a henselian local field `k` of characteristic `0`
with absolute Galois group `Γ` acting on `Ω` (`New.IsLocalGalois`).

* `New.IsLocalGalois.isClassOfInvariant_classOfInvariant`: the chosen map
  `New.Cohomology.classOfInvariant` from ℚ/ℤ to H²(Γ, Ωˣ) is injective and computes the cyclic
  classes of unramified characters.
* `New.IsLocalGalois.classOfInvariant_bijective`: `New.Cohomology.classOfInvariant` is bijective, so
  it identifies ℚ/ℤ with H²(Γ, Ωˣ).
* `New.Cohomology.resH2_classOfInvariant`, `New.IsLocalGalois.exists_resH2_classOfInvariant_eq`:
  restriction to an open subgroup multiplies the invariant by the index and is onto.
* `New.IsLocalGalois.pairMapH2_classOfInvariant_of_ordRat_eq`,
  `New.IsLocalGalois.pairMapH2_classOfInvariant`: a map of local fields with ramification index `e`
  and residue degree `f` multiplies the invariant by `e * f`.

Notions from other files:
* `New.unitsModule`, `New.unitsRep`: `Ωˣ` written additively (`New.DiscreteUnits`) with the action
  of `Γ`, as a discrete module and as a representation; `H0` are its `Γ`-invariants, the units
  of `k`.
* `New.DiscreteModule.resH2`: restriction of a class in `H²(Γ, M)` to a subgroup of `Γ`; a class is
  split by `V` when its restriction to `V` is zero.
* `New.cyclicClass`: the cyclic class (symbol) `(χ, w) = δχ ∪ w` of a character `χ : Γ → ℚ/ℤ` and
  an invariant `w`.

## Relation to the literature

Known; see `Lib.ClassField.Local.ArtinMap` for sources.
-/

namespace New.IsLocalGalois

open _root_.GRHReadable.New.Cohomology _root_.Function _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.QuotientGroup _root_.GRHReadable.New.QZ _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] (V : OpenSubgroup Γ) {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

/-- Let `V` be an open normal subgroup of prime index in `Γ`. If `β ≠ 0` in `H²(Γ, Ωˣ)` is split
by `V` (its restriction to `V` is zero), then every class `x` split by `V` is an integer multiple
of `β`.

This is the case of prime index of `mem_zmultiples_of_resH2_eq_zero`: the classes split by `V` are
the symbols `(ψ, y)` with `ker ψ = V` and `y ∈ kˣ`, and they form a quotient of `kˣ` modulo
norms, a group of prime order `[Γ : V]`. -/
lemma mem_zmultiples_of_index_prime [V.Normal] {β x : (unitsModule Γ).H2} (h_prime : V.index.Prime)
    (hβ : (unitsModule Γ).resH2 V β = 0) (hβ_ne : β ≠ 0) (hx : (unitsModule Γ).resH2 V x = 0) :
    x ∈ AddSubgroup.zmultiples β := by
  -- Write `V = ker ψ`. The symbol map `y ↦ (ψ, y)` sends `kˣ` onto the classes split by `V` and
  -- kills the norms `N`; by Tate's formula `kˣ ⧸ N` has prime order `[Γ : V]`, so the image of
  -- `β ≠ 0` generates.
  have h_fact : Fact V.index.Prime := ⟨h_prime⟩
  -- The fixed field of `V` is local, and `#(O' / n) = #(O / n) ^ [Γ : V]` for the valuation rings.
  have h_ext : IsLocalExtension k A (V : Subgroup Γ) (fixedFieldOf (V : Subgroup Γ)) := of_finite V
  have h_cyclic : IsCyclic (Γ ⧸ (V : Subgroup Γ)) := isCyclic_of_prime_card (p := V.index) rfl
  obtain ⟨ψ, hψ⟩ : ∃ χ : QZChar Γ, QZChar.ker χ = V := exists_ker_eq_of_isCyclic V h_cyclic
  -- From here on `V` is the kernel of the character `ψ`.
  obtain ⟨V, V_open⟩ := V
  obtain rfl : QZChar.ker ψ = V := hψ
  -- The split classes are the symbols `(ψ, y)` with `y ∈ kˣ`.
  have split_iff : ∀ z : (unitsModule Γ).H2, (unitsModule Γ).resH2 (QZChar.ker ψ) z = 0 ↔
      ∃ y : kˣ, z = cyclicClass unitsRep ψ (ofBase Γ Ω (Additive.ofMul y)) :=
    (cyclicClass_spec ψ).left
  obtain ⟨y, rfl⟩ := (split_iff β).mp hβ
  obtain ⟨z, rfl⟩ := (split_iff x).mp hx
  -- The symbol map kills the group `N` of norms.
  let N : Subgroup kˣ := map (Units.map (Algebra.norm k : fixedFieldOf (ker ψ) →* k)) ⊤
  let f : kˣ ⧸ N →* Multiplicative (unitsModule Γ).H2 :=
    lift N ((cyclicClass unitsRep ψ).comp (ofBase Γ Ω)).toMultiplicativeRight fun _ ⟨b, _, hb⟩ ↦
      (cyclicClass_eq_zero_iff_norm _).mpr ⟨b, hb⟩
  have f_mk (a : kˣ) : f (a : kˣ ⧸ N) =
      Multiplicative.ofAdd (cyclicClass unitsRep ψ (ofBase Γ Ω (Additive.ofMul a))) := rfl
  -- Tate's formula for the norm from the fixed field `K` of `ker ψ`: with `l = [Γ : ker ψ]`,
  -- `c = #(O / l)` for the integers `O` of `k`, and `q(Y) = #(Y / Y ^ l) / #Y[l]`, it reads
  -- `[kˣ : N] ^ (l - 1) * q(Kˣ) = q(kˣ) ^ l`, where `q(kˣ) = l * c` and `q(Kˣ) = l * c ^ l`.
  have card_eq : Nat.card (kˣ ⧸ N) = (QZChar.ker ψ).index := by
    set l : ℕ := (QZChar.ker ψ).index
    set c : ℕ := Nat.card (valRingBelow k A ⧸ Ideal.span {(l : valRingBelow k A)})
    have h_ne_l : NeZero l := ⟨h_prime.ne_zero⟩
    let q (Y : Type) [CommGroup Y] : ℚ :=
      cokerKerIndex (l : Module.End ℤ (Additive (⊤ : Subgroup Y)))
    obtain ⟨qk_ne, qk_eq⟩ : q kˣ ≠ 0 ∧ q kˣ = l * c :=
      cokerKerIndex_local_units L l topEquiv.toAdditive
    have qK_eq : q (fixedFieldOf (ker ψ))ˣ = l * c ^ l := by
      rw [← Nat.cast_pow, ← h_ext.card_quotient]
      exact (cokerKerIndex_local_units h_ext.isLocalGalois l topEquiv.toAdditive).right
    have tate : (N.relIndex ⊤ : ℚ) ^ (l - 1) * q (fixedFieldOf (ker ψ))ˣ = q kˣ ^ l :=
      tate_index_formula_norm l (finrank_fixedFieldOf (QZChar.ker ψ)) ⊤ ⊤ (comap_top _).symm
        (fun g y _ ↦ mem_top _) (fun _ _ ↦ ⟨1, mem_top _⟩) qk_ne
    rw [qK_eq, qk_eq, relIndex_top_right] at tate
    exact Nat.eq_of_pow_sub_one_mul_eq_mul_pow h_prime (by rwa [← qk_eq]) tate
  have y_ne : (y : kˣ ⧸ N) ≠ 1 := fun hy ↦ hβ_ne (by rw [← ofAdd_eq_one, ← f_mk, hy, map_one])
  -- So `z` is a power `y ^ m` modulo `N`, and applying `f` gives `(ψ, z) = m • (ψ, y)`.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (y : kˣ ⧸ N) ^ m = z := mem_zpowers_of_prime_card card_eq y_ne
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m, Multiplicative.ofAdd.injective ?_⟩
  rw [ofAdd_zsmul, ← f_mk, ← f_mk, ← map_zpow, hm]

/-- If the class `β` in `H²(Γ, Ωˣ)` is split by the open normal subgroup `V` (its restriction to
`V` is zero) and is killed only by multiples of `[Γ : V]`, then every class `x` split by `V` is an
integer multiple of `β`. -/
lemma mem_zmultiples_of_resH2_eq_zero [V.Normal] {β x : (unitsModule Γ).H2}
    (hβ : (unitsModule Γ).resH2 V β = 0) (hβ_order : ∀ n : ℕ, n • β = 0 → V.index ∣ n)
    (hx : (unitsModule Γ).resH2 V x = 0) : x ∈ AddSubgroup.zmultiples β := by
  -- Reduce via `mem_of_prime_step` to a single step `V ≤ W ≤ U` with `W` of prime index in `U`,
  -- done over the fixed field of `U`: given a multiple `s` of `β` with `x - s` split by `W`, find
  -- one with `x - s` split by `U`.
  refine mem_of_prime_step _ hx fun U W hW_normal hVU hVW hW_prime s hs hxs ↦ ?_
  -- `V_U` and `V'` are `V` seen inside `U` and `W`. The class `β'` on `U` dies on `W`, because a
  -- class split by an open subgroup is killed by its index (`index_smul_eq_zero_of_resH2`).
  let V_U : OpenSubgroup (U : Subgroup Γ) := V.comap (Subgroup.subtype _) continuous_subtype_val
  let V' : OpenSubgroup (W : Subgroup U) := V_U.comap (Subgroup.subtype _) continuous_subtype_val
  let β' : ((unitsModule Γ).restrictTo U).H2 := V'.index • (unitsModule Γ).resH2 U β
  -- `β` restricted to `U` is split by `V_U`, and then by `V'` inside `W`.
  have hβ_U : ((unitsModule Γ).restrictTo U).resH2 V_U ((unitsModule Γ).resH2 U β) = 0 :=
    resH2_subgroupOf_eq_zero_symm (by rw [hβ, map_zero])
  have dies : ((unitsModule Γ).restrictTo U).resH2 W β' = 0 := by
    simp only [β', map_nsmul]
    exact index_smul_eq_zero_of_resH2 V' (resH2_subgroupOf_eq_zero_symm (by rw [hβ_U, map_zero]))
  have index_eq : V.index = V'.index * U.index * W.index := by
    -- `V'.index` is by definition the relative index of `V` (inside `U`) in `W`.
    change V.index = ((V : Subgroup Γ).subgroupOf U).relIndex W * U.index * W.index
    rw [mul_right_comm, relIndex_mul_index hVW, ← relIndex_mul_index hVU, relIndex]
  -- If `β' = 0`, the proper divisor `V'.index * U.index` of `V.index` kills `β`, against
  -- `hβ_order`.
  have β'_ne : β' ≠ 0 := by
    intro hβ'_zero
    have h_kill : (V'.index * U.index) • β = 0 := by
      rw [mul_nsmul]
      exact index_smul_eq_zero_of_resH2 U (by rwa [map_nsmul])
    have h_pos : 0 < V'.index * U.index :=
      Nat.pos_of_ne_zero (mul_ne_zero index_ne_zero_of_finite index_ne_zero_of_finite)
    refine Nat.not_dvd_of_pos_of_lt h_pos ?_ (hβ_order _ h_kill)
    exact (lt_mul_of_one_lt_right h_pos hW_prime.one_lt).trans_eq index_eq.symm
  -- So on `U` the class `x - s`, which dies on `W`, is a multiple `j • β'`, and
  -- `s + j • V'.index • β` is the multiple of `β` sought.
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j • β' = (unitsModule Γ).resH2 U (x - s) :=
    mem_zmultiples_of_index_prime W (L := (of_finite U).isLocalGalois) hW_prime dies β'_ne hxs
  refine ⟨s + j • V'.index • β, by aesop, ?_⟩
  rw [← sub_sub, map_sub, ← hj, map_zsmul, map_nsmul, sub_self]

/-! ### The class attached to an element of `ℚ/ℤ` -/

/-- Let `Γ = Gal(Ω/k)` with `Ω` algebraically closed of characteristic 0, and let `A` be stable
under `Γ` with `A ∩ k` a discrete valuation ring with finite residue field (`IsLocalGalois Γ k A`).
Then there is an additive map `b : ℚ/ℤ → H²(Γ, Ωˣ)` satisfying `IsClassOfInvariant`. That is, `b` is
injective, and `b` sends `n • χ(φ)` to the cyclic class of `χ` and `w`, whenever `χ` is a continuous
unramified character `Γ → ℚ/ℤ`, `φ` is a Frobenius element, and `w ∈ Ωˣ` is invariant of normalised
order `n`. -/
lemma exists_isClassOfInvariant :
    ∃ b : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω)), IsClassOfInvariant Γ k A b := by
  -- The class of `r` is the cyclic class `(c r, π)`, where `π` is a uniformiser and `c r` is the
  -- unramified character with value `r` at the Frobenius element.
  obtain ⟨π, hπ⟩ : ∃ π : (unitsModule Γ).H0, ordRat k A π.val = 1 :=
    ⟨_, L.exists_isUniformiser.choose_spec.ordRat_eq_one L⟩
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ : Γ, IsFrob A (residueCard k A) φ := L.frobenius_spec.left
  choose c hc c_unique using existsUnique_unramified_char hφ₀
  -- If `(χ, w) = 0` then `w` is a norm from the fixed field of `χ`. For unramified `χ`, the order
  -- of a norm is a sum of `[Γ : ker χ]` equal integers.
  have index_dvd {χ : QZChar Γ} (hχ : inertiaGroup Γ A ≤ QZChar.ker χ) (w : (unitsModule Γ).H0)
      (n : ℤ) (hn : ordRat k A w.val = n) (h : cyclicClass _ χ w = 0) : ↑(ker χ).index ∣ n := by
    obtain ⟨y, hy⟩ := ((cyclicClass_spec χ).right w).mp h
    -- `y` is fixed by inertia, so its order is an integer.
    obtain ⟨j, hj⟩ : ∃ j : ℤ, ordRat k A y.val = j :=
      exists_ordRat_eq_intCast fun g hg ↦ y.property ⟨g, hχ hg⟩
    refine ⟨j, ?_⟩
    qify
    -- `erw`: `corestrictH0` unfolds to `DiscreteModule.sum`, a sum of maps only after unfolding.
    erw [← hn, ← hy, corestrictH0, LinearMap.sum_apply, map_sum,
        Finset.sum_eq_card_nsmul (b := ↑j)] <;>
      simp [index, Fintype.card_eq_nat_card, ← hj, eq_iff, ↓L.ordRat_eq_zero, decompGroup.val_smul,
        L.mem_decompGroup]
  -- `c` is additive by the uniqueness in `c_unique`.
  have c_add (r s : QZ) : c (r + s) = c r + c s := (c_unique _ _ (by simp_all)).symm
  refine ⟨((cyclicClass _).flip π).comp (.mk' c c_add),
    (injective_iff_map_eq_zero _).mpr fun r h ↦ ?_, fun χ hχ φ hφ w n hn ↦ ?_⟩
  · -- If `(c r, π) = 0`, the kernel of `c r` has index one, so `r = c r φ₀ = 0`.
    have h_index : (ker (c r)).index ∣ 1 := mod_cast index_dvd (hc r).left π 1 hπ h
    have h_frob : φ₀ ∈ ker (c r) := (index_eq_one.mp (Nat.dvd_one.mp h_index)).ge (mem_top φ₀)
    exact (hc r).right.symm.trans h_frob
  -- All classes `(χ, w)` are split by `ker χ`, and `(χ, π)` generates the split classes.
  have h_split (w : (unitsModule Γ).H0) :
      (unitsModule Γ).resH2 (ker χ) (cyclicClass _ χ w) = 0 := by
    obtain ⟨y, rfl⟩ := (ofBase_bijective Γ).surjective w
    exact ((cyclicClass_spec χ).left _).mpr ⟨y.toMul, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j • cyclicClass _ χ π = cyclicClass _ χ w :=
    mem_zmultiples_of_resH2_eq_zero ⟨_, isOpen_ker χ⟩ (h_split π)
      (fun n hn ↦ Int.ofNat_dvd.mp (index_dvd hχ (n • π) _ (by simp [hπ]) (by simpa using hn)))
      (h_split w)
  -- `j ≡ n` modulo the index, which kills `(χ, π)`.
  have h_ord_diff : ordRat k A (j • π - w).val = (j - n : ℤ) := by simp [hπ, hn]
  have h_class_diff : cyclicClass _ χ (j • π - w) = 0 := by simp [hj]
  obtain ⟨i, hi⟩ : ↑(ker χ).index ∣ j - n := index_dvd hχ (j • π - w) _ h_ord_diff h_class_diff
  have χ_eq : χ = c (χ.val φ) := c_unique _ χ
    ⟨hχ, (toHom χ).eq_iff.mpr (hχ _ (hφ.inv_mul_mem_inertiaGroup hφ₀))⟩
  simpa [← χ_eq, mul_zsmul', index_smul_eq_zero_of_resH2 ⟨_, isOpen_ker χ⟩ (h_split π),
    eq_add_of_sub_eq hi, add_zsmul] using hj.symm

/-- The chosen map `classOfInvariant` from `ℚ/ℤ` to `H²(Γ, Ωˣ)` is injective, and the cyclic class
of an unramified character `χ` and an invariant `w` of order `n` is
`n • classOfInvariant Γ k A (χ φ)` for a Frobenius `φ`.

This is the normalisation of the invariant map on the Brauer group of a local field in
characteristic 0, expressed through the inverse map and an arithmetic Frobenius. -/
lemma isClassOfInvariant_classOfInvariant : IsClassOfInvariant Γ k A (classOfInvariant Γ k A) :=
  Cohomology.isClassOfInvariant_classOfInvariant_of_exists Γ k A exists_isClassOfInvariant

variable {Γ' k' Ω' : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k'] [Field Ω'] [Algebra k' Ω']
  [MulSemiringAction Γ' Ω'] {A' : ValuationSubring Ω'} [L' : IsLocalGalois Γ' k' A']

/-- Let `k'` be a second local field, with Galois group `Γ'` acting on `Ω'` and valuation ring `A'`,
and let `j : Ω → Ω'` be a field map compatible with `φ : Γ' → Γ` (`hj`) with `A'` pulling back to
`A` (`hA`). Suppose the `Γ`-fixed unit `w` of `Ωˣ` has normalised order `1` over `k` (`hw_ord`),
`j w` has order `e` over `k'` (`he`, so `e` is the ramification index), and the residue field of
`k'` has `q ^ f` elements, where `q` is that of `k` (`hf`). Then the map `H²(Γ, Ωˣ) → H²(Γ', Ω'ˣ)`
induced by `φ` and `j` sends `classOfInvariant Γ k A r`, the class with invariant `r ∈ ℚ/ℤ`, to the
class with invariant `(e * f) • r`. -/
lemma pairMapH2_classOfInvariant_of_ordRat_eq (φ : Γ' →ₜ* Γ) (j : Ω →+* Ω') (hA : A'.comap j = A)
    (hj : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x) {e f : ℕ} {w : (unitsModule Γ).H0}
    (hw_ord : ordRat k A w = 1) (he : ordRat k' A' ((Units.map j).toAdditive w.val) = e)
    (hf : residueCard k' A' = residueCard k A ^ f) (r : QZ) :
    (pairMapH2 φ (Units.map j).toAdditive.toIntLinearMap) (classOfInvariant Γ k A r) =
      classOfInvariant Γ' k' A' ((e * f) • r) := by
  -- Write `r = χ σ` with `χ` unramified and `σ` a Frobenius, so the class is the cyclic class
  -- `(χ, w)`. Its image is the cyclic class of `χ ∘ φ` and `j w`; here `j w` has order `e`, and
  -- `χ ∘ φ` takes the value `f • r` on a Frobenius `τ` of `k'`.
  obtain ⟨σ, hσ⟩ : ∃ σ : Γ, IsFrob A (residueCard k A) σ := L.frobenius_spec.left
  obtain ⟨τ, hτ⟩ : ∃ τ : Γ', IsFrob A' (residueCard k' A') τ := L'.frobenius_spec.left
  obtain ⟨χ, χ_unr, rfl⟩ : ∃ χ : QZChar Γ, (∀ g ∈ inertiaGroup Γ A, χ.val g = 0) ∧ χ.val σ = r :=
    (existsUnique_unramified_char hσ r).exists
  subst hA
  let χ' : QZChar Γ' := comap φ χ
  -- The image of `w` in `Ω'ˣ` is fixed by `Γ'`, as `w` is fixed by `Γ` and `j` is compatible.
  let w' : (unitsModule Γ').H0 := ⟨(Units.map (j : Ω →* Ω')).toAdditive w.val, fun g ↦ by
    have hw : unitsRep (φ g) w.val = w.val := w.property (φ g)
    ext
    simpa [← hj] using congrArg (fun u : DiscreteUnits Ω ↦ j u.toMul.val) hw⟩
  have χ'_unr : ∀ g ∈ inertiaGroup Γ' A', χ'.val g = 0 := fun g hg ↦ χ_unr _ (hg.map hj)
  -- `φ τ` and `σ ^ f` are both Frobenius elements for `residueCard k A ^ f`, so they differ by
  -- inertia.
  have inertia : (σ ^ f)⁻¹ * φ τ ∈ inertiaGroup Γ (A'.comap j) :=
    (hσ.pow f).inv_mul_mem_inertiaGroup (by simpa only [hf] using hτ.map hj)
  have χ'_frob : χ'.val τ = f • χ.val σ :=
    ((toHom χ).eq_iff.mpr (χ_unr _ inertia)).trans (map_pow (toHom χ) σ f)
  have h_cyc : cyclicClass unitsRep χ w = (1 : ℤ) • classOfInvariant Γ k (A'.comap j) (χ.val σ) :=
    isClassOfInvariant_classOfInvariant.right χ χ_unr σ hσ w 1 hw_ord
  have h_cyc' : cyclicClass unitsRep χ' w' = (e : ℤ) • classOfInvariant Γ' k' A' (χ'.val τ) :=
    isClassOfInvariant_classOfInvariant.right χ' χ'_unr τ hτ w' e he
  -- The cocycles of both classes take the values `n • w` and `n • j w` with the same integers.
  have h_map : (pairMapH2 φ (Units.map j).toAdditive.toIntLinearMap) (cyclicClass unitsRep χ w) =
      cyclicClass unitsRep χ' w' :=
    congrArg (Quotient.mk _) (Subtype.ext (funext fun _ ↦ map_zsmul _ _ _))
  rwa [h_cyc, h_cyc', one_zsmul, χ'_frob, natCast_zsmul, ← map_nsmul, ← mul_smul] at h_map

/-- For two local Galois data `Γ, k, A` and `Γ', k', A'`, let `φ : Γ' →ₜ* Γ` be continuous and
`j : Ω →+* Ω'` a ring map with `A'.comap j = A` and `j (φ g • x) = g • j x`. Suppose a `Γ`-invariant
unit `w` of `Ω` has normalised order `1` on `k`, its image under `j` has normalised order `e` on
`k'`, and `residueCard k' A' = residueCard k A ^ f`; then the map `H²(Γ, Ωˣ) → H²(Γ', Ω'ˣ)` induced
by `φ` and `j` sends the class of invariant `r` to the class of invariant `(e * f) • r`. This is the
form of `pairMapH2_classOfInvariant_of_ordRat_eq` with the two conditions on the orders of `w` in
one hypothesis `he`. -/
lemma pairMapH2_classOfInvariant {Γ' k' Ω' : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k']
    [Field Ω'] [Algebra k' Ω'] [MulSemiringAction Γ' Ω'] {A' : ValuationSubring Ω'}
    [L' : IsLocalGalois Γ' k' A'] (φ : Γ' →ₜ* Γ) (j : Ω →+* Ω') (hA : A'.comap j = A)
    (hj : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x) {e f : ℕ} {w : (unitsModule Γ).H0}
    (he : ordRat k A w = 1 ∧ ordRat k' A' ((Units.map j).toAdditive w.val) = e)
    (hf : residueCard k' A' = residueCard k A ^ f) (r : QZ) :
    (pairMapH2 φ (Units.map j).toAdditive.toIntLinearMap) (classOfInvariant Γ k A r) =
      classOfInvariant Γ' k' A' ((e * f) • r) :=
  pairMapH2_classOfInvariant_of_ordRat_eq φ j hA hj he.left he.right hf r

/-- Restriction to an open subgroup `V`, the Galois group of `Ω` over the fixed field
`fixedFieldOf V`, sends the class of `r` to the class of `[Γ : V] • r`.

Part of the functoriality of the local invariant: in characteristic 0, restriction to an open
subgroup multiplies the invariant by the degree, expressed through the inverse map ℚ/ℤ → H². -/
lemma _root_.GRHReadable.New.Cohomology.resH2_classOfInvariant {r : QZ} :
    (unitsModule Γ).resH2 V (classOfInvariant Γ k A r) =
      classOfInvariant V.toSubgroup (fixedFieldOf V.toSubgroup) A (V.index • r) := by
  -- The degree `[Γ : V]` is `e * f`, so this is `pairMapH2_classOfInvariant_of_ordRat_eq` for the
  -- inclusion of `V`, with a uniformiser `π` of `k` as the invariant of order `1`.
  obtain ⟨e, f, h_ram, -⟩ := (of_finite V).exists_isRamificationData
  obtain ⟨π, hπ_unif⟩ : ∃ π : kˣ, IsUniformiser A π.val := L.exists_isUniformiser
  have hπ : ordRat k A (ofBase Γ Ω (Additive.ofMul π)) = 1 := hπ_unif.ordRat_eq_one L
  have hπ_V : ordRat (fixedFieldOf (V : Subgroup Γ)) A
      ((Units.map (RingHom.id Ω)).toAdditive (ofBase Γ Ω (Additive.ofMul π)).val) = e := by
    simp [h_ram.ordRat_eq, hπ]
  rw [← h_ram.mul_eq]
  exact pairMapH2_classOfInvariant_of_ordRat_eq (L' := (of_finite V).isLocalGalois) _ (.id Ω) rfl
    (fun _ _ ↦ rfl) hπ hπ_V h_ram.residueCard_eq r

lemma resH2_classOfInvariant_eq_zero {r : QZ} (h_kill : V.index • r = 0) :
    (unitsModule Γ).resH2 V (classOfInvariant Γ k A r) = 0 := by
  rw [resH2_classOfInvariant V, h_kill]
  exact map_zero _

/-! ### The invariant -/

/-- For a henselian local field `k` of characteristic `0` with absolute Galois group `Γ`, the map
`New.Cohomology.classOfInvariant` from `ℚ/ℤ` to `H²(Γ, Ωˣ)` is bijective. So the Brauer group of `k`
is `ℚ/ℤ`.

This is the invariant isomorphism, stated for the inverse map ℚ/ℤ → H²(Γ, Ωˣ) and for `k` henselian
and discretely valued with finite residue field, complete or not. -/
lemma classOfInvariant_bijective : Bijective (classOfInvariant Γ k A) := by
  -- Injectivity is part of `isClassOfInvariant_classOfInvariant`. For surjectivity, a cocycle `x`
  -- is split by an open normal subgroup `W`, and the class of `1 / [Γ : W]` generates the classes
  -- split by `W`.
  refine ⟨isClassOfInvariant_classOfInvariant.left, Quot.ind fun ⟨x, x_cont, x_cocycle⟩ ↦ ?_⟩
  obtain ⟨W, hW⟩ : ∃ W : OpenNormalSubgroup Γ, ∀ h ∈ W, ∀ g : Γ, x (g, h) = x (g, 1) :=
    exists_openNormalSubgroup_apply_eq (x_cont.comp continuous_swap)
  have hW_index : NeZero W.index := ⟨index_ne_zero_of_finite⟩
  let r : QZ := ofZMod W.index 1
  have r_split : (unitsModule Γ).resH2 W.toOpenSubgroup (classOfInvariant Γ k A r) = 0 :=
    resH2_classOfInvariant_eq_zero _ (by simp [r, ← map_nsmul, ZMod.natCast_self])
  -- `classOfInvariant` is injective, and `n • r` is the image of `n` in `ZMod W.index`.
  have r_order (n : ℕ) (h : n • classOfInvariant Γ k A r = 0) : W.index ∣ n := by
    rw [← map_nsmul, map_eq_zero_iff _ isClassOfInvariant_classOfInvariant.left] at h
    simpa [r, ← map_nsmul, map_eq_zero_iff, ZMod.natCast_eq_zero_iff] using h
  -- On `W`, `x (g, h) = x (g, 1) = g • x (1, 1)` is the coboundary of the constant `x (1, 1)`.
  have x_g_one (g : Γ) : x (g, 1) = unitsRep g (x (1, 1)) - x (1, 1) + x (1, 1) := by
    simpa using x_cocycle g 1 1
  have x_split : (unitsModule Γ).resH2 W.toOpenSubgroup ⟦⟨x, x_cont, x_cocycle⟩⟧ = 0 :=
    (Submodule.ker_mkQ _).ge ⟨fun _ ↦ x (1, 1), continuous_const, fun g h ↦
      (hW h h.property g).trans (x_g_one g)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n • classOfInvariant Γ k A r = ⟦⟨x, x_cont, x_cocycle⟩⟧ :=
    mem_zmultiples_of_resH2_eq_zero W.toOpenSubgroup r_split r_order x_split
  exact ⟨n • r, (map_zsmul _ n r).trans hn⟩

/-- Restriction to the open subgroup `V` (a finite extension of `k`) is onto on the classes of
`ℚ/ℤ`: every class `y` in `H²(V, Ωˣ)` is the restriction of the class of some `r`. -/
lemma exists_resH2_classOfInvariant_eq (y : ((unitsModule Γ).restrictTo V).H2) :
    ∃ r : QZ, (unitsModule Γ).resH2 V (classOfInvariant Γ k A r) = y := by
  -- `y` has an invariant `s` over the fixed field of `V`; divide `s` by the index in `ℚ/ℤ`.
  obtain ⟨s, rfl⟩ : ∃ s : QZ, classOfInvariant V.toSubgroup (fixedFieldOf V.toSubgroup) A s = y :=
    (of_finite V).isLocalGalois.classOfInvariant_bijective.surjective y
  obtain ⟨r, rfl⟩ : ∃ r : QZ, V.index • r = s :=
    DivisibleBy.surjective_smul _ ℤ (Int.natCast_ne_zero.mpr index_ne_zero_of_finite) s
  exact ⟨r, resH2_classOfInvariant V⟩

end New.IsLocalGalois
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.DualityInequality
attribute [-instance] _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isLocalGalois_padic
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.IsLocalGalois end GRHReadable.New.IsLocalGalois
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The inequality of local Tate duality for orthogonal groups of cocycles

Throughout, `k` is a local field with absolute Galois group `Γ` (`New.IsLocalGalois`) and `l` is a
prime. The inequality of local duality is proved as a count of cocycles, for a finite discrete
module `M` and its dual `Hom(M, Ωˣ)`.

* `New.card_mul_card_le_of_le_pairingAnnihilator`: for `M` killed by a power of `l`, orthogonal
  groups of cocycles in `Hom(M, Ωˣ)` and `M` have `#X · #W ≤ #M ^ (2 + d)`, where `O` is the
  valuation ring of `k` and `#(O / l) = l ^ d`, if `Γ` acts by elements of `l`-power order.
* `New.DiscreteModule.HoldsCorestrictions.pairingAnnihilator_le`: annihilators descend from an open
  subgroup whose index is invertible on the module.
* `New.DiscreteModule.local_duality_card_dvd`: for an open subgroup `U` of index prime to `#M`, a
  largest orthogonal pair of cocycle groups over `U` bounds `#L^⊥ · #L` for cocycle groups `L` over
  `Γ`.

`New.Z1` is the group of continuous cocycles (not classes), `New.unitsModule` is `Ωˣ` written
additively, `unitsRep` is the action of `Γ` on this `Ωˣ` (so `H2 unitsRep` is `H²(Γ, Ωˣ)`),
`New.DiscreteModule.evalCup` is the cup product `Z¹(Hom(M, Ωˣ)) × Z¹(M) → H²(Ωˣ)`, and
`New.pairingAnnihilator b L` is the annihilator of `L` in the right-hand group of the pairing `b`.

Notions from other files:
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.DiscreteModule.cartierDual`: For finite M, the discrete Γ-module Hom(M, Ω^×) of additive maps
  to `New.unitsModule`, with (gf)(m) = g f(g⁻¹m).

## Relation to the literature

Known; see `Lib.ClassField.LocalDuality.CrystallineDuality` for sources.
-/

namespace New

open _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.Cohomology _root_.DFunLike _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.QZChar _root_.NeZero _root_.GRHReadable.New.QZ _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.New.IsLocalGalois _root_.GRHReadable.Nat _root_.Nat _root_.Function

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [J : IsLocalGalois Γ k A]
  {l r : ℕ} [Fact l.Prime] {R S : Type} [CommRing R] [CommRing S]
  {M : DiscreteModule R Γ} {N : DiscreteModule S Γ}

/-- Over a local field `k`, a continuous character `χ : Γ → ℚ/ℤ` whose cyclic class `δχ ∪ w` in
`H²(Γ, Ωˣ)` vanishes for every `w` in `kˣ` is zero. -/
lemma Cohomology.char_eq_zero_of_cyclicClass_eq_zero {χ : QZChar Γ}
    (h : ∀ w : Additive kˣ, cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω w) = 0) (g : Γ) :
    χ.val g = 0 := by
  -- The class with invariant `χ g` dies over the fixed field of `ker χ`, since restriction
  -- multiplies the invariant by the index. So it is a symbol `(χ, w)`, hence zero.
  have h_index : (ker χ).index • χ.val g = 0 :=
    congrArg Multiplicative.toAdd
      (by simpa using (ker χ).pow_index_mem g : toHom χ g ^ (ker χ).index = 1)
  obtain ⟨w, hw⟩ : ∃ w : kˣ, classOfInvariant Γ k A (χ.val g) = cyclicClass _ χ
    (ofBase Γ Ω (.ofMul w)) :=
    ((cyclicClass_spec χ).1 _).mp (resH2_classOfInvariant_eq_zero _ h_index)
  -- `classOfInvariant` is injective
  exact (map_eq_zero_iff _ isClassOfInvariant_classOfInvariant.left).mp (hw.trans (h _))

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCompletion
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUOfNatMatrix _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.frobEnd_algebraMap _root_.GRHReadable.New.Period.frobEnd_tau _root_.GRHReadable.New.Period.frobEnd_teichmuller _root_.GRHReadable.New.Period.smul_frobEnd _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition groups of places above p as Galois groups of local fields in ℚ̄_p

Let `Ω` be an algebraic closure of a number field `K` and `Γ` its Galois group. A place of `Ω` is a
valuation subring `A` of `Ω` (the type `ClosurePlace`), and `New.IsPlaceOver A v` says that it lies
over the prime `v` of `K`.

`New.decompGroup Γ A` is the stabiliser of `A`, `New.Gp p` is `Gal(ℚ̄_p/ℚ_p)`, and `New.intQpBar p`
is the valuation ring of `ℚ̄_p`. Every place above `p` is induced by an embedding `Ω → ℚ̄_p`, and
the decomposition group then embeds as an open subgroup of `New.Gp p`, acting as the Galois group
over the completion at `v`.

## Main definitions and results

* `New.Period.isLocalGalois_of_isOpenEmbedding`: let `j` be an open embedding of a group in
  `Gal(ℚ̄_p/ℚ_p)`. Then the group is the absolute Galois group of the subfield of `ℚ̄_p` fixed by
  the image of `j`.
* `New.exists_comap_intQpBar_eq`: every place of an algebraic closure of `ℚ` above `p` is induced by
  an embedding in `ℚ̄_p`.
* `New.IsCompletionEmb`: the decomposition group of `A` acts on `ℚ̄_p` as the Galois group over the
  completion at `v`, compatibly with an embedding `j : Ω → ℚ̄_p` that induces `A`.
* `New.IsPlaceOver.exists_isCompletionEmb`: such data exist for every place `A` of `Ω` over `v`.
* `New.IsPlaceOver.isLocalGalois_and_residueCard_eq_and_isUniformiser`: the fixed field is local
  (`New.IsLocalGalois`), with the same residue order, and uniformisers of `K` remain uniformisers.
* `New.IsPlaceOver.ramification_in_tower`: ramification index and residue degree in a finite
  extension of `K`.

Notions from other files:
* `New.IsLocalGalois Γ K A`: `Γ` acts as the profinite Galois group of the algebraically closed
  field `Ω` over `K` and stabilises the valuation ring `A`, and `A ∩ K` (`New.valRingBelow`) is a
  discrete valuation ring with finite residue field.
* `New.PadicField F p`: a normed field `F` that is a normed algebra over `ℚ_p`, not necessarily
  complete.
* `New.residueCard K A`: the number of elements of the residue field of the valuation ring of `K`
  induced by `A` (zero if infinite).
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.ordRat K A`: the order normalised on `K`: a chosen additive f : Ω^× → ℚ with n f(x) = a
  exactly when x^n and π^a have equal valuation, for uniformisers π of `K`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

namespace New

/-!
## Decomposition groups above p as open subgroups of the Galois group of ℚ_p
-/

/-!
## Places of number fields from p-adic embeddings

`New.placeOfEmb σ` is the prime induced by an embedding `σ`, and `New.LocField v` is the completion
at `v`.
-/

section CompletionEmbedding

open _root_.Valued _root_.Valuation _root_.GRHReadable.New.Cohomology _root_.MulSemiringAction _root_.Fact

variable {K : Type*} [Field K] [EmbeddedNumberField K] (v : FinPlace K)
  (p : ℕ) [f : Fact (Nat.Prime p)]
  (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

-- The instance binders `f` and `a` are named so that they can be passed to `IsCompletionEmb`.
variable (A : ClosurePlace) [a : Algebra (LocField v) (PadicAlgCl p)] (j : Ω →+* PadicAlgCl p)

variable {v p A}

open _root_.Pointwise in
/-- For `Ω` an algebraic closure of `ℚ`, every valuation subring `A` of `Ω` in which `p` has
valuation below `1` (`A p` is the valuation of `p` at `A`) is the preimage of the integers of
`ℚ̄_p` under some embedding `Ω → ℚ̄_p`. -/
lemma exists_comap_intQpBar_eq (h_val_lt_one : A p < 1) :
    ∃ e : Ω →+* PadicAlgCl p, (intQpBar p).comap e = A := by
  -- `A` and the place induced by any embedding `ι` both lie over the prime of `ℚ` above `p`, so
  -- they are conjugate under `Gal(Ω/ℚ)`, and a twist of `ι` induces `A`.
  obtain ⟨v, -, -, h_over : ∀ B : ClosurePlace, B.valuation p < 1 → IsPlaceOver B v⟩ :=
    exists_rat_place_of_prime (out : p.Prime)
  let ι : Ω →+* PadicAlgCl p := Classical.ofNonempty
  obtain ⟨g, hg⟩ : ∃ g : Gal(Ω/ℚ), g • (intQpBar p).comap ι = A :=
    (h_over _ (valuation_comap_intQpBar_lt_one ι)).exists_smul Gal(Ω/ℚ) (h_over A h_val_lt_one)
  exact ⟨ι.comp (toRingHom Gal(Ω/ℚ) Ω g⁻¹), smul_eq_comap.symm.trans hg⟩

/-- Let `Ω` be `New.Ω`, the algebraic closure of `ℚ`, let `Γ` be the Galois group of `Ω` over the
number field `K`, and let `A` be a place of `Ω`. Suppose the completion `LocField v` embeds
continuously in `ℚ̄_p` (the algebra instance `a`), and the integers of `ℚ̄_p` pull back to
`LocInt v`. Suppose also that `j : Ω → ℚ̄_p` agrees with this embedding on `K` and induces `A`
(together: `IsPadicAt`). Then the decomposition group of `A` acts on `ℚ̄_p`, compatibly with `j`,
as the Galois group of `ℚ̄_p` over `LocField v` (`IsCompletionEmb`). -/
lemma nonempty_isCompletionEmb_of_isPadicAt (h_at : IsPadicAt v p A j) :
    Nonempty (IsCompletionEmb v p Γ A j) := by
  -- The decomposition group acts through the open embedding `J` into the Galois group of `ℚ_p`. Its
  -- fixed field is local (`Period.isLocalGalois_of_isOpenEmbedding`); it remains to identify it
  -- with `LocField v`.
  have h_smul_cont : ContinuousSMul (LocField v) (PadicAlgCl p) :=
    continuousSMul_of_algebraMap _ _ h_at.continuous
  obtain ⟨J, ⟨-, hJ_equivariant : ∀ (g : decompGroup Γ A) (x : Ω), J g (j x) = j ((g : Γ) • x)⟩,
      hJ_open, hJ_range⟩ := exists_inducesPlace K Γ h_at.comap_eq
  let action : MulSemiringAction (decompGroup Γ A) (PadicAlgCl p) := compHom (PadicAlgCl p) J
  -- The image `C` of `LocField v` is a line over `LocField v`, so it is closed; a closed subfield
  -- contains `ℚ_p` (`padic_mem_topologicalClosure`).
  have h_image_closed :
      IsClosed (SetLike.coe (Algebra.linearMap (LocField v) (PadicAlgCl p)).range) :=
    Submodule.closed_of_finiteDimensional _
  have h_padic_mem (x : ℚ_[p]) :
      algebraMap ℚ_[p] (PadicAlgCl p) x ∈ (algebraMap (LocField v) (PadicAlgCl p)).fieldRange :=
    h_image_closed.closure_subset
      (padic_mem_topologicalClosure (algebraMap (LocField v) (PadicAlgCl p)).fieldRange x)
  let C : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    (algebraMap (LocField v) (PadicAlgCl p)).fieldRange.toIntermediateField h_padic_mem
  -- `PadicAlgCl p` is Galois over `ℚ_p`, so over the intermediate field `C`, a copy of
  -- `LocField v`.
  have h_galois : IsGalois (LocField v) (PadicAlgCl p) :=
    isGalois_iff_isGalois_bot.mp (.tower_top_intermediateField C)
  -- The group fixes `K`, which is dense in `LocField v`.
  have h_smul_algebraMap (g : decompGroup Γ A) (y : LocField v) :
      g • algebraMap (LocField v) (PadicAlgCl p) y = algebraMap (LocField v) (PadicAlgCl p) y := by
    refine (v.denseRange_algebraMap K).induction_on y
      (isClosed_eq (h_at.continuous.const_smul (J g)) h_at.continuous) fun x ↦ ?_
    -- On `K` the map to `ℚ̄_p` is `j`, and `J g` moves `j x` as `g` moves `x`, which it fixes.
    show J g (algebraMap (LocField v) (PadicAlgCl p) (algebraMap K (LocField v) x)) = _
    simp [← h_at.map_algebraMap, hJ_equivariant]
  -- An automorphism fixing `C` fixes `K`, so it comes from the group; thus invariants lie in `C`.
  have h_invariant_mem (x : PadicAlgCl p) (hx : ∀ g : decompGroup Γ A, g • x = x) : x ∈ C := by
    refine (fixedFieldOf_fixingSubgroup (Γ := Gp p) C).le fun ⟨g, hg⟩ ↦ ?_
    have hg_fixes_K (y : K) : g (j (algebraMap K Ω y)) = j (algebraMap K Ω y) := by
      rw [h_at.map_algebraMap y]
      exact hg ⟨_, algebraMap K (LocField v) y, rfl⟩
    obtain ⟨g', rfl⟩ := MonoidHom.mem_range.mp ((hJ_range g).mpr hg_fixes_K)
    exact hx g'
  exact ⟨{ action, h_at, h_galois, Period.isLocalGalois_of_isOpenEmbedding hJ_open with
    commutes := ⟨fun g y z ↦ by simp [Algebra.smul_def, h_smul_algebraMap]⟩
    isInvariant := ⟨h_invariant_mem⟩
    isDiscreteValuationRing := by
      rw [h_at.valRingBelow_eq]
      infer_instance
    finite_residue := by
      rw [h_at.valRingBelow_eq]
      infer_instance
    equivariant g x := (hJ_equivariant g x).symm }⟩

/-- If the embedding of `LocField v` in `ℚ̄_p` and `j` fit together as in `IsPadicAt`, then the
residue field of `LocField v` for the integers of `ℚ̄_p` has `v.q` elements, the norm of `v`. -/
lemma IsPadicAt.residueCard_eq (h_at : IsPadicAt v p A j) :
    residueCard (LocField v) (intQpBar p) = v.q := by
  -- `rw!`: the ring also sits in the instance arguments, where plain `rw` cannot rewrite it.
  rw! [New.residueCard, h_at.valRingBelow_eq]
  exact card_ResField v

/-- Suppose the embedding of `LocField v` in `ℚ̄_p` and `j` fit together as in `IsPadicAt`. Then an
element of the completion at `v` is a uniformiser for the integers of `ℚ̄_p` exactly when its
`v`-adic valuation (written multiplicatively) is `exp (-1)`. -/
lemma IsPadicAt.isUniformiser_iff {π : LocField v} (h_at : IsPadicAt v p A j) :
    IsUniformiser (intQpBar p) π ↔ Valued.v π = WithZero.exp (-1) :=
  isUniformiser_iff_of_isEquiv ((isEquiv_iff_valuationSubring _ _).mpr h_at.valRingBelow_eq)
    ⟨(uniformizer v).val, v_uniformizer v⟩

/-- If the place `A` of `Ω` lies over the prime `v` of `K`, then for some prime `p` there are
embeddings of `K_v = LocField v` and of `Ω` in `ℚ̄_p`, the second inducing `A`, that make the
decomposition group of `A` the absolute Galois group of `K_v` (`IsCompletionEmb`). -/
lemma IsPlaceOver.exists_isCompletionEmb (h_over : IsPlaceOver A v) :
    ∃ (p : ℕ) (hp_prime : Fact (Nat.Prime p)) (h_algebra : Algebra (LocField v) (PadicAlgCl p))
        (j : Ω →+* PadicAlgCl p),
      Nonempty (IsCompletionEmb (f := hp_prime) (a := h_algebra) v p Γ A j) := by
  -- `v` lies over a prime `p`, so `A` is induced by an embedding `j` of `Ω` in `ℚ̄_p`, and `v` by
  -- the restriction of `j` to `K`.
  obtain ⟨p, -, -, hp_mem : (p : NumberField.RingOfIntegers K) ∈ v.asIdeal, hp : p.Prime, -⟩ :=
    v.asIdeal.exists_prime_and_absNorm_eq_pow
  have hp_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ : ∃ j : Ω →+* PadicAlgCl p, (intQpBar p).comap j = A :=
    exists_comap_intQpBar_eq (h_over.valuation_natCast_lt_one_iff.mpr hp_mem)
  obtain rfl : placeOfEmb (j.comp (algebraMap K Ω)) = v := (isPlaceOver_placeOfEmb j).unique h_over
  -- That restriction extends to a continuous `φ` on the completion inducing its valuation.
  obtain ⟨φ, hφ_cont,
      hφ_ext : ∀ x : K,
        φ (algebraMap K (LocField (placeOfEmb (j.comp (algebraMap K Ω)))) x) = j (algebraMap K Ω x),
      -, hφ_val⟩ := exists_placeOfEmb_extension (j.comp (algebraMap K Ω))
  algebraize [φ]
  -- Both rings consist of the elements of valuation at most `1`, for equivalent valuations.
  have h_ring : valRingBelow (LocField (placeOfEmb (j.comp (algebraMap K Ω)))) (intQpBar p) =
      LocInt (placeOfEmb (j.comp (algebraMap K Ω))) := by
    ext x
    simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      RingHom.algebraMap_toAlgebra] using hφ_val x 1
  have h_at : IsPadicAt (placeOfEmb (j.comp (algebraMap K Ω))) p ((intQpBar p).comap j) j :=
    ⟨hφ_cont, h_ring, rfl, fun x ↦ (hφ_ext x).symm⟩
  exact ⟨p, hp_fact, φ.toAlgebra, j, nonempty_isCompletionEmb_of_isPadicAt Γ j h_at⟩

end CompletionEmbedding

/-!
## The decomposition group as a local Galois group; orders and towers

For a map `x : G → M` with `x(gk) = x(g) + a(g)x(k)`, the zero set of `x` is a subgroup when `a` is
a monoid homomorphism (`New.cocycleKer`).

For a place `A` of `Ω` over the prime `v` of `K`, the field fixed by `decompGroup Γ A` is a local
field with the residue field of `v`.
-/

section DecompositionLocal

/-! ### Maps with the cocycle relation -/

variable {G : Type*} {R : Type*} {M : Type*} [Group G] [AddCommGroup M] {a : G → R} {x : G → M}

variable [Ring R] [Module R M]

namespace IsPlaceOver

open _root_.NumberField _root_.Pointwise _root_.Rat _root_.Units _root_.NumberField.Units _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.WithZero _root_.GRHReadable.New.Cohomology _root_.IsLocalRing _root_.RingHom _root_.Valuation

variable (Γ : Type*)
  {K : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} {v : FinPlace K}

/-! ### The decomposition field -/

/-- Let the place A of Ω lie over the prime v of K (an integer of K is in the maximal ideal of A
exactly when it lies in v), and let F be the field fixed by the decomposition group of A, its
stabiliser in Γ. Then F is a henselian local field for A (`IsLocalGalois`), whose residue field has
`v.q` elements, the norm of v, and uniformisers of K (`IsUniformiser A`: uniformisers of the
valuation ring `A ∩ K`) stay uniformisers of `A ∩ F`. -/
lemma isLocalGalois_and_residueCard_eq_and_isUniformiser (h : IsPlaceOver A v) :
    IsLocalGalois (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A ∧
    residueCard (fixedFieldOf (decompGroup Γ A)) A = v.q ∧
    ∀ {π : Kˣ}, IsUniformiser A π.val →
      IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).toMonoidHom).val := by
  -- Embed `Ω` in `ℚ̄_p` by an equivariant `j` inducing `A`, such that the decomposition group acts
  -- on `ℚ̄_p` as its Galois group over the completion `LocField v` (`IsCompletionEmb`). The fixed
  -- field `F` then maps into `LocField v`, and everything is read off from the valuation of
  -- `LocField v`.
  obtain ⟨p, hp_prime, h_algebra, j, ⟨hj⟩⟩ := h.exists_isCompletionEmb Γ
  let F : IntermediateField K Ω := fixedFieldOf (decompGroup Γ A)
  -- `j` sends `F` to the elements fixed by `decompGroup Γ A`, which form a copy of `LocField v`.
  have h_fixed (x : Ω) (hx : x ∈ F) :
      j x ∈ FixedPoints.subsemiring (PadicAlgCl p) (decompGroup Γ A) :=
    fun g ↦ by simp [← hj.equivariant, hx g]
  let φ : F →+* LocField v := comp hj.ringEquivFixedPoints.symm.toRingHom (j.restrict F _ h_fixed)
  have hφ (x : K) : φ (algebraMap K F x) = algebraMap K (LocField v) x := by
    -- In `ℚ̄_p` both sides are `j x`.
    have h_image :
        algebraMap (LocField v) (PadicAlgCl p) (φ (algebraMap K F x)) = j (algebraMap K Ω x) := by
      aesop
    exact RingHom.injective _ (h_image.trans (hj.map_algebraMap x))
  have h_val (x : K) : Valued.v.comap φ (algebraMap K F x) = v.valuation K x := by
    rw [comap_apply, hφ, v_algebraMap_eq_valuation]
  -- The valuation ring `A ∩ F` is the preimage of `LocInt v` under `φ`.
  have h_ring : valRingBelow F A = (Valued.v.comap φ).valuationSubring := by
    ext x
    have h_mem : φ x ∈ valRingBelow (LocField v) (intQpBar p) ↔ φ x ∈ LocInt v := by
      rw [hj.valRingBelow_eq]
    simpa [← hj.comap_eq, φ, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
      using h_mem
  -- The residue fields agree, since integers of `K` already give every residue of `LocInt v`.
  let ψ : valRingBelow F A →+* ResField v := comp (residue _) (φ.restrict _ _ h_ring.le)
  have hψ : Function.Surjective ψ := by
    -- Every residue of `LocInt v` is that of an integer `x` of `K`, and `x` lies in `A ∩ F`.
    refine (algebraMap_ResField_surjective v).forall.mpr fun x ↦
      ⟨⟨algebraMap K F x, algebraMap_ringOfIntegers_mem _ x⟩, ?_⟩
    exact congrArg (residue (LocInt v)) (Subtype.ext (hφ x))
  have res_equiv : (valRingBelow F A ⧸ maximalIdeal (valRingBelow F A)) ≃ ResField v := by
    rw [← ker_eq_maximalIdeal ψ hψ]
    exact (quotientKerEquivOfSurjective hψ).toEquiv
  -- A uniformiser `π₀` at `v` makes the valuation of `F` nontrivial; hence `A ∩ F` is discrete.
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
  have h_nontrivial : (Valued.v.comap φ).IsNontrivial := ⟨algebraMap K F π₀, by simp [h_val, hπ₀]⟩
  have h_local : IsLocalGalois (decompGroup Γ A) F A :=
    { mem_decompGroup := fun g ↦ g.property
      isDiscreteValuationRing := by
        rw [h_ring]
        infer_instance
      finite_residue := .of_equiv _ res_equiv.symm }
  have h_card : residueCard F A = v.q := (Nat.card_congr res_equiv).trans (card_ResField v)
  refine ⟨h_local, h_card, fun {π} hπ ↦ ?_⟩
  -- In `K` and in `F` alike, a uniformiser is an element of `v`-adic valuation `exp (-1)`.
  have hπ_val : Valued.v.comap φ (algebraMap K F π) = exp (-1) :=
    (h_val π).trans (h.isUniformiser_iff.mp hπ)
  have h_equiv : (A.valuation.comap (algebraMap F Ω)).IsEquiv (Valued.v.comap φ) :=
    (isEquiv_iff_valuationSubring _ _).mpr h_ring
  exact (isUniformiser_iff_of_isEquiv h_equiv ⟨_, hπ_val⟩).mpr hπ_val

/-- If A lies over v, the decomposition group of A is the Galois group of Ω over its fixed field F,
and F is a henselian local field for A: A ∩ F is a discrete valuation ring with finite residue
field. -/
lemma isLocalGalois_decompGroup (h : IsPlaceOver A v) :
    IsLocalGalois (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A := by
  exact (h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ).left

/-- If A lies over v, an element of K that is a uniformiser for A is still a uniformiser in the
field fixed by the decomposition group of A. -/
lemma isUniformiser_map_fixedFieldOf_decompGroup (h : IsPlaceOver A v) {π : Kˣ}
    (hπ : IsUniformiser A π.val) :
    IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).toMonoidHom).val := by
  obtain ⟨-, -, h_unif⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ
  exact h_unif hπ

/-- If A lies over v, some π in Kˣ has v-adic valuation `exp (-1)` and is a uniformiser for A in
the field fixed by the decomposition group of A. -/
lemma exists_uniformiser (h : IsPlaceOver A v) :
    ∃ π : Kˣ,
      v.valuation K π = exp (-1) ∧
      IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).toMonoidHom).val := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ_ne : π ≠ 0 := by grind [exp_pos]
  exact ⟨mk0 π hπ_ne, hπ,
    h.isUniformiser_map_fixedFieldOf_decompGroup Γ (h.isUniformiser_iff.mpr hπ)⟩

/-! ### The normalised order -/

/-! ### Towers and generation of the decomposition group -/

end IsPlaceOver

end DecompositionLocal

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.IsProGalois end GRHReadable.New.IsProGalois
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

namespace New

variable (Γ K : Type) [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K]

variable {K} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-- The local Artin map `K_v^× → Γ^ab` at the finite place `v` of `K`: the local Artin map
`New.localArtin` to the abelianised decomposition group of `New.placeOver v`, the chosen place of
`Ω` above `v`, followed by the map that the inclusion of that group in `Γ` induces. -/
def artinAt (v : FinPlace K) :
    (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)ˣ →*
      Γ ⧸ (commutator Γ).topologicalClosure :=
  -- The inclusion of the decomposition group maps the closure of its commutator subgroup into
  -- that of `Γ`, so it passes to the abelianisations.
  (QuotientGroup.map _ (commutator Γ).topologicalClosure (decompGroup Γ (placeOver v)).subtype
      (Set.MapsTo.closure (fun g hg ↦
        map_derivedSeries_le_derivedSeries (decompGroup Γ (placeOver v)).subtype 1 ⟨g, hg, rfl⟩)
        (by fun_prop))).comp (localArtin Γ (placeOver v) v)

/-- The global Artin map from the finite ideles to the topological abelianisation of `Γ`: a
homomorphism `f`, chosen by `Classical.epsilon`, such that for every continuous character `χ` of `Γ`
the value of `χ` at `f a` is the product over the finite places `v` of its values at the local Artin
symbols of the components of `a`. This file does not prove that such an `f` exists; when one
does, `New.abelianLift_artinMap_eq_finprod_of_exists` gives that formula for `New.artinMap`. -/
def artinMap : (𝔸f K)ˣ →* TopologicalAbelianization Γ :=
  Classical.epsilon fun f : (𝔸f K)ˣ →* TopologicalAbelianization Γ ↦
    ∀ (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ),
      QZChar.abelianLift χ (f a) =
        ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a))

/-- If some homomorphism from the finite ideles of `K` to the topological abelianisation of `Γ`
takes, on every character `χ` of `Γ`, the product over the finite places `v` of the values of `χ`
at the local Artin symbols (`New.artinAt`), then `New.artinMap` is such a homomorphism. -/
theorem abelianLift_artinMap_eq_finprod_of_exists
    (h_exists : ∃ f : (𝔸f K)ˣ →* TopologicalAbelianization Γ,
      ∀ (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ),
        QZChar.abelianLift χ (f a) =
          ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a)))
    (χ : ↥(QZChar Γ)) (a : (𝔸f K)ˣ) :
    QZChar.abelianLift χ (artinMap Γ a) =
      ∏ᶠ v : FinPlace K, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a)) :=
  Classical.epsilon_spec h_exists χ a

end New

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

section LocalArtinMap

open _root_.QuotientGroup

/-- Let `F` be a local Artin map of the local field `k` (`New.IsLocalArtin`) and `π` a uniformiser
of `k`. Then `F π` is the class of `φ⁻¹` for some arithmetic Frobenius `φ` (`New.IsFrob` for
the order of the residue field of `k`). -/
lemma New.IsLocalArtin.exists_frob_of_isUniformiser {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ]
    [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    [L : IsLocalGalois Γ k A] {π : kˣ} {F : kˣ →* TopologicalAbelianization Γ}
    (hF : IsLocalArtin Γ k A F) (h : IsUniformiser A π.val) :
    ∃ φ : Γ, IsFrob A (residueCard k A) φ ∧ F π = φ⁻¹ := by
  obtain ⟨⟨φ, hφ⟩, -, -⟩ := L.frobenius_spec
  obtain ⟨h_inj, h_unram⟩ := L.isClassOfInvariant_classOfInvariant
  -- An unramified character takes the same value at `φ⁻¹` and at `F π`, so `φ⁻¹ / F π` lies in the
  -- closed image of inertia (characters separate a closed subgroup from a point outside it).
  obtain ⟨τ, hτ, h_eq⟩ :
      ↑φ⁻¹ / F π ∈ (inertiaGroup Γ A).map (mk' (commutator Γ).topologicalClosure) := by
    refine QZChar.mem_of_forall_abelianLift (continuous_mk.isClosedMap _ isClosed_inertiaGroup) _
      fun χ hχ ↦ Multiplicative.ext (h_inj ?_)
    -- `χ` kills inertia, so by `h_unram` the cyclic class of `χ` and `π` is
    -- `classOfInvariant (χ φ)`, as `π` has order one; by `hF` it is also minus
    -- `classOfInvariant (χ (F π))`, and the two cancel.
    simp_all [IsLocalArtin, h.ordRat_eq_one, h_unram _ _ _ hφ _ 1]
  -- Correct `φ` by the element `τ` of inertia: `h_eq` says that the class of `τ` is `φ⁻¹ / F π`.
  refine ⟨φ * τ, by simpa using hφ.mul_iff.mpr hτ, ?_⟩
  calc F π = ↑φ⁻¹ / mk' (commutator Γ).topologicalClosure τ := by rw [h_eq, div_div_cancel]
    _ = ↑(φ * τ)⁻¹ := by simp [div_eq_mul_inv, mul_comm]

end LocalArtinMap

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

section

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} (h : IsPlaceOver A w)

namespace IsPlaceOver

include h
/-! ### The defining formula and norms -/

/-- Let `A` lie over the finite place `w` of `K`, and let `emb` embed `K_w` continuously in `ℚ̄_p`
and give an equivariant `K`-embedding `j : Ω → ℚ̄_p` inducing `A` (`New.IsCompletionEmb`); write `D`
for the decomposition group of `A`. Suppose `f : K_wˣ → D^ab` is a local Artin map for `K_w`,
meaning `IsLocalArtin` holds with invariants taken relative to the valuation ring of `ℚ̄_p`:
`classOfInvariant (χ (f x)) = -cyclicClass χ x` for every continuous character `χ : D → ℚ/ℤ`. Then
the restriction of `f` to `Kˣ` satisfies the same identity for the fixed field of `D`, with
invariants taken relative to `A`, because `j` keeps a uniformiser and the order of the residue field
and so preserves invariants. -/
lemma isLocalArtin_comp_unitsMap {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)]
    {j : Ω →+* PadicAlgCl p} (emb : IsCompletionEmb w p Γ A j)
    {f : (LocField w)ˣ →* TopologicalAbelianization (decompGroup Γ A)}
    (hf : IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) f) :
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (Units.map (algebraMap K (LocField w)).toMonoidHom)) := by
  obtain ⟨L, q_eq, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ
  obtain ⟨π, hπ, π_unif⟩ := h.exists_uniformiser Γ
  let D := decompGroup Γ A
  intro χ x
  obtain ⟨r, hr⟩ :=
    L.classOfInvariant_bijective.surjective (-cyclicClass _ χ (DiscreteUnits.ofBase D Ω (.ofMul x)))
  -- `π` stays a uniformiser in `K_w`, so its image under `j` has order one.
  have π_unif_w : IsUniformiser (intQpBar p) (algebraMap K (LocField w) π) :=
    emb.isUniformiser_iff.mpr (by rw [v_algebraMap_eq_valuation, hπ])
  have π_ord : ordRat (LocField w) (intQpBar p)
      ((Units.map j).toAdditive (DiscreteUnits.ofBase D Ω (.ofMul π)).val) = 1 :=
    (congrArg _ (ext (emb.map_algebraMap π))).trans (π_unif_w.ordRat_eq_one emb.toIsLocalGalois
      (π := Units.map (algebraMap K (LocField w)).toMonoidHom π))
  obtain ⟨h_inj_w, -⟩ := emb.isClassOfInvariant_classOfInvariant
  have h_card : residueCard (LocField w) (intQpBar p) = residueCard (fixedFieldOf D) A ^ 1 := by
    rw [emb.residueCard_eq, q_eq, pow_one]
  -- The class of invariant `r` goes to the class of invariant `(1 * 1) • r`.
  -- (left untyped: its statement carries the equivariance proof that `pairMapH2` takes)
  have pair :=
    L.pairMapH2_classOfInvariant (L' := emb.toIsLocalGalois) (e := 1) (f := 1) (.id _) j
      emb.comap_eq emb.equivariant ⟨π_unif.ordRat_eq_one L, mod_cast π_ord⟩ h_card r
  rw [mul_one, one_nsmul] at pair
  -- By injectivity of the invariant of `K_w`, it is enough to compare the classes over `ℚ̄_p`.
  refine (congrArg _ (h_inj_w ?_)).trans hr
  -- It remains to see that `j` carries the cocycle of `(χ, x)` over `Ω` to the one over `ℚ̄_p`.
  rw [MonoidHom.comp_apply, hf, ← pair, hr, map_neg, neg_inj]
  -- both are classes of cocycles, which agree as `j` extends the embedding of `K` in `K_w`
  apply congrArg (Quotient.mk _)
  ext
  simp [emb.map_algebraMap]

/-- Let `A` lie over `w` (`h`) and let `emb` embed `K_w`, and `Ω` by `j`, in `ℚ̄_p`, inducing `A`
(`New.IsCompletionEmb`). Then `f = New.localArtin Γ A w` satisfies `χ (f x) = -inv (χ, x)` for every
character `χ` of the decomposition group: (a) for `x` in `K_w^×`, with the invariant of `K_w` read
in `ℚ̄_p`, relative to its valuation ring `intQpBar p`; (b) for `x` in `K^×`, with the invariant of
the fixed field of the decomposition group.

This is the characterisation of the local Artin map by invariants from the local reciprocity law,
for completions of number fields. -/
lemma isLocalArtin_localArtin {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)]
    {j : Ω →+* PadicAlgCl p} (emb : IsCompletionEmb w p Γ A j) :
    let f := localArtin Γ A w
    -- (a)
    IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) f ∧
    -- (b)
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (Units.map (algebraMap K (LocField w)).toMonoidHom)) := by
  obtain ⟨L, -, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ
  obtain ⟨h_inj, -⟩ := L.isClassOfInvariant_classOfInvariant
  let D := decompGroup Γ A
  -- Pontryagin duality gives `f` on `K_wˣ` with `χ (f x) = -inv (χ, x)`, the invariant of `K_w`.
  let inv := (AddEquiv.ofBijective _ emb.classOfInvariant_bijective).symm
  obtain ⟨f, hf_lift⟩ := exists_hom_abelianLift_eq
    (((-cyclicClass _).compr₂ inv.toAddMonoidHom).flip.comp
      (DiscreteUnits.ofBase D (K := LocField w) _))
  have hf : IsLocalArtin D (LocField w) (intQpBar p) f := fun χ x ↦ by simp [hf_lift, inv, D]
  -- On `Kˣ`, `f` obeys the formula `P` for the invariant of the decomposition field.
  let ι : Kˣ →* (LocField w)ˣ := map (algebraMap K (LocField w)).toMonoidHom
  let P (f : (LocField w)ˣ →* TopologicalAbelianization D) :=
    IsLocalArtin D (fixedFieldOf D) A (f.comp ι)
  have hf_fix : P f := h.isLocalArtin_comp_unitsMap emb hf
  -- `localArtin` is chosen with this property on `Kˣ`, and `f` shows that a choice exists.
  have spec : P (localArtin Γ A w) :=
    isLocalArtin_localArtin_comp_of_exists Γ A w ⟨f, hf_fix⟩
  -- So `localArtin` and `f` agree on the dense `Kˣ`, and both are continuous.
  have agree : localArtin Γ A w = f := by
    refine ext' <| (continuous_hom_locField_units _).ext_on ((w.denseRange_algebraMap K).preimage
      isOpenMap_val) (continuous_hom_locField_units f) fun y ⟨x, hx⟩ ↦ ?_
    have hy : ι (mk0 x (by grind [ne_zero])) = y := ext hx
    rw [← hy]
    exact abelianization_ext fun χ ↦ h_inj ((spec χ _).trans (hf_fix χ _).symm)
  rw [← agree] at hf
  exact ⟨hf, spec⟩

omit h in
/-- Let `j : Ω → Ω` extend `k → K`. An embedding of `K_w` in `ℚ̄_p` that induces `A` along `i`
restricts to an embedding of the completion of `k` below `w` that induces `A.comap j` along
`i ∘ j`. -/
lemma _root_.GRHReadable.New.IsPadicAt.below {k : Type} [Field k] [EmbeddedNumberField k] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)] {i : Ω →+* PadicAlgCl p}
    (h_at : IsPadicAt w p A i) {j : Ω →+* Ω}
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x)) :
    letI : Algebra (LocField (w.below k)) (PadicAlgCl p) :=
      ((algebraMap (LocField w) (PadicAlgCl p)).comp (locMap (algebraMap k K) rfl)).toAlgebra
    IsPadicAt (w.below k) p (A.comap j) (i.comp j) := by
  let ι : LocField (w.below k) →+* LocField w := locMap (algebraMap k K) rfl

  have ι_comm (x : k) : i (j (algebraMap k Ω x)) =
      algebraMap (LocField w) (PadicAlgCl p) (ι (algebraMap k (LocField (w.below k)) x)) := by
    simp [hj, h_at.map_algebraMap, ι]
  -- the integers of `ℚ̄_p` meet `K_w` in `LocInt w`, and `i` pulls them back to `A`
  have val_eq : (valRingBelow (LocField w) (intQpBar p)).comap ι = LocInt (w.below k) := by
    rw [h_at.valRingBelow_eq]
    exact SetLike.ext fun _ ↦ v_locMap_le_one_iff ..
  let : Algebra (LocField (w.below k)) (PadicAlgCl p) :=
    ((algebraMap (LocField w) (PadicAlgCl p)).comp ι).toAlgebra
  exact
    { continuous := h_at.continuous.comp (continuous_locMap ..)
      valRingBelow_eq := val_eq
      comap_eq := congrArg (·.comap j) h_at.comap_eq
      map_algebraMap := ι_comm }

section Norm

variable {Γ' k : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k] [EmbeddedNumberField k]
  [MulSemiringAction Γ' Ω] [IsProGalois Γ' k Ω] [Algebra k K]

omit h in
/-- Let `K / k` be number fields with Galois groups `Γ` and `Γ'`, and let `ψ : Γ → Γ'` be the map
induced by `j : Ω → Ω`. The local Artin maps at `A` over `w` and at `A.comap j` over the place of
`k` below `w` are compatible with the local norm from `K_w`. -/
structure _root_.GRHReadable.New.IsNormCompatible (A : ClosurePlace) (w : FinPlace K) (ψ : Γ →* Γ')
    (j : Ω →+* Ω) (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x) : Prop where
  /-- If `y` has the symbol `g`, then the norm of `y` has the symbol `ψ g`. -/
  localArtin_localNorm {y : (LocField w)ˣ} {g : decompGroup Γ A} (hy : localArtin Γ A w y = g) :
    localArtin Γ' (A.comap j) (w.below k) (localNorm k w y) =
      (⟨ψ g, decompGroup.map hψ g.property⟩ : decompGroup Γ' (A.comap j))
  /-- If the kernel of `χ` is the image of the decomposition group of `A` under `ψ` and `χ` kills
  the symbol of `x`, then `x` is a local norm. -/
  exists_localNorm_eq {χ : QZChar (decompGroup Γ' (A.comap j))} {x : (LocField (w.below k))ˣ}
    (hχ : ∀ g' : decompGroup Γ' (A.comap j), χ.val g' = 0 ↔ ∃ g : decompGroup Γ A, ψ g = g')
    (hx : abelianLift χ (localArtin Γ' (A.comap j) (w.below k) x) = 1) :
    ∃ y : (LocField w)ˣ, localNorm k w y = x

omit h in
/-- The symbol of a norm, computed in `ℚ̄_p`. Let `emb_w` and `emb_u` embed `K_w` and `k_u`, for the
place `u` of `k` below `w`, in `ℚ̄_p` through `i` and `i ∘ j`, and let `φ` be the inclusion of the
Galois group of `ℚ̄_p` over `K_w` in that over `k_u` (`hφ`, continuous by `φ_cont`). Let the local
norm be the field norm of `K_w` over `k_u` (`norm_eq`), and let both local Artin maps satisfy the
defining formula of `New.IsLocalArtin` (`art_w`, `art_u`). If `y` in `K_w^×` has the symbol `g`,
then its local norm has the symbol `φ g`. -/
lemma localArtin_localNorm_eq_of_isCompletionEmb {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below k)) (LocField w)]
    [Module.Finite (LocField (w.below k)) (LocField w)]
    [Algebra (LocField w) (PadicAlgCl p)] [Algebra (LocField (w.below k)) (PadicAlgCl p)]
    [IsScalarTower (LocField (w.below k)) (LocField w) (PadicAlgCl p)]
    {i : Ω →+* PadicAlgCl p} (emb_w : IsCompletionEmb w p Γ A i) {j : Ω →+* Ω}
    (emb_u : IsCompletionEmb (w.below k) p Γ' (A.comap j) (i.comp j))
    (φ : decompGroup Γ A →* decompGroup Γ' (A.comap j)) (φ_cont : Continuous φ)
    (hφ : ∀ (g : decompGroup Γ A) (x : PadicAlgCl p), φ g • x = g • x)
    (norm_eq : ∀ y : (LocField w)ˣ,
      localNorm k w y = y.map (Algebra.norm (LocField (w.below k))))
    (art_u : IsLocalArtin (decompGroup Γ' (A.comap j)) (LocField (w.below k)) (intQpBar p)
      (localArtin Γ' (A.comap j) (w.below k)))
    (art_w : IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) (localArtin Γ A w))
    {y : (LocField w)ˣ} {g : decompGroup Γ A} (hy : localArtin Γ A w y = g) :
    localArtin Γ' (A.comap j) (w.below k) (localNorm k w y) =
      ((φ g : decompGroup Γ' (A.comap j)) :
        TopologicalAbelianization (decompGroup Γ' (A.comap j))) := by
  -- Write `(χ|_U, y)` as the restriction of the class of invariant `r` over `k_u`, where `U` is
  -- the image of `φ`. Corestriction gives `inv (χ, N y) = n r` with `n` the index of `U`, and
  -- restriction multiplies invariants by `n`, so `inv (χ ∘ φ, y) = n r` over `K_w` as well.
  let V := LocField (w.below k)
  let W := LocField w
  let D := decompGroup Γ A
  let D' := decompGroup Γ' (A.comap j)
  have inj_u : Function.Injective (classOfInvariant D' V (intQpBar p)) :=
    emb_u.isClassOfInvariant_classOfInvariant.left
  have inj_w : Function.Injective (classOfInvariant D W (intQpBar p)) :=
    emb_w.isClassOfInvariant_classOfInvariant.left
  have gal_W : IsProGalois D W (PadicAlgCl p) := emb_w.toIsProGalois
  have gal_V : IsProGalois D' V (PadicAlgCl p) := emb_u.toIsProGalois
  -- The image `U` of `φ` is open, and it is the Galois group of `ℚ̄_p` over `K_w`.
  let U : OpenSubgroup D' :=
    ⟨φ.range, (isOpenEmbedding_galois_restrict (L := W) φ hφ).isOpen_range⟩
  have U_open : Fact (IsOpen U.toSubgroup.carrier) := ⟨U.isOpen'⟩
  obtain ⟨-, range_eq, -⟩ := isClosedEmbedding_galois_restrict (L := W) φ hφ
  have gal_U : IsProGalois φ.range W (PadicAlgCl p) := of_fixingSubgroup_eq (K := V) range_eq.symm
  refine abelianization_ext fun χ ↦ Multiplicative.ext (inj_u ?_)
  let Φ : D →ₜ* D' := ⟨φ, φ_cont⟩
  obtain ⟨r, hr⟩ := emb_u.exists_resH2_classOfInvariant_eq U
    (cyclicClass _ (comap (subgroupIncl U.1) χ) (DiscreteUnits.ofBase _ _ (.ofMul y)))
  have cor : cyclicClass _ χ (DiscreteUnits.ofBase _ _ (.ofMul (y.map (Algebra.norm V)))) =
      classOfInvariant D' V (intQpBar p) (U.1.index • r) :=
    (DiscreteModule.cyclicClass_corestrictH0 U χ _ (corestrictH0_ofBase_eq_norm U y) _ hr).trans
      (map_nsmul (classOfInvariant D' V (intQpBar p)) U.1.index r).symm
  -- `e` and `f` are the ramification index and residue degree of `K_w` over `k_u`; `e f = [D' : U]`
  obtain ⟨e, f, h_data, -⟩ := (emb_u.of_finite U W).exists_isRamificationData
  have unif_ord : ordRat (LocField (w.below k)) (intQpBar p)
      (DiscreteUnits.ofBase D' (PadicAlgCl p) (.ofMul (uniformizer (w.below k)))) = 1 :=
    (emb_u.isUniformiser_iff.mpr (v_uniformizer (w.below k))).ordRat_eq_one emb_u.toIsLocalGalois
  have res : cyclicClass _ (comap Φ χ) (DiscreteUnits.ofBase _ _ (.ofMul y)) =
      classOfInvariant D W (intQpBar p) (U.1.index • r) := by
    rw [← h_data.mul_eq, ← emb_u.pairMapH2_classOfInvariant Φ (.id _) rfl hφ
      ⟨unif_ord, by simp [h_data.ordRat_eq, unif_ord]⟩ h_data.residueCard_eq r]
    -- Pulling back along `φ` is restriction to `U` followed by the isomorphism onto `U`.
    let Φ' : D →ₜ* U.1 := ⟨φ.rangeRestrict, φ_cont.subtype_mk _⟩
    refine (congrArg (pairMapH2 (ρ' := unitsRep) Φ' .id fun g _ ↦ DiscreteUnits.ext (hφ g _))
      hr).symm.trans ?_
    obtain ⟨z, hz⟩ := Quot.exists_rep (classOfInvariant D' V (intQpBar p) r)
    rw [← hz]
    rfl
  -- So `χ` at the symbol of the norm of `y` and at `φ (Art y)` both have invariant `-n r`, over
  -- `k_u` and over `K_w`.
  have h_norm : classOfInvariant D' V (intQpBar p)
      (abelianLift χ (localArtin Γ' (A.comap j) (w.below k) (localNorm k w y))).toAdd =
        -classOfInvariant D' V (intQpBar p) (U.1.index • r) := by
    rw [norm_eq, art_u, cor]
  have h_sym : classOfInvariant D W (intQpBar p)
    (abelianLift (comap Φ χ) (localArtin Γ A w y)).toAdd =
      -classOfInvariant D W (intQpBar p) (U.1.index • r) := by
    rw [art_w, res]
  rw [h_norm, ← map_neg]
  congr 1
  apply inj_w
  rw [map_neg, ← h_sym, hy]
  -- `comap Φ χ` at `g` is `χ` at `φ g`, by definition
  rfl

/-- Let `K / k` be number fields, with `Γ` and `Γ'` acting on `Ω` as their Galois groups. Let
`j : Ω → Ω` extend `k → K` (`hj`) and induce `ψ : Γ → Γ'` (`hψ`), and let the valuation subring `A`
of `Ω` lie over the finite place `w` of `K` (`h`). Then local class field theory is norm functorial
here: the local Artin map at `A` over `w` and the local Artin map at `A.comap j` over the place of
`k` below `w` are compatible with the local norm from `K_w` and with `ψ`
(`New.IsNormCompatible`). -/
lemma isNormCompatible (ψ : Γ →* Γ') (j : Ω →+* Ω)
    (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x)
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x)) :
    IsNormCompatible (k := k) A w ψ j hψ := by
  -- Both local Artin maps are computed in one `ℚ̄_p`, where they are given by invariants of cyclic
  -- classes. Compatibility with the norm is then the behaviour of invariants under corestriction
  -- and restriction; the criterion is that `(χ, x)` vanishes exactly on norms.
  set u : FinPlace k := w.below k
  let V := LocField u
  let W := LocField w
  algebraize [locMap _ (refl u)]
  obtain ⟨finite_W : Module.Finite V W,
      norm_eq : ∀ y : Wˣ, localNorm k w y = y.map (Algebra.norm V)⟩ :=
    finite_and_localNorm_eq_norm k w
  -- Embed `K_w`, and through it `k_u`, in `ℚ̄_p`; the decomposition groups become the Galois
  -- groups of `ℚ̄_p` over `K_w` and `k_u`, and `φ` is the inclusion of the first in the second.
  obtain ⟨p, p_prime, algebra_W, i, ⟨emb_w⟩⟩ := h.exists_isCompletionEmb Γ
  algebraize [(algebraMap W (PadicAlgCl p)).comp (algebraMap V W)]
  have padic_u : IsPadicAt u p (A.comap j) (i.comp j) := emb_w.toIsPadicAt.below hj
  obtain ⟨emb_u⟩ := nonempty_isCompletionEmb_of_isPadicAt Γ' (i.comp j) padic_u
  let D := decompGroup Γ A
  let D' := decompGroup Γ' (A.comap j)
  have gal_W : IsProGalois D W (PadicAlgCl p) := emb_w.toIsProGalois
  have gal_V : IsProGalois D' V (PadicAlgCl p) := emb_u.toIsProGalois
  obtain ⟨⟨φ, φ_cont⟩, hφ : ∀ (g : D) (x : PadicAlgCl p), φ g • x = g • x⟩ :=
    exists_galois_restrict D' (G := gal_V) D (L := W) (.id _)
      fun g _ ↦ smul_algebraMap g (_ : W)
  have over_u : IsPlaceOver (A.comap j) u := by
    simp [IsPlaceOver, hj, comap_apply_lt_one_iff, ← h _, u]
  have art_u : IsLocalArtin D' V (intQpBar p) (localArtin Γ' (A.comap j) u) :=
    (over_u.isLocalArtin_localArtin emb_u).left
  have art_w : IsLocalArtin D W (intQpBar p) (localArtin Γ A w) :=
    (h.isLocalArtin_localArtin emb_w).left
  -- On the decomposition group `ψ` is `φ`, as both act on `Ω` in the same way.
  have ψ_eq (g : D) : ψ g = φ g := by
    refine (IsGaloisGroup.faithful k).eq_of_smul_eq_smul fun x ↦ j.injective (i.injective ?_)
    have h_w : i (j (ψ g • x)) = g • i (j x) := (congrArg i (hψ g x)).trans (emb_w.equivariant g _)
    have h_u : i (j ((φ g : Γ') • x)) = φ g • i (j x) := emb_u.equivariant (φ g) x
    rw [h_w, h_u, hφ]
  -- The image of `φ` is open (hence closed), the Galois group of `ℚ̄_p` over `K_w`.
  have range_open : Fact (IsOpen φ.range.carrier) :=
    ⟨(isOpenEmbedding_galois_restrict (L := W) φ hφ).isOpen_range⟩
  obtain ⟨-, range_eq, -⟩ := isClosedEmbedding_galois_restrict (L := W) φ hφ
  have gal_U : IsProGalois φ.range W (PadicAlgCl p) := of_fixingSubgroup_eq (K := V) range_eq.symm
  refine ⟨fun {y g} hy ↦ ?_, fun {χ x} hχ hx ↦ ?_⟩
  · -- the symbol of the norm, computed in `ℚ̄_p`
    simp_rw [ψ_eq]
    exact localArtin_localNorm_eq_of_isCompletionEmb emb_w emb_u φ φ_cont hφ norm_eq art_u art_w hy
  · -- `ker χ` is the subgroup fixing `K_w`, and `χ (Art x) = 0` forces `(χ, x) = 0`, so `x` is a
    -- norm from `K_w`.
    simp_rw [ψ_eq] at hχ
    -- (`using!`: `hχ` matches the kernel and the range only after unfolding.)
    have ker_eq : QZChar.ker χ = φ.range := by
      ext g'
      simpa using! hχ g'
    have cyc_zero : cyclicClass _ χ (DiscreteUnits.ofBase _ (PadicAlgCl p) (.ofMul x)) = 0 := by
      simpa [u, hx] using art_u χ x
    have gal_ker : IsProGalois (QZChar.ker χ) W (PadicAlgCl p) := by rwa [ker_eq]
    obtain ⟨z, hz⟩ := (cyclicClass_eq_zero_iff_norm (J := gal_ker) x).mp cyc_zero
    exact ⟨z, (norm_eq z).trans hz⟩

end Norm

/-! ### The image of the local Artin map -/

/-- If `A` lies over `w`, the local Artin map `New.localArtin Γ A w` from `K_w^×` to the abelianised
decomposition group of `A` has dense range.

A consequence of the local reciprocity law, stating only that the image is dense. -/
lemma denseRange_localArtin : DenseRange (localArtin Γ A w) := by
  -- By duality it is enough that a character `χ` killing the closure of the range is zero.
  obtain ⟨p, hp_prime, alg, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  rintro ⟨g⟩
  refine mem_of_forall_abelianLift (localArtin Γ A w).range.isClosed_topologicalClosure
    (g : TopologicalAbelianization (decompGroup Γ A)) fun χ hχ ↦ ?_
  -- The formula `classOfInvariant (χ (Art x)) = -(χ, x)` makes all classes `(χ, x)` vanish.
  have h_cyc (x : Additive (LocField w)ˣ) :
      cyclicClass unitsRep χ (DiscreteUnits.ofBase (decompGroup Γ A) (PadicAlgCl p) x) = 0 := by
    simpa [hχ _ (subset_closure ⟨x.toMul, rfl⟩)] using
      (h.isLocalArtin_localArtin emb).left χ x.toMul
  have h_zero : χ.val g = 0 :=
    char_eq_zero_of_cyclicClass_eq_zero (k := LocField w) (A := intQpBar p) h_cyc g
  simp [abelianLift_mk, h_zero]

/-- The local Artin symbol of a uniformiser of `K_w` is the class of the inverse of a Frobenius
element at `A`. This is the clause on uniformisers of the local reciprocity law, for completions of
number fields. -/
lemma exists_isFrob_localArtin_eq_inv {x : (LocField w)ˣ} (hx : v x.val = exp (-1)) :
    ∃ s : decompGroup Γ A, IsFrob A w.q s.val ∧ localArtin Γ A w x = s⁻¹ := by
  obtain ⟨p, p_prime, algebra_w, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  obtain ⟨s, hs, s_art⟩ := (h.isLocalArtin_localArtin emb).left.exists_frob_of_isUniformiser
    (emb.isUniformiser_iff.mpr hx)
  -- A Frobenius for `intQpBar p` in `ℚ̄_p` is one for `A = (intQpBar p).comap j`, for the same `q`.
  have frob : IsFrob ((intQpBar p).comap j) (residueCard (LocField w) (intQpBar p)) s.val :=
    hs.map emb.equivariant
  exact ⟨s, by rwa [emb.comap_eq, emb.residueCard_eq] at frob, s_art⟩

/-- The local Artin symbol of a unit of `K_w` is the class of an element of the inertia group of
`A`. This is the clause on units of the local reciprocity law, for completions of number fields. -/
lemma exists_mem_inertiaGroup_localArtin_eq {x : (LocField w)ˣ} (hx : v x.val = 1) :
    ∃ s : decompGroup Γ A, ↑s ∈ inertiaGroup Γ A ∧ localArtin Γ A w x = s := by
  -- The uniformisers `uniformizer w` and `x * uniformizer w` have symbols `φ⁻¹` and `ψ⁻¹` with `φ`,
  -- `ψ` Frobenii, so `x` has symbol `ψ⁻¹ * φ`, which lies in inertia.
  obtain ⟨φ, hφ, φ_art⟩ := h.exists_isFrob_localArtin_eq_inv (Γ := Γ) (v_uniformizer w)
  obtain ⟨ψ, hψ, ψ_art⟩ :=
    h.exists_isFrob_localArtin_eq_inv (Γ := Γ) (x := x * uniformizer w) (by simpa)
  rw [map_mul, φ_art] at ψ_art
  exact ⟨ψ⁻¹ * φ, hψ.inv_mul_mem_inertiaGroup hφ, by simpa using eq_mul_of_mul_inv_eq ψ_art⟩

/-- Let `g⁻¹` stabilise `A` and act on residues as `x ↦ x ^ q ^ n`, where `q` is the residue order
of `w`. Then the class of `g` is the local Artin symbol of an element of `K_wˣ` of order `n`.

This is the surjectivity part of the local reciprocity law, onto the image of the elements of the
Weil group of non-negative degree. -/
lemma exists_localArtin_eq_of_isFrob_pow {g : Γ} {n : ℕ} (hg : IsFrob A (w.q ^ n) g⁻¹) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-(n : ℤ)) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) := by
  obtain ⟨local_galois, q_eq, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ
  obtain ⟨φ, hφ : IsFrob A w.q φ.val, φ_art : localArtin Γ A w (uniformizer w) = φ⁻¹⟩ :=
    h.exists_isFrob_localArtin_eq_inv (Γ := Γ) (v_uniformizer w)
  -- `s = g φ ^ n` lies in inertia. If it is the symbol of a unit `u`, take
  -- `x = u * uniformizer w ^ n`.
  let s : decompGroup Γ A := ⟨g, inv_mem_iff.mp hg.left⟩ * φ ^ n
  have s_mem : s.val ∈ inertiaGroup Γ A := by simpa [s] using hg.inv_mul_mem_inertiaGroup (hφ.pow n)
  let H : Subgroup (TopologicalAbelianization (decompGroup Γ A)) :=
    ((idelesUnitOff ∅).map (ideleAt w)).map (localArtin Γ A w)
  suffices s_mem_H : ↑s ∈ H by
    obtain ⟨u, ⟨a, ha_unit, rfl⟩, hu_art⟩ := s_mem_H
    have hu_val : v (ideleAt w a).val = 1 := mem_idelesUnitOff.mp ha_unit w (Set.notMem_empty w)
    exact ⟨ideleAt w a * uniformizer w ^ n, by simp [hu_val], by simp [hu_art, φ_art, s]⟩
  -- The image `H` of the units is compact; test against a character `χ` that kills it.
  have H_compact : IsCompact H.carrier :=
    (isCompact_idelesUnitOff_empty.image (continuous_ideleAt w)).image
      (continuous_hom_locField_units _)
  refine mem_of_forall_abelianLift H_compact.isClosed _ fun χ hχ ↦ ?_
  -- The `ψ` that kills inertia and has `ψ φ = χ φ` agrees with `χ` on the symbols of
  -- `uniformizer w` and of all units, hence on the dense range of `localArtin`; so `χ s = ψ s = 0`.
  have hφ_residue : IsFrob A (residueCard (fixedFieldOf (K := K) (decompGroup Γ A)) A) φ := by
    rwa [q_eq]
  obtain ⟨ψ, ⟨ψ_unr, ψ_frob⟩, -⟩ : ∃! ψ : QZChar (decompGroup Γ A),
      (∀ t ∈ inertiaGroup (decompGroup Γ A) A, ψ.val t = 0) ∧ ψ.val φ = χ.val φ :=
    existsUnique_unramified_char hφ_residue (χ.val φ)
  let E : Subgroup (LocField w)ˣ :=
    ((abelianLift ψ).eqLocus (abelianLift χ)).comap (localArtin Γ A w)
  have unif_mem : uniformizer w ∈ E := by simpa [E, φ_art]
  have unit_mem (u : (LocField w)ˣ) (hu : v u.val = 1) : u ∈ E := by
    obtain ⟨t, ht, t_art⟩ := h.exists_mem_inertiaGroup_localArtin_eq (Γ := Γ) hu
    have hψu : abelianLift ψ (localArtin Γ A w u) = 1 := by
      rw [t_art]
      exact ψ_unr t ht
    have hχu : abelianLift χ (localArtin Γ A w u) = 1 :=
      hχ _ ⟨u, ⟨locIdele w u, locIdele_mem_idelesUnitOff hu, ideleAt_locIdele ..⟩, rfl⟩
    exact hψu.trans hχu.symm
  -- Every `x` is a unit times a power of `uniformizer w`.
  have cancel_log (x : (LocField w)ˣ) : v x.val * exp (-(v x.val).log) = 1 := by
    rw [exp_neg, exp_log (by simp), mul_inv_cancel₀ (by simp)]
  have mem_E (x : (LocField w)ˣ) : x ∈ E :=
    (mul_mem_cancel_right (zpow_mem unif_mem (v x.val).log)).mp
      (unit_mem _ (by simpa using cancel_log x))
  have agree : ∀ σ : TopologicalAbelianization (decompGroup Γ A),
      abelianLift ψ σ = abelianLift χ σ := h.denseRange_localArtin.eq mem_E
  exact (agree s).symm.trans (ψ_unr s s_mem)

/-- For a place `A` of `Ω` lying over the finite place `w` of the number field `K` (hypothesis `h`),
with `Γ` the Galois group of `Ω/K`, every `g` in the inertia group of `A` is hit by the local Artin
map on units. That is, there is a unit `x` of the completion `K_w` with `v x = 1` whose local Artin
symbol `localArtin Γ A w x` equals the image of `g` in the abelianised decomposition group of
`A`. -/
lemma exists_localArtin_eq_of_mem_inertiaGroup {g : Γ} (hg : g ∈ inertiaGroup Γ A) :
    ∃ x : (LocField w)ˣ, v x.val = 1 ∧
      localArtin Γ A w x = (⟨g, hg.left⟩ : decompGroup Γ A) :=
  h.exists_localArtin_eq_of_isFrob_pow (n := 0) (inv_mem hg : IsFrob A 1 g⁻¹)

/-! ### The map to the abelianised global group -/

/-- Let `A` lie over `w` and let the local Artin symbol of `x` be the class of `g` in the
abelianised decomposition group of `A`. Then `New.artinAt Γ w x` is the class of `g` in the
abelianisation of `Γ`: `New.artinAt Γ w` may be computed at any place over `w`. -/
lemma artinAt_eq_of_localArtin_eq {x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ}
    {g : decompGroup Γ A} (hg : localArtin Γ A w x = g) :
    artinAt Γ w x = g := by
  -- The chosen place above `w` is a conjugate of `A`: `ht : t • A = placeOver w`.
  obtain ⟨t, ht⟩ := h.exists_smul Γ w.isPlaceOver_placeOver
  -- `rw!` because the place occurs in the type of the decomposition group.
  rw! [New.artinAt, ← ht, smul_eq_comap]
  -- The local norm from `K_w` to itself is the identity, as the idele norm of `K / K` is.
  have h_at_w : adeleNorm K K (finAdeleIncl K K (locIdele w x).val) w =
      ((locIdele w x).val ^ finrank K K) w :=
    congrArg (fun a : 𝔸f K ↦ a w) (adeleNorm_finAdeleIncl K K (locIdele w x).val)
  have norm_self : x = localNorm K w x := by
    show x = ideleAt w (Units.map (adeleNorm K K) (locIdele w x))
    refine Units.ext ?_
    simpa [finAdeleIncl, ideleAt] using h_at_w.symm
  -- Transport of the local symbol along `t` is the case `k = K` of norm compatibility: the symbol
  -- of `x` at the conjugate place is the class of `t * g * t⁻¹`.
  let τ : Ω →+* Ω := MulSemiringAction.toRingHom Γ Ω t⁻¹
  have hτ : ∀ (g : Γ) (x : Ω), τ ((MulAut.conj t).toMonoidHom g • x) = g • τ x := by
    simp [τ, mul_smul]
  obtain ⟨h_conj_mem, h_conj⟩ : ∃ h_mem : t * g * t⁻¹ ∈ decompGroup Γ (A.comap τ),
      localArtin Γ (A.comap τ) (w.below K) (localNorm K w x) = ⟦⟨t * g * t⁻¹, h_mem⟩⟧ :=
    ⟨_, (h.isNormCompatible _ τ hτ (by simp [τ])).localArtin_localNorm hg⟩
  rw [← norm_self] at h_conj
  -- Conjugate elements have the same class in the abelianisation. (`congrArg _`: the map is the one
  -- of `New.artinAt`, and `h_conj` is stated at `w.below K`, which is `w` only after unfolding.)
  exact (congrArg _ h_conj).trans (mul_inv_cancel_comm (t : TopologicalAbelianization Γ) g)

/-- Let `A` lie over `w`. The value of a character `χ` of `Γ` at `New.artinAt Γ w x` equals the
value of its restriction `QZChar.comap (subgroupIncl _) χ` to the decomposition group of `A` at
the local symbol of `x`. -/
lemma abelianLift_artinAt (χ : ↥(QZChar Γ))
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ) :
    abelianLift χ (New.artinAt Γ w x) =
      abelianLift (QZChar.comap (subgroupIncl (decompGroup Γ A)) χ) (localArtin Γ A w x) := by
  obtain ⟨g, hg⟩ := Quot.exists_rep (localArtin Γ A w x)
  rw [h.artinAt_eq_of_localArtin_eq hg.symm, ← hg]
  -- Both sides are `χ g`.
  rfl

/-- Let `A` lie over `w`, `χ` a character of `Γ` and `x` in `K^×`. The class (`classOfInvariant` of
the decomposition field) with invariant the value of `χ` at `New.artinAt Γ w x` is minus the
restriction (`resH2`) to the decomposition group of `A` of the global class `(χ, x) = δχ ∪ x` in
`H²(Γ, Ω^×)`. -/
lemma abelianLift_artinAt_principal (χ : ↥(QZChar Γ)) (x : Kˣ) :
    classOfInvariant (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
        (abelianLift χ (New.artinAt Γ w (ideleAt w (principalIdele x)))).toAdd =
      -(unitsModule Γ).resH2 (decompGroup Γ A)
        (cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))) := by
  obtain ⟨p, hp_prime, alg, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  rw [h.abelianLift_artinAt]
  -- The formula over the decomposition field, for the restriction of `χ`; restricting `(χ, x)` is
  -- the same as pairing the restricted character with `x`.
  exact (h.isLocalArtin_localArtin emb).right (QZChar.comap (subgroupIncl (decompGroup Γ A)) χ) x

/-- Let `A` lie over `w`, `χ` a character of `Γ` and `x` in `K^×`. Then `χ` kills
`New.artinAt Γ w x` if and only if the global class `(χ, x) = δχ ∪ x` restricts to zero on the
decomposition group of `A`. -/
lemma abelianLift_artinAt_eq_one_iff {χ : ↥(QZChar Γ)} {x : Kˣ} :
    abelianLift χ (New.artinAt Γ w (ideleAt w (principalIdele x))) = 1 ↔
      (unitsModule Γ).resH2 (decompGroup Γ A)
        (cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))) = 0 := by
  -- `classOfInvariant` is injective, so the left side says that the class in
  -- `abelianLift_artinAt_principal` vanishes.
  rw [← neg_eq_zero, ← h.abelianLift_artinAt_principal]
  exact (map_eq_zero_iff _
    (h.isLocalGalois_decompGroup Γ).isClassOfInvariant_classOfInvariant.left).symm

open _root_.Valuation

/-! ### The tame symbol, the tame generator and tame inertia -/

end IsPlaceOver

end

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinMap
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.FinPlace end GRHReadable.New.FinPlace
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The global Artin map: product of local symbols, continuity, splitting and norms

Γ is the Galois group of an algebraic closure Ω of a number field K (`New.IsProGalois`), and
`New.QZChar.abelianLift χ` is a continuous character χ : Γ → ℚ/ℤ seen on Γ^ab, written
multiplicatively. `New.artinAt` and `New.artinMap` are the local and global Artin maps with values
in Γ^ab; `New.decompGroup` and `New.inertiaGroup` are the decomposition and inertia groups of a
valuation subring A.

* `New.IsPlaceOver.range_abelianLift_comp_artinAt`,
  `New.IsPlaceOver.artinAt_units_trivial_iff_inertiaGroup_le`: the local symbols at v give the
  values of χ on the decomposition group; those of units vanish iff χ kills inertia.
* `New.IsPlaceOver.q_eq_and_comap_ne_self_of_decompGroup_le`: v splits completely in a Galois
  extension L of K whose group Gal(Ω/L) contains the decomposition group.
* `New.abelianLift_artinMap_eq_finprod`: the global symbol is the product of the local symbols.
* `New.continuous_artinMap`: the global Artin map is continuous.
* `New.artinMap_map_adeleNorm`: the Artin maps of K and of an extension L are compatible with the
  norm.

Notions from other files:
* `New.IsPlaceOver A v`: the valuation subring A of Ω lies over the finite place v of K.
* `New.ideleAt v a` is the component at v of a finite idele a; `New.locIdele v x` is the finite
  idele with component x at v and 1 elsewhere; `New.idelesUnitOff S` is the group of finite ideles
  that are units at every place outside S.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.Module _root_.GRHReadable.New.QZChar _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.FinPlace _root_.IsGalois

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]

namespace IsPlaceOver

/- `A` is a place of `Ω` over the finite place `v` of `K` (hypothesis `h`), `χ` a character of
`Γ`, `L ⊂ Ω` a finite Galois extension of `K`, and `U` the subgroup Gal(Ω/L) of `Γ`. -/
variable {A : ClosurePlace} {v : FinPlace K} (χ : QZChar Γ)
  {L : Type*} [Field L] [EmbeddedNumberField L] [Algebra K L]
  (h : IsPlaceOver A v) [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]
  (U : Subgroup Γ) [IsGalois K L] [IsScalarTower K L Ω] [Fact U.IsOpen] [IsProGalois U L Ω]

include h

/-! ### One place: splitting and the local symbol -/

variable {U}

/-- Let `A` be a place of `Ω` over `v`. A character `χ` kills the local symbols of the units of
`K_v` exactly when it is trivial on the inertia group of `A`.

This is one side of the mutual annihilation of unramified classes (Milne, Arithmetic Duality
Theorems, I.2.6), for global characters. -/
lemma artinAt_units_trivial_iff_inertiaGroup_le :
    (∀ x : (LocField v)ˣ, Valued.v x.val = 1 → abelianLift χ (New.artinAt Γ v x) = 1) ↔
      inertiaGroup Γ A ≤ ker χ := by
  -- The symbols of the units are exactly the classes of the elements of the inertia group.
  refine ⟨fun h_unit g hg ↦ ?_, fun h_ine x hx ↦ ?_⟩
  · -- An element of the inertia group is the symbol of a unit.
    obtain ⟨x, hx_unit, hx_art⟩ := h.exists_localArtin_eq_of_mem_inertiaGroup hg
    rw [mem_ker_iff_abelianLift_eq_one, ← h.artinAt_eq_of_localArtin_eq hx_art]
    exact h_unit x hx_unit
  · -- The symbol of a unit is the class of an element `g` of inertia, which `χ` kills.
    obtain ⟨g, hg_ine, hg_art⟩ := h.exists_mem_inertiaGroup_localArtin_eq (Γ := Γ) hx
    rw [h.artinAt_eq_of_localArtin_eq hg_art, ← mem_ker_iff_abelianLift_eq_one]
    exact h_ine hg_ine

end IsPlaceOver

/-! ### The global Artin map -/

/- `χ` is a character of `Γ` and `L` a number field over `K`. -/
variable (χ : QZChar Γ) {L : Type} [Field L] [EmbeddedNumberField L] [Algebra K L]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

/-- Let `χ` be a character of the Galois group `Γ` of `Ω` over the number field `K`. A finite idele
`a` of `K` close enough to `1` is a unit at every place, and `χ` kills all local symbols of `a`. -/
lemma QZChar.eventually_artinAt_eq_one :
    ∀ᶠ a : (𝔸f K)ˣ in nhds 1,
      a ∈ idelesUnitOff ∅ ∧ ∀ v : FinPlace K, abelianLift χ (artinAt Γ v (ideleAt v a)) = 1 := by
  -- Only finitely many places ramify for `χ`. At these the condition is open; at the others
  -- it holds for every unit idele. (Every homomorphism from the units of a completion to the
  -- abelianisation of `Γ` is continuous: `continuous_hom_locField_units`.)
  let R : Set (FinPlace K) :=
    {v : FinPlace K | ∀ A : ClosurePlace, IsPlaceOver A v → inertiaGroup Γ A ≤ ker χ}ᶜ
  have h_open : IsOpen (⋂ v ∈ R, ideleAt v ⁻¹' ((abelianLift χ).comp (artinAt Γ v)).ker) := by
    refine (finite_ramified (isOpen_ker χ)).isOpen_biInter fun v _ ↦
      IsOpen.preimage (by fun_prop) ?_
    exact continuous_iff_forall_isOpen_ker_comp.mp (continuous_hom_locField_units _) χ
  filter_upwards [((isOpen_idelesUnitOff ∅).inter h_open).mem_nhds (by simp)]
    with a ⟨h_unit, h_ram⟩
  refine ⟨h_unit, fun v ↦ ?_⟩
  by_cases hv : v ∈ R
  · exact mem_iInter₂.1 h_ram v hv
  · have h_unr : inertiaGroup Γ (placeOver v) ≤ ker χ :=
      not_not.1 hv _ v.isPlaceOver_placeOver
    exact (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2 h_unr _
      (mem_idelesUnitOff.1 h_unit v (notMem_empty v))

/-- A character `χ` of `Γ` takes the global Artin symbol of a finite idele `a` to the product over
the finite places `v` of its values on the local symbols of the components of `a`. -/
@[local simp]
lemma abelianLift_artinMap_eq_finprod (χ : QZChar Γ) (a : (𝔸f K)ˣ) :
    abelianLift χ (artinMap Γ a) =
      ∏ᶠ v : FinPlace K, abelianLift χ (artinAt Γ v (ideleAt v a)) := by
  -- Almost all factors are `1`: those where `χ` is unramified and `a` is a unit.
  have h_fin (χ : QZChar Γ) (a : (𝔸f K)ˣ) :
      ∀ᶠ v : FinPlace K in .cofinite, abelianLift χ (artinAt Γ v (ideleAt v a)) = 1 := by
    filter_upwards [finite_ramified (Ω := Ω) (isOpen_ker χ), finite_setOf_valued_val_ne_one a]
      with v h_unr (hv : Valued.v (a.val v) = 1)
    exact (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2
      (h_unr _ v.isPlaceOver_placeOver) _ hv
  -- The product is multiplicative in `χ` and in `a`, so by Pontryagin duality
  -- (`exists_hom_abelianLift_eq`) it comes from a homomorphism.
  let F (a : (𝔸f K)ˣ) (χ : QZChar Γ) : Multiplicative QZ :=
    ∏ᶠ v : FinPlace K, abelianLift χ (artinAt Γ v (ideleAt v a))
  have h_add (a : (𝔸f K)ˣ) (χ ξ : QZChar Γ) : F a (χ + ξ) = F a χ * F a ξ := by
    refine (finprod_congr fun v ↦ ?_).trans (finprod_mul_distrib (h_fin χ a) (h_fin ξ a))
    -- On the class of `g` both sides are `χ g + ξ g`, by definition.
    exact (artinAt Γ v _).inductionOn fun _ ↦ rfl
  have h_mul (a b : (𝔸f K)ˣ) (χ : QZChar Γ) : F (a * b) χ = F a χ * F b χ := by
    simpa [F] using finprod_mul_distrib (h_fin χ a) (h_fin χ b)
  have h_hom : ∃ f : (𝔸f K)ˣ →* TopologicalAbelianization Γ,
      ∀ (χ : QZChar Γ) (a : (𝔸f K)ˣ), abelianLift χ (f a) = F a χ :=
    exists_hom_abelianLift_eq
      (.mk' (fun a ↦ .mk' (F a.toMul) (h_add _)) fun a b ↦ AddMonoidHom.ext (h_mul _ _))
  -- `artinMap` is a chosen homomorphism with this property.
  exact abelianLift_artinMap_eq_finprod_of_exists Γ h_hom χ a

/-- The global Artin map on the finite ideles of `K` is continuous. -/
@[fun_prop]
lemma continuous_artinMap : Continuous (artinMap Γ) := by
  -- For each character `χ` the kernel of `χ ∘ artinMap` contains the neighbourhood of `1` given by
  -- `eventually_artinAt_eq_one`.
  refine continuous_iff_forall_isOpen_ker_comp.mpr fun χ ↦ Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [eventually_artinAt_eq_one (K := K) χ] with a ⟨_, h_local⟩
  -- By the product formula `χ (Art a)` is a product of local values that are all `1`.
  simp [h_local]

/-- The global Artin symbol of the idele with component `x` at `v` and `1` elsewhere is the local
symbol of `x` at `v`. -/
@[simp]
lemma artinMap_locIdele (v : FinPlace K) (x : (LocField v)ˣ) :
    artinMap Γ (locIdele v x) = artinAt Γ v x :=
  -- In the product formula only the factor at `v` can differ from `1`.
  abelianization_ext fun χ ↦ by simp_all [finprod_eq_single _ v]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.AlbertBrauerHasseNoether
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Real place symbols, the second inequality and Albert–Brauer–Hasse–Noether

Let `K` be a number field and let `Γ` act as the Galois group of `Ω/K`, where `Ω` (`New.Ω`) is the
algebraic closure of `ℚ`. The first section treats complex conjugations in `Γ` and the symbols of
totally positive elements of `K`. The second section proves the second inequality for a Galois
extension `L / K`; the proof compares Dirichlet densities of primes of degree one. In the last
section `L` is the field cut out by a character `χ` of `Γ`; it treats local norms and Artin symbols,
proves Hasse's norm theorem in prime degree when the real places of `K` stay real in `L` and deduces
the Albert–Brauer–Hasse–Noether theorem.

## Main definitions and results

* `New.IsTotallyPositive.exists_resH2_cyclicClass_eq_zero`: the symbol of a totally positive `x`
  restricts to zero on an open subgroup containing every complex conjugation.
* `New.second_inequality`: for `L / K` Galois, an open subgroup `W` of the finite ideles that
  contains the totally positive principal ideles and the norms from `L` has index at most `[L : K]`.
  Each of its cosets contains the uniformiser idele `ϖ_v` for infinitely many `v` of prime norm
  (`New.frequently_prime_uniformizer_div_mem_of_adeleNorm_mem`).
* `New.exists_hasPrimeDensity_addChar_uniformizer`: the values of a character `f` of the quotient by
  `W` at the `ϖ_v` have mean `1 - m` if `f` is trivial and `-m` otherwise, for some `m : ℕ`.
* `New.exists_localNorm_of_abelianLift_artinAt`: an element of a completion with trivial local
  symbol is a local norm.
* `New.albert_brauer_hasse_noether`: a class in H²(Γ, Ωˣ) is zero if it dies at every finite place
  and over a finite extension in which the real places stay real.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.
* `New.artinAt`: The local Artin map K_v^× → Γ^ab: the Artin map to the abelianised decomposition
  group of the chosen place above v, followed by the map induced by inclusion.

## Relation to the literature

Known result: Global class field theory, comprising Albert–Brauer–Hasse–Noether, reciprocity,
existence and norms. Only finite ideles are used, with real places handled by total positivity, and
existence is proved only for totally complex fields. Reciprocity starts from cyclotomic characters
of prime conductor, with the auxiliary character chosen by B. H. Neumann's covering lemma. Source:
J. S. Milne, Class Field Theory (v4.03, 2020), VI 4.9, VII 4–9, VIII 4; Tate, Global class field
theory, in Cassels–Fröhlich 1967, ch. VII; H. Hasse, Die Struktur der R. Brauerschen
Algebrenklassengruppe, Math. Ann. 107 (1933) (reciprocity from the sum formula).

See also `Lib.ClassField.Places.LocalFields` and `Lib.ClassField.HeckeL.ContinuationAtOne`.
-/

/-!
## Symbols of totally positive elements at the real places

`New.IsComplexConj c` says that `c` acts as complex conjugation under some embedding of `Ω` in `ℂ`.
`New.cyclicClass _ χ w` is the class in `H²` of the cocycle `(g, h) ↦ carry (χ g) (χ h) • w`, which
stands for `δχ ∪ w`. For `w` coming from `x : Kˣ` with coefficients `Ωˣ`, it is the symbol `(χ, x)`.
-/

namespace New

open _root_.NumberField _root_.Complex _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.DiscreteModule _root_.NumberField.ComplexEmbedding _root_.NeZero _root_.PadicInt _root_.Units _root_.NumberField.Units

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K]

variable {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

variable (Γ) in
/-- If the number field `K` has a real place `w`, some `c` in `Γ` acts on the field `Ω` (`New.Ω`,
the algebraic closure of `ℚ`) as complex conjugation (`New.IsComplexConj`: under some embedding
`j : Ω →+* ℂ`, `j (c • x)` is the complex conjugate of `j x`). -/
lemma exists_isComplexConj [NumberField K] {w : InfinitePlace K} (hw : w.IsReal) :
    ∃ c : Γ, IsComplexConj c := by
  -- An extension `j` of the real embedding to `Ω` and its conjugate agree on `K`, so they differ
  -- by an element `c` of `Γ`.
  let j : Ω →+* ℂ := lift Ω w.embedding
  have h_agree : j.comp (algebraMap K Ω) = (star j).comp (algebraMap K Ω) := by aesop
  obtain ⟨c, hc⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Γ (K := K) j (star j) h_agree
  exact ⟨c, j, hc⟩

include G in
/-- A complex conjugation `c` (`hc`) is an involution, as `Γ` acts faithfully on `Ω`. -/
lemma IsComplexConj.mul_self (hc : IsComplexConj c) : c * c = 1 := by
  obtain ⟨j, hj⟩ : ∃ j : Ω →+* ℂ, ∀ x : Ω, j (c • x) = star (j x) := hc
  -- `c * c` acts on `Ω` as the identity: `j` turns it into conjugating twice.
  refine G.faithful.eq_of_smul_eq_smul fun x : Ω ↦ j.injective ?_
  simp [mul_smul, hj]

end New

/-! ## The second inequality and equidistribution of primes in norm cosets -/

/-!
## Albert–Brauer–Hasse–Noether with a stronger hypothesis at real places

Γ is the Galois group of an algebraic closure Ω of a number field K, and χ is a character of Γ
(`New.QZChar`). L is the field cut out by χ, that is, the fixed field of its kernel. The local
symbol of x at v is `New.QZChar.abelianLift χ (New.artinAt Γ v x)`, and `New.adeleNorm` is the
adelic norm.
-/

namespace New

open _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField _root_.GRHReadable.New.Cohomology _root_.Units _root_.NumberField.Units _root_.NeZero _root_.Algebra _root_.Ideal.Algebra _root_.GRHReadable.New.QZChar

variable {Γ K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]

/-- The adelic norm `New.adeleNorm K L` takes the principal idele of `x` in `Lˣ` to the principal
idele of the norm of `x`. -/
@[local simp]
lemma map_adeleNorm_principalIdele (x : Lˣ) :
    (principalIdele x).map (adeleNorm K L) = principalIdele (x.map (Algebra.norm K)) := by
  aesop

/-- For a finite adele `y` of `L` and a finite place `v` of `K`, the `v`-component of the adelic
norm of `y` is a limit, in the completion of `K` at `v`, of norms of elements of `L`. -/
lemma adeleNorm_mem_closure {y : 𝔸f L} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} :
    adeleNorm K L y v ∈
      closure (Set.range fun x : L ↦ algebraMap K (v.adicCompletion K) (Algebra.norm K x)) := by
  -- `y ↦ adeleNorm K L y v` is continuous, `L` is dense in the finite adeles, and on `L` it is the
  -- norm.
  have h_cont : Continuous fun y ↦ adeleNorm K L y v := (continuous_evalAt v).comp (by fun_prop)
  have h_on_L (x : L) : adeleNorm K L (algebraMap L (𝔸f L) x) v =
      algebraMap K (v.adicCompletion K) (Algebra.norm K x) := by aesop
  exact map_mem_closure h_cont (denseRange_algebraMap_finAdele y)
    (Set.mapsTo_range_iff.mpr fun x ↦ ⟨x, (h_on_L x).symm⟩)

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] [Algebra L Ω]
  [IsScalarTower K L Ω] {χ : QZChar Γ} [IsProGalois (ker χ) L Ω]

/-- Let the continuous character χ : Γ → ℚ/ℤ cut out the finite extension L of K, and let K_v be the
completion of K at the finite place v. If a unit u of K_v is a limit in K_v of norms from L to K,
then χ vanishes on the local Artin symbol `artinAt Γ v u`. When `u` is a component of the adelic
norm of a finite idele of L, the hypothesis is `adeleNorm_mem_closure`. -/
lemma abelianLift_artinAt_eq_one_of_mem_closure {v : FinPlace K} {u : (v.adicCompletion K)ˣ}
    (hu : u.val ∈
      closure (Set.range fun x : L ↦ algebraMap K (v.adicCompletion K) (Algebra.norm K x))) :
    abelianLift χ (artinAt Γ v u) = 1 := by
  -- The kernel of `abelianLift χ ∘ artinAt Γ v` is closed, since the target is discrete, and it
  -- contains the norms, whose global symbol `(χ, x)` is zero.
  have h_closed : IsClosed {w : (v.adicCompletion K)ˣ | abelianLift χ (artinAt Γ v w) = 1} :=
    (isClosed_discrete {1}).preimage
      ((continuous_abelianLift χ).comp (continuous_hom_locField_units _))
  refine closure_minimal ?_ h_closed (isOpenMap_val.preimage_closure_subset_closure_preimage hu)
  rintro w ⟨z, hz⟩
  have hz_ne : z ≠ 0 := fun h_zero ↦ by simpa [h_zero] using hz.symm
  let x : Kˣ := .map (norm K) (.mk0 z hz_ne)
  have hw : ideleAt v (principalIdele x) = w := ext hz
  rw [← hw, Set.mem_ofPred, v.isPlaceOver_placeOver.abelianLift_artinAt_eq_one_iff,
    (cyclicClass_eq_zero_iff_norm (L := L) x).mpr ⟨.mk0 z hz_ne, rfl⟩, map_zero]

/-- The character χ kills the Artin symbol of the norm of every finite idele of the field L that it
cuts out. -/
@[simp]
lemma abelianLift_artinMap_adeleNorm (y : (𝔸f L)ˣ) :
    abelianLift χ (artinMap Γ (Units.map (adeleNorm K L) y)) = 1 := by
  rw [abelianLift_artinMap_eq_finprod, finprod_eq_one_of_forall_eq_one fun _ ↦
    abelianLift_artinAt_eq_one_of_mem_closure adeleNorm_mem_closure]

open _root_.NumberField.InfinitePlace _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.DiscreteModule _root_.MulSemiringAction _root_.Function

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinReciprocity
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Artin's reciprocity law and the sign law

Global reciprocity for a number field `K` with absolute Galois group `Γ`, on finite ideles.

## Overview of this theory

Class field theory, local duality and Hecke `L`-functions, in the cases that the proof uses. Here
`K` is a number field and `Γ` an absolute Galois group.

* `New.IsHeckeOfType.eulerProd_ne_zero`: for a Hecke character `ψ` of `K` whose infinity type is
  given by an integer at each infinite place, with `ψ ^ 2 ≠ 1`, and a finite set `S` of primes, the
  partial `L`-function `L^S(s, ψ)` is nonzero for real `s ≥ 1`.
* `New.IsLocalGalois.classOfInvariant_bijective`: for a henselian local field `k` of characteristic
  `0`, not necessarily complete, the map from `ℚ/ℤ` to `H²(Γ, k̄ˣ)` is bijective. So the Brauer
  group of `k` is `ℚ/ℤ`.
* `New.exists_comp_artinMap`: for totally complex `K`, a continuous homomorphism from the finite
  ideles `𝔸_fˣ` to a `T₁` group that is trivial on `Kˣ` factors continuously through `Art`.
* `New.card_mul_card_le_of_orthogonal`: let `k` be local with valuation ring `O`, `l` a prime with
  `#(O/l) = l ^ d`, and `M` a finite Galois module killed by `l ^ r`. Suppose `M` is fixed by a
  subgroup `Q` containing an `l`-power of every element. If groups of 1-cocycles `X` in
  `Hom(M, k̄ˣ)` and `W` in `M` are orthogonal under cup product, then `#X · #W ≤ #M ^ (2 + d)`.
* `New.RelationSetting.exists_card_cocycles_le`: let `K` be totally complex and `M` finite, killed
  by `ℓ ^ r`, unramified outside a finite set `S`, with local conditions at `S` that contain the
  coboundaries. Relations are equivariant homomorphisms from an open normal subgroup `U` to the dual
  of `M` that obey the reciprocity law at the primes split for `U`. If some element is central
  modulo `U`, fixes the roots of unity of `ℓ`-power order and fixes no nonzero vector, the number of
  relations is bounded from below by the number of Selmer cocycles and the local terms.

These replace local and global class field theory (finite ideles only, no Weil group), local Tate
duality and the Greenberg–Wiles formula (inequalities for cocycles; no perfect pairing, no dual
Selmer group), and the continuation of Hecke `L`-functions (infinity type given by integers, real
`s` only).

`Places` and `GaloisCohomology` give the setting. `Local` builds the invariant and the local Artin
map, and `LocalDuality` counts by Kummer theory and dévissage. In `Global`, prime densities from
`HeckeL` give the second inequality. This gives Chebotarev and, with Tate's index formula for
`S`-units, Albert–Brauer–Hasse–Noether. Norm and existence theorems come next. `GreenbergWiles`
counts cocycles by `S`-units and power residue reciprocity. `Grunwald`, `Avatar` and
`HeckeCharacter` hold applications. `New.exists_avatar` is in `Lib.PadicHodge.Characters`.

## This file

* `New.artin_reciprocity`: if the symbol `(ξ, x)` dies on an open subgroup containing the complex
  conjugations, the character `ξ` kills the Artin symbol of `x ∈ Kˣ`. This applies when `ξ` kills
  the conjugations (`New.abelianLift_artinMap_principalIdele_eq_one`) or `x` is totally positive
  (`New.artinMap_principalIdele_eq_one_of_isTotallyPositive`).
* `New.abelianLift_artinMap_principalIdele_eq_one_iff`: the sign law for characters nontrivial on
  all conjugations.

The case `K(μ_q)` is `New.artin_reciprocity_cyclotomic`. Characters `χ : New.QZChar Γ` are
continuous with values in `ℚ/ℤ`. `New.QZChar.abelianLift χ` is the induced map on the
abelianisation, written multiplicatively. `artinMap Γ (principalIdele x)` is the Artin symbol of the
finite idele of `x`. Only `Γ` is an explicit argument of `artinMap`; `ideleAt v` takes the component
at `v` of an idele. There are no components at the real places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K (Ω the fixed algebraic
  closure of ℚ; `EmbeddedNumberField K` puts the number field `K` inside Ω) as its Galois group,
  with open stabilisers.
* `New.cyclicClass`: The symbol (χ, w) = δχ ∪ w in H²(Γ, M) of a character χ : Γ → ℚ/ℤ and an
  invariant w; here M = Ωˣ (`New.unitsModule`), and `DiscreteUnits.ofBase` sends `x ∈ Kˣ` to an
  invariant of Ωˣ, and `resH2` restricts classes to a subgroup.
* `New.artinAt`: The local Artin map K_v^× → Γ^ab, through the decomposition group of the chosen
  valuation subring `New.placeOver v` over v.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Algebra _root_.IsCyclotomicExtension _root_.GRHReadable.New.Cohomology _root_.MulSemiringAction _root_.NumberField.HeightOneSpectrum _root_.Polynomial _root_.Valuation _root_.IsAlgClosed _root_.ZMod

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### The law in general -/

lemma abelianLift_add_eq_mul (χ ψ : QZChar Γ) :
    abelianLift (χ + ψ) = abelianLift χ * abelianLift ψ := by
  aesop

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
/-- The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular with
ones on the diagonal modulo the maximal ideal. -/
def proIwahori : Subgroup (GL n F) :=
  (residuePreimage
    (fun g : GL n F ↦ (∀ i j : n, j < i → v (g i j) < 1) ∧ ∀ i : n, v (g i i - 1) < 1)
    (unitriangular id (IsLocalRing.ResidueField 𝒪[F])) (by
      simp [apply_ite, Matrix.one_apply, mem_intGL_iff_det]
      grind)).toSubgroup

/-- The pro-`p` Iwahori subgroup is compact. -/
instance instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori : CompactSpace (proIwahori : Subgroup (GL n F)) :=
  isCompact_iff_compactSpace.mp isCompact_residuePreimage

/-! ### Eigenforms, eigenvectors and characters of the torus -/

variable {ρ} {t t' : n → Fˣ} {x : ρ}

/-! ### Membership in the pro-`p` Iwahori subgroup -/

omit [CompactSpace 𝒪[F]] in
/-- Let `M` be a square matrix over `F` whose entries are all integral, whose entries below the
diagonal have valuation `< 1`, and whose diagonal entries are `≡ 1` modulo the maximal ideal. Then
`M` is the underlying matrix of an element of `New.proIwahori`. In particular, such an `M` is
invertible. -/
lemma exists_proIwahori_coe_eq_of_residue_unitriangular (M : Matrix n n F)
    (hM_int : ∀ i j : n, v (M i j) ≤ 1) (hM_below : ∀ i j : n, j < i → v (M i j) < 1)
    (hM_diag : ∀ i : n, v (M i i - 1) < 1) :
    ∃ g ∈ proIwahori, g.val = M := by
  -- Lift `M` to a matrix over `𝒪[F]`. Its reduction is upper unitriangular, so of determinant `1`,
  -- and hence the determinant of the lift is a unit.
  let M₀ : Matrix n n 𝒪[F] := of fun i j ↦ ⟨M i j, hM_int i j⟩
  have h_residue_unitri (a b : n) (h_ba : b ≤ a) :
      (residue 𝒪[F]).mapMatrix M₀ a b = (1 : Matrix n n 𝓀[F]) a b := by
    rcases h_ba.lt_or_eq with h_lt | rfl
    · simpa [M₀, Matrix.one_apply, h_lt.ne'] using hM_below a b h_lt
    · simpa [M₀] using hM_diag b
  have h_det : residue 𝒪[F] M₀.det = 1 := by
    rw [RingHom.map_det, det_eq_one_of_unitriangular (lev := id) h_residue_unitri]
  have h_unit : IsUnit M₀.det := .of_map (residue 𝒪[F]) M₀.det (by simp only [h_det, isUnit_one])
  -- The lift `k` is invertible over `𝒪[F]`; its image in `GL_n(F)` has matrix `M`.
  let k : GL n 𝒪[F] := .mk'' M₀ h_unit
  exact ⟨GeneralLinearGroup.map 𝒪[F].subtype k, ⟨⟨k, rfl⟩, hM_below, hM_diag⟩, rfl⟩

omit [CompactSpace 𝒪[F]] in
/-- An invertible matrix lies in `New.proIwahori` exactly when all its entries are integral, its
entries below the diagonal lie in the maximal ideal, and its diagonal entries are `≡ 1` modulo the
maximal ideal. -/
@[local simp]
lemma mem_proIwahori :
    g ∈ proIwahori ↔
      (∀ i j : n, v (g i j) ≤ 1) ∧
      (∀ i : n, ∀ j < i, v (g i j) < 1) ∧
      ∀ i : n, v (g i i - 1) < 1 := by
  constructor
  · rintro ⟨hg_int, hg_tri⟩
    exact ⟨(mem_intGL.mp hg_int).left, hg_tri⟩
  · -- The entries alone suffice: the inverse is then integral too.
    rintro ⟨hg_entries, hg_below, hg_diag⟩
    obtain ⟨k, hk_mem, hk_val⟩ :=
      exists_proIwahori_coe_eq_of_residue_unitriangular g.val hg_entries hg_below hg_diag
    rwa [← Units.ext hk_val]

section

omit [CompactSpace 𝒪[F]]

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
/-- The diagonal entries of an element of the pro-`p` Iwahori subgroup have valuation `1`. -/
lemma v_diag_eq_one_of_mem_proIwahori (hg : g ∈ proIwahori) (j : n) : v (g j j) = 1 := by
  obtain ⟨-, -, hg_diag⟩ := mem_proIwahori.mp hg
  simpa using v.map_one_add_of_lt (hg_diag j)

/-! ### Decompositions -/

/-- Row reduction from the last row upwards, for `g` in `GL n F`, where `n` is a finite linearly
ordered index type and `F` is a field with a `ℤᵐ⁰`-valued valuation `v`. For every set s of rows
there is m with g m⁻¹ upper unitriangular, m in the pro-`p` Iwahori subgroup `proIwahori` if g is,
and a pivot column p i for each row i in s: the pivot is non-zero, it is the first entry of largest
valuation in its row, and m vanishes above it. -/
lemma exists_row_reduction (g : GL n F) (s : Finset n) :
    ∃ m : GL n F,
      g / m ∈ unitriangular id F ∧
      (g ∈ proIwahori → m ∈ proIwahori) ∧
      ∃ p : n → n, ∀ i ∈ s,
        m i (p i) ≠ 0 ∧
        (∀ l : n, v (m i l) < v (m i (p i)) ∨ v (m i l) = v (m i (p i)) ∧ p i ≤ l) ∧
        ∀ r < i, m r (p i) = 0 := by
  -- Induct on s, adding a row a above all rows of s.
  induction s using Finset.induction_on_min with
  | empty => exact ⟨g, by simp, fun hg ↦ hg, id, nofun⟩
  | insert a s ha ih =>
    obtain ⟨m, hm_tri, hm_K, p, hp⟩ := ih
    -- The pivot of row a: the first column j where the valuation is largest.
    obtain ⟨j, hj⟩ : ∃ j : n, ∀ l : n, v (m a l) < v (m a j) ∨ v (m a l) = v (m a j) ∧ j ≤ l := by
      have h_nonempty : Nonempty n := ⟨a⟩
      simpa [Prod.Lex.le_iff] using Finite.exists_max fun l ↦ toLex (v (m a l), OrderDual.toDual l)
    have h_max (l : n) : v (m a l) ≤ v (m a j) := by grind
    -- The pivot is non-zero, as otherwise row `a` vanishes.
    have h_pivot : m a j ≠ 0 := fun h_zero ↦
      m.det_ne_zero (det_eq_zero_of_row_eq_zero a fun l ↦ by simpa [h_zero] using h_max l)
    -- The row operation e subtracts multiples of row a from the rows above it, clearing column j.
    let col (r : n) : F := if r < a then -m r j / m a j else if r = a then 1 else 0
    have h_det_unit : IsUnit (updateCol 1 a col).det := by simp [col, ← cramer_apply]
    let e : GL n F := .mk'' (updateCol 1 a col) h_det_unit
    have he_tri : e ∈ unitriangular id F := by
      simp [e, col, updateCol_apply, Matrix.one_apply]
      grind
    have he_mul (r l : n) :
        (e * m) r l = if r < a then m r l - m r j / m a j * m a l else m r l := by
      simp [e, col, updateCol_apply, mul_apply, Finset.sum_ite, Finset.filter_eq', Matrix.one_apply]
      grind
    have he_mem (hg : g ∈ proIwahori) : e ∈ proIwahori := by
      obtain ⟨hm_int, -, -⟩ := mem_proIwahori.mp (hm_K hg)
      -- For m in `proIwahori` the pivot has valuation 1: it is the largest in row `a`, which
      -- has valuation 1 on the diagonal and at most 1 elsewhere.
      have h_pivot_one : v (m a j) = 1 := le_antisymm (hm_int a j)
        ((v_diag_eq_one_of_mem_proIwahori (hm_K hg) a).ge.trans (h_max a))
      -- So the multiples `-m r j / m a j` in column `a` of `e` are integral.
      simp [e, col, updateCol_apply, apply_ite v, Matrix.one_apply]
      grind [div_one, zero_le, one_pos]
    refine ⟨e * m, ?_, fun hg ↦ mul_mem (he_mem hg) (hm_K hg), Function.update p a j, ?_⟩
    · rw [div_mul_eq_div_div_swap]
      exact div_mem hm_tri he_tri
    · intro i hi
      rcases Finset.mem_insert.mp hi with h_eq | hi_s
      · -- the new row `a` is unchanged by `e`, and `e` clears column `j` above it
        have h_row (l : n) : (e * m) a l = m a l := by simp [he_mul]
        simp only [h_eq, Function.update_self, h_row]
        refine ⟨h_pivot, hj, fun r hr ↦ ?_⟩
        rw [he_mul, ite_eq_left hr, div_mul_cancel₀ _ h_pivot, sub_self]
      · -- a row `i` of `s` lies below `a`, so it and its pivot are unchanged
        have h_a_lt : a < i := ha i hi_s
        have h_row (l : n) : (e * m) i l = m i l := by simp [he_mul, lt_asymm h_a_lt]
        obtain ⟨hp_ne, hp_first, hp_above⟩ := hp i hi_s
        simp only [Function.update_of_ne h_a_lt.ne', h_row]
        refine ⟨hp_ne, hp_first, fun r hr ↦ ?_⟩
        -- above row `i`, `e` subtracts multiples of row `a`, which is zero in column `p i`
        rw [he_mul, hp_above r hr, hp_above a h_a_lt, mul_zero, sub_zero, ite_self]

/-! ### Conjugation by the torus and the operators `U_t` -/

/-- Let `g : GL n F` lie in the pro-`p` Iwahori subgroup `I₁` and be block triangular for the
valuations of the diagonal `t`: the entry `g i j` vanishes when `v (t j) < v (t i)`. Then
`diag(t) * g * diag(t)⁻¹` lies in `I₁`. -/
lemma diagGL_conj_mem_proIwahori (hg : g ∈ proIwahori)
    (hg_tri : (g : Matrix n n F).BlockTriangular fun i : n ↦ v (t i : F)) :
    diagGL t * g * (diagGL t)⁻¹ ∈ proIwahori := by
  -- Conjugation multiplies the entry `(i, j)` by `t i * (t j)⁻¹`. By `hg_tri` the entry is zero
  -- unless `v (t i) ≤ v (t j)`, and then its valuation is at most that of `g i j`.
  have h_entry (i j : n) :
      (diagGL t * g * (diagGL t)⁻¹) i j = (t i : F) * g i j * (t j : F)⁻¹ := by simp [← map_inv]
  have h_v_le (i j : n) : v ((diagGL t * g * (diagGL t)⁻¹) i j) ≤ v (g i j) := by
    rw [h_entry]
    rcases lt_or_ge (v (t j : F)) (v (t i : F)) with h_lt | h_ge
    · simp [hg_tri h_lt]
    · have h_ratio : v (t i : F) * (v (t j : F))⁻¹ ≤ 1 := mul_inv_le_one_of_le₀ h_ge zero_le
      calc v ((t i : F) * g i j * (t j : F)⁻¹) = v (g i j) * (v (t i : F) * (v (t j : F))⁻¹) := by
            rw [map_mul, map_mul, map_inv₀, mul_comm (v (t i : F)), mul_assoc]
        _ ≤ v (g i j) := mul_le_of_le_one_right' h_ratio
  obtain ⟨hg_int, hg_below, hg_diag⟩ :
      (∀ i j : n, v (g i j) ≤ 1) ∧ (∀ i : n, ∀ j < i, v (g i j) < 1) ∧ ∀ i : n, v (g i i - 1) < 1 :=
    mem_proIwahori.mp hg
  refine mem_proIwahori.mpr ⟨fun i j ↦ (h_v_le i j).trans (hg_int i j),
    fun i j hji ↦ (h_v_le i j).trans_lt (hg_below i j hji), fun i ↦ ?_⟩
  -- the diagonal entries are unchanged
  rw [h_entry, mul_right_comm, mul_inv_cancel₀ (t i).ne_zero, one_mul]
  exact hg_diag i

/-- Let `n` be a finite linearly ordered index type and `F` a field with a `ℤᵐ⁰`-valued valuation.
For a dominant diagonal `t` and an upper unitriangular `g : GL n F` in the pro-`p` Iwahori subgroup
`I₁`, the conjugate `diag(t) * g * diag(t)⁻¹` lies in `I₁`. -/
lemma conj_unitriangular_mem_proIwahori (ht : t ∈ dominantTorus)
    (hu : g ∈ unitriangular id F ⊓ proIwahori) :
    diagGL t * g * (diagGL t)⁻¹ ∈ proIwahori := by
  obtain ⟨hg_tri, hg_mem⟩ := Subgroup.mem_inf.mp hu
  -- As `t` is dominant, an upper unitriangular `g` is block triangular for the valuations of `t`.
  refine diagGL_conj_mem_proIwahori hg_mem fun i j h_lt ↦ ?_
  have h_ji : j < i := ht.reflect_lt h_lt
  simpa [Matrix.one_apply_ne h_ji.ne'] using hg_tri i j h_ji.le

end

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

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

end
end GRHReadable
end


