-- Prove2me | Definitions.hex_50.hex_11.Def_GRHReadableT021
-- name    : GRHReadableT021
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:24:25.647149+00:00
-- url     : https://prove2.me/theorems/50116bbb-3572-5aa8-b23d-a473f61694d5
-- title:
--   Definitions bundle GRHReadableT021 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 136 declarations of that development: 40 definitions, 5 inductive types or structures, 14 instances and 77 theorems. The definitions and types are `GRHReadable.New.Variety.Comparison.IsBijectiveOn`, `GRHReadable.New.Variety.CrysTest.restrictScalars`, `GRHReadable.New.Variety.CutsOutLocus.IsHomogeneousSolution`, `GRHReadable.New.Variety.EtaleChart.comap`, `GRHReadable.New.Variety.EtaleChart.univPoint`, `GRHReadable.New.Variety.HasBaseChange.precompₗ`, `GRHReadable.New.Variety.HasBaseChange.tensoredSeq`, `GRHReadable.New.Variety.HasCoveringPoints`, `GRHReadable.New.Variety.HasFlatBaseChange`, `GRHReadable.New.Variety.IdealFamily`, `GRHReadable.New.Variety.IdealFamily.toZerosCoeff`, `GRHReadable.New.Variety.IdealFamily.whisker`, `GRHReadable.New.Variety.IdealFamily.zerosCoeff`, `GRHReadable.New.Variety.IsAffinelyCovered`, `GRHReadable.New.Variety.IsChartCovered`, `GRHReadable.New.Variety.IsCompletionBijective`, `GRHReadable.New.Variety.IsNullFamily`, `GRHReadable.New.Variety.PointsIn`, `GRHReadable.New.Variety.PointsIn.map`, `GRHReadable.New.Variety.ThetaNull.IsChartPresentation`, `GRHReadable.New.Variety.ThetaNull.IsCutOut`, `GRHReadable.New.Variety.ThetaNull.IsCutOutAt`, `GRHReadable.New.Variety.ThetaNull.cofactorForm`, `GRHReadable.New.Variety.ThetaNull.imageMod`, `GRHReadable.New.Variety.ThetaNull.leadingExponents`, `GRHReadable.New.Variety.freeAb.prod`, `GRHReadable.New.Variety.moduleCompletion`, `GRHReadable.New.Variety.offDiagonal`, `GRHReadable.New.Variety.offPoints`, `GRHReadable.New.Variety.partialSums`, `GRHReadable.New.Variety.permutedPairs`, `GRHReadable.New.Variety.relFreeAb.prod`, `GRHReadable.New.Variety.relFreeAb.restrict`, `GRHReadable.New.Variety.relationLocus`, `GRHReadable.New.Variety.sectionLift`, `GRHReadable.New.Variety.unimodular`, `GRHReadable.New.charRep`, `GRHReadable.New.classInner`, `GRHReadable.New.cocycleKer`, `GRHReadable.New.countError` and 5 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Hecke.Basic`, `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.Places.DecompositionCompletion`, `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Etale.DenseSubfunctors`, `Lib.Cohomology.Etale.RelativeChains`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.Cohomology.Hodge.Site`, `Lib.Cohomology.LerayHirsch`, `Lib.Cohomology.PointClass.NoetherNormalization`, `Lib.Cohomology.TorsionTheories`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Algebra.CohomologyBaseChange`, `Lib.General.Analysis.HolomorphicIntegrals`, `Lib.General.Geometry.EtaleCharts`, `Lib.General.Geometry.PointsOfProperSchemes`, `Lib.General.Groups.CharacterTheory`, `Lib.PadicComparison.Completion`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.PadicComparison.HodgeTate.ExtCocycles`, `Lib.PadicHodge.Kisin.Charts`, `Lib.Shimura.AbelianScheme.IsogenyFlatness`, `Lib.Shimura.AbelianScheme.Pairings`, `Lib.Shimura.AbelianScheme.TangentCoordinates`, `Lib.Shimura.ThetaModuli.FlatClosure`, `New.Reduction.Zeros.PrimeError`, `New.Reduction.Zeros.PrimeNumberTheorem`.
--
--   **Imports.** It imports the bundles `GRHReadableT005`, `GRHReadableT006`, `GRHReadableT007`, `GRHReadableT008`, `GRHReadableT009`, `GRHReadableT010`, `GRHReadableT011` and `GRHReadableT012` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT026`, `GRHReadableT029`, `GRHReadableT030` and `GRHReadableT031`; the statement `GRHReadable.New.LFunction_ne_zero_of_primeRemainder_le`; the proof of `GRHReadable.New.LFunction_ne_zero_of_primeRemainder_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_7f.hex_8c.Def_GRHReadableT005
import Definitions.hex_35.hex_dd.Def_GRHReadableT006
import Definitions.hex_50.hex_47.Def_GRHReadableT007
import Definitions.hex_8a.hex_89.Def_GRHReadableT008
import Definitions.hex_58.hex_ea.Def_GRHReadableT009
import Definitions.hex_e9.hex_bc.Def_GRHReadableT010
import Definitions.hex_45.hex_22.Def_GRHReadableT011
import Definitions.hex_e3.hex_b5.Def_GRHReadableT012

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Level spaces, Hecke operators, stabilisers and class sums

For an abstract group `G` with subgroups `Γ`, `K`, `H` and a representation `π` over a commutative
semiring, this file defines the level space of `K`, Hecke operators and weighted class sums over
`Γ \ G / K`. The Hecke operator `New.heckeFun π K f = ∑ f(g) π(g)` sums over chosen representatives
`g` of `G ⧸ K` and is applied to vectors fixed by `K`. When `f (g * k) = f g` for `k ∈ K` and `v` is
such a vector, the term `f g • π g v` depends only on the coset `g K`. The file proves that, under
this condition, the value at `v` does not depend on the choice of representatives.

## Main definitions and results

* `New.levelSpace`: the vectors on which `K` acts through a character `χ`.
* `New.heckeFun`, `New.heckeCoset`: the operator `∑ f(g) π(g)` over chosen representatives of
  `G / K`, and its value on the indicator function of a double coset `K g K`.
* `New.classAut`, `New.classSum`: the stabiliser `Γ ∩ g K g⁻¹`, and the sum over `Γ \ G / K`
  weighted by the inverse orders of the stabilisers.
* `New.relIndex_mul_measure_inf`, `New.measure_inter_eq_inv_relIndex`: for `K` compact and `H` open,
  the volume of `H ∩ K` times the index `[K : H ∩ K]` is the volume of `K`.
* `New.heckeFun_eq_sum`, `New.heckeFun_eq_sum_pullback`: on a vector fixed by `K`, the sum over any
  other system of representatives.
* `New.heckeFun_heckeFun`: on a vector fixed by `K`, the composite of two operators is the operator
  of a convolution.

## Relation to the literature

Known; see `Lib.Adelic.Hecke.ClassSums` for sources.
-/

noncomputable section

namespace New

/-!
## Level spaces, Hecke operators, class sums and volumes

The sums are Mathlib's `finsum`, which is zero when the support is infinite. Since `Nat.card` of an
infinite group is zero, a class with infinite stabiliser has weight zero.
-/

section HeckeDefs

open _root_.DoubleCoset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.IsLocallyConstant

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

variable {A G W} (π : Representation A G W) (Γ K H : Subgroup G)

/-- The Hecke operator of the double coset KgK: the sum of π(h) over chosen representatives h of
the cosets hK in KgK (zero if there are infinitely many). -/
def heckeCoset (g : G) : Module.End A W := heckeFun π K ((doubleCoset g K K).indicator 1)

/-! ### Open and compact subgroups of a topological group -/

end HeckeDefs

/-!
## Coset sums, transport and composition of Hecke operators

* `New.heckeFun_comp`, `New.heckeFun_comp_inv_mul`: transport of `New.heckeFun` along a group
  homomorphism, and its behaviour under left translation.
* `New.heckeFun_mem_levelSpace`: when the image under an operator lies in a level space.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace New

open _root_.Submodule _root_.DistribMulAction

variable {R G M H N : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)
  [Group H] [TopologicalSpace H] [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [DiscreteTopology N] {ρ' : Representation R H N} (φ : H →ₜ* G) (u : M →ₗ[R] N)
  (h : ∀ (g : H) (m : M), u (ρ (φ g) m) = ρ' g (u m) := by bound)

variable {ρ}

/-! ### Maps induced by a compatible pair -/

/-! ### Representations given by a homomorphism -/

/-- For an `R`-module `M` and a character `χ : G →* Rˣ`, the representation of `G` on `M` in which
`g` acts as the scalar `χ g`. -/
def charRep (M : Type*) [AddCommGroup M] [Module R M] (χ : G →* Rˣ) : Representation R G M :=
  actionRep R M ((Units.coeHom R).comp χ)

end New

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
-- module Solutions.GRHReadable.Lib.General.Algebra.AdicCompletion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adic completeness: p-adic tools, extension by continuity, topological bases

This file collects tools on adic completeness over a commutative ring. It covers normed fields over
`ℚ_[p]`, divisibility by powers of an element `π`, maps of adic completions, monoid actions by ring
endomorphisms, extension of linear maps by adic continuity, and topological bases. In the results on
topological bases, `I` is an ideal of `S`, often `I = (p, z)`, and `M` is an `S`-module. For
`c : New.Lift.AdicBasis I M`, the `c.b i` are its vectors and the `c.coord i` its coordinate forms.

## Main definitions and results

* `New.shiftDiff`: the operator `(x_j) ↦ (x_j - π x_{j+1})` on sequences. By
  `New.isPrecomplete_of_shiftDiff_surjective`, if it is onto for `π = x` and for `π = y`, then
  `(x, y)`-adic Cauchy sequences converge.
* `New.Adic.ringHom_ext_of_approx`: two ring maps `F`, `G` from `A` to a `p`-adically separated ring
  are equal if every element of `A` is congruent, modulo each power of `p`, to an element on which
  they agree.
* `New.adicMap`: a ring map that carries `I` into `J` induces a map of adic completions.
* `New.exists_adic_extension`: a linear map `g` into an `I`-adically complete module extends along a
  map `β` with dense image, if `β f ∈ I ^ (n + n) • ⊤` implies `g f ∈ I ^ n • ⊤` for all `n`.
* `New.Lift.exists_adicBasis`: an `I`-adic topological basis of `M` over `S` exists when
  `I = (p, z)` is maximal, `S` is `I`-adically complete, `p` is zero or injective on `M`, and `z` is
  injective on `M / p M`. It may be taken to contain given vectors independent modulo `I M`.
* `New.free_finite_of_rank_le`: over a ring `S` that is complete for a maximal ideal `(p, z)`, a
  separated module of finite rank on which `p, z` behave as a regular sequence (or `p = 0` and `z`
  is regular) is finite and free. The proof uses the topological basis of
  `New.Lift.exists_adicBasis`.

Notions of this file:
* `New.Lift.AdicBasis`: a topological basis of `M` over `S` for the `I`-adic topology: vectors `b i`
  whose finite combinations are dense, with linear forms `coord i` on `M` that read off the
  coefficients of a finite combination.

## Relation to the literature

Known; see `Lib.PadicComparison.Completion` for sources.
-/

noncomputable section

/-!
## p-adic normed fields and divisibility by powers of π

* `New.PadicField`: normed fields over `ℚ_[p]`. `New.norm_p_eq_inv` gives the norm of `p` there,
  and `Nat.Coprime.norm_natCast_eq_one` that of natural numbers prime to `p`.
* `New.valRingCp`: the ring of integers of `ℂ_p`, a valuation ring with fraction field `ℂ_p`.
* `New.pow_dvd_of_map`, `New.smodEq_span_pow_iff_dvd`, `New.eq_of_forall_pow_dvd_sub`,
  `New.isUnit_of_dvd_sub`: divisibility by powers of `π`, and its use in `π`-adically separated or
  complete rings.
-/

namespace New

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Padic

/-! ### Normed fields over `ℚ_[p]` -/

export PadicIso (ιℓ)

export PadicPlace (ιₚ)

variable {R : Type*} (N : Type*) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R}
  {p n : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [PadicField F p] {S : Type*} [CommRing S]

instance instFlatSubtypePadicComplexMemSubringValRingCp : Module.Flat (valRingCp p) ℂ_[p] :=
  IsLocalization.flat ℂ_[p] (nonZeroDivisors (valRingCp p))

/-! ### Divisibility by powers and adic completeness -/

end New

/-! ## Ring maps to a p-adically separated ring that agree on a dense set -/

/-! ## Finite freeness from a bound on the rank -/

/-!
## The subgroup nX of multiples and the p-adic filtration

`New.Period.nsmulRange n X` is the subgroup `n X` of an abelian group `X`.
-/

/-!
## Approximation and membership through the coordinates of a basis

* `New.Lift.AdicBasis.mem_of_coord`, `New.Lift.AdicBasis.eq_zero_of_coord`: a submodule
  containing `I ^ n A` contains `y` if it contains every `c.coord i y • c.b i`. If `A` is
  `I`-adically separated, an element with all coordinates zero is zero.
-/

/-!
## Successive approximation in complete modules

* Two instances: `New.shiftDiff π` is injective on a `π`-adically separated module and surjective on
  a `π`-adically complete one.
* `New.exists_eq_pow_mul_of_not_forall_dvd`: an element that is not divisible by all powers of `π`
  is `π ^ n * c` with `c` not divisible by `π`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.KummerCyclicClasses
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Additive maps from a finite group `A` to `Ωˣ` (written additively) form a finite set. -/
instance instFiniteAddMonoidHomDiscreteUnits [Finite A] : Finite (A →+ DiscreteUnits Ω) :=
  .of_equiv (Multiplicative A →* Ωˣ) toMultiplicativeLeft.symm

variable {Γ}
  (W : DiscreteModule S Γ) (M : DiscreteModule R Γ) (N : DiscreteModule R' Γ) (b : A →+ B →+ C)

/-! ### Annihilators -/

/-- For a biadditive pairing b : A × B → C and a subgroup L of A, the subgroup of y in B with
b(x, y) = 0 for all x in L. -/
def pairingAnnihilator (L : AddSubgroup A) : AddSubgroup B :=
  (b.comp (AddSubgroup.subtype L)).flip.ker.copy {y : B | ∀ x ∈ L,
    b x y = 0} (by aesop (add simp ext_iff))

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
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCompletion
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- For x : G → M with the cocycle relation c : x(gk) = x(g) + a(g)x(k), where a : G → R is a
monoid homomorphism, the subgroup of the g with x(g) = 0. -/
def cocycleKer [Monoid R] [DistribMulAction R M] (a : G →* R)
    (c : ∀ g k : G, x (g * k) = x g + a g • x k) : Subgroup G :=
  Subgroup.ofDiv (x ⁻¹' {0})
    -- `x 1 = x 1 + x 1` gives `x 1 = 0`
    ⟨1, by simpa using c 1 1⟩
    -- `x g = x (g * k⁻¹) + a (g * k⁻¹) • x k`, with `x g = 0` and `x k = 0`
    (fun g (hg : x g = 0) k (hk : x k = 0) ↦ by simpa [hg, hk, eq_comm] using c (g * k⁻¹) k)

variable [Ring R] [Module R M]

/-- Sah's lemma. Let x : G → M satisfy the cocycle relation c : x(gk) = x(g) + a(g)x(k), with
scalars a(g) in the ring R. If x vanishes at (γg)⁻¹(gγ), then (a(γ) − 1)x(g) = (a(g) − 1)x(γ). -/
lemma sah (c : ∀ g k : G, x (g * k) = x g + a g • x k) (γ g : G)
    (h_zero : x ((γ * g)⁻¹ * (g * γ)) = 0) : (a γ - 1) • x g = (a g - 1) • x γ := by
  -- The hypothesis gives `x (g * γ) = x (γ * g)`; expand both sides by the cocycle rule.
  have h_comm : x (g * γ) = x (γ * g) := by
    rw [← mul_inv_cancel_left (γ * g) (g * γ), c, h_zero, smul_zero, add_zero]
  have h_expand : x g + a g • x γ = x γ + a γ • x g := by
    rw [← c g γ, ← c γ g, h_comm]
  rw [sub_smul, sub_smul, one_smul, one_smul, sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using h_expand.symm

/-- Let x : G → M satisfy the cocycle relation c : x(gk) = x(g) + a(g)x(k), with scalars a(g) in
the ring R. If a(g) fixes x(γ⁻¹), then x(γgγ⁻¹) = a(γ)x(g). -/
lemma cocycle_conj_eq_smul (c : ∀ g k : G, x (g * k) = x g + a g • x k) {g γ : G}
    (h_fix : a g • x γ⁻¹ = x γ⁻¹) : x (γ * g * γ⁻¹) = a γ • x g := by
  -- Expand `x (γ * (g * γ⁻¹))` by the cocycle relation twice; `a g` fixes `x γ⁻¹`.
  have h_expand : x (γ * g * γ⁻¹) = x γ + a γ • x g + a γ • x γ⁻¹ := by
    rw [mul_assoc, c γ (g * γ⁻¹), c g γ⁻¹, h_fix, smul_add, add_assoc]
  -- `x γ + a γ • x γ⁻¹ = x (γ * γ⁻¹) = x 1`, which vanishes.
  have h_one : x γ + a γ • x γ⁻¹ = 0 := by
    grind [smul_add, mul_assoc, mul_inv_cancel, c 1 g, c 1 γ⁻¹, c γ γ⁻¹]
  rw [h_expand, add_right_comm, h_one, zero_add]

end DecompositionLocal

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cohomology of functors as Ext: test rings, points, functoriality, coefficients

Fix a category `C` of test objects and a coefficient functor `F : C ⥤ Ab`. A space is a functor
`Y : C ⥤ Type 1`, and its cohomology is `New.Variety.H N F n = Extⁿ(N, F)` with `N = ℤ[Y]`, computed
in the category `New.Variety.AbFunctor C` of functors `C ⥤ Ab`. Here `H.map` is pull-back in `N` and
`H.push` is push-forward in `F`. In the main case `C` is the category of test rings, a scheme is
replaced by its functor of points, and `F` sends `A` to the locally constant functions `Spec A → Λ`
for an abelian group `Λ`. The file proves stability properties of test rings, formal functoriality
of `H` and the additive Yoneda lemma, and it fixes vocabulary for fixed point formulas and
congruence relations with Frobenius.

## Main definitions and results

* `New.Variety.H N F n = Extⁿ(N, F)` and `New.Variety.freeAb` (the functor `Y ↦ ℤ[Y]`), with
  pull-back `New.Variety.H.map` in `N` and push-forward `New.Variety.H.push` in `F`.
* `New.Variety.IsCohomEquiv F α`: `α` is bijective on all `Extⁿ(-, F)`.
  `New.Variety.IsCohomDense F U`: the subfunctor `U` gives such an equivalence over every point
  `New.Variety.pointMap y`.
* `New.Variety.IsTest`, `New.Variety.TestRing`: test rings and their category. A test ring is
  reduced and absolutely integrally closed, and divisibility in it is total after a partition by an
  idempotent.
* `New.Variety.locConstCoeff`, `New.Variety.TestCohomology.map`: the coefficients A ↦ {locally
  constant Spec A → Λ} on test rings, and pull-back on cohomology.
* `New.Variety.IsTest.pi`, `New.Variety.IsTest.localization`, `New.Variety.IsTest.quotient`:
  products, localisations and quotients by radical ideals of test rings are test rings.
* `New.Variety.H.dimension_shift_induction`: induction on classes by dimension shifting. Identities
  between maps of `Ext` groups are checked in degree zero and on connecting maps.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosed`: A is absolutely integrally closed: every monic polynomial
  over A of positive degree has a root in A.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.Cohomology.WoodsHole` for sources.
-/

noncomputable section

/-!
## Cohomology as Ext, comparisons and Zariski descent

* `New.Variety.Comparison`: a comparison of two theories, with the induced map
  `New.Variety.Comparison.pull`.
* `New.Variety.HasPartitions` and `New.Variety.HasZariskiDescent`: for tests with rings `ι A`,
  cutting along idempotents, and Zariski descent (a subfunctor that holds near every maximal ideal,
  `New.Variety.IsZariskiLocallyTop`, is dense).
-/

/-!
## Test rings, functors of points and locally constant coefficients

* `New.Variety.PointFunctor`, `New.Variety.pointsToBase`: spaces, and the map from the functor of
  points of a scheme over Spec R to h_R.
-/

/-!
## Module coefficients and points of an `R`-scheme in `k`-algebras

* `New.Variety.algPoints`: a scheme `X` over `R` gives the functor `A ↦ X(A)` on commutative
  `k`-algebras.
-/

/-!
## Tangent polynomials at coincidences and congruence relations

Maps `W ⟶ Z` of schemes over `R` are described through points with values in rings:
`New.Variety.PointsIn X A` is `X(A)`. A tangent vector at `y ∈ W(k)` is a point of `W(k[ε])` over
`y`.

* `New.Variety.IsTangentPoly`: a polynomial `P` with `P t = P 0 * det (1 - t (dc)⁻¹ du)` at a
  coincidence `c y = u y`.
* `New.Variety.IsNullFamily`: the local terms of a fixed point formula for a linear combination of
  maps add up to zero in weight `h`.
* `New.Variety.CongruenceRelation`: a congruence relation between maps and Frobenius powers modulo
  `𝔭`.
-/

section LocalTerms

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommAlgCat _root_.TrivSqZeroExt _root_.Module

namespace New.Variety

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsCentralScalar k M] {R : CommRingCat} [Algebra R k]
  {Z W : Over (Spec R)} {A B : CommAlg k} (c : W ⟶ Z)

/-- The points X(A) of a scheme X over Spec R with values in the k-algebra A, that is, the
morphisms Spec A → X over Spec R. -/
abbrev PointsIn (X : Over (Spec R)) (A : CommAlg k) : Type 1 := algPointsOf k R X A

/-- For a k-algebra homomorphism φ: A → B and a point y in W(A), the point in W(B) obtained by
composing y with Spec φ. -/
noncomputable abbrev PointsIn.map (φ : A ⟶ B) : PointsIn W A → PointsIn W B :=
  (algPointsOf k R W).map φ

/-- The formal sum `∑ a_i [u_i]` of maps `u_i : W ⟶ Z` is null in weight `h`, for tangent
polynomials of rank `d`: for every `c : W ⟶ Z`, let `S` be the set of coincidences `(i, y)` with
`a_i ≠ 0`, `y ∈ W(k)` and `c(y) = u_i(y)`. If each `(i, y)` in `S` is given a tangent polynomial
`P (i, y)` of rank `d` of `c, u_i` at `y` (`New.Variety.IsTangentPoly`) with `P(1) ≠ 0`, then `S`
is finite and the sum over `S` of `a_i · (coefficient of degree h of P) / P(1)` is zero. -/
def IsNullFamily {k I : Type} [Field k] [Algebra R k] (u : I → (W ⟶ Z)) (a : I →₀ k) (d h : ℕ) :
    Prop :=
  ∀ c : W ⟶ Z,
    -- the pairs of an index `i` with `a i ≠ 0` and a `k`-point where `c` and `u i` agree
    let S : Set (Σ _ : a.support, PointsIn W (CommAlgCat.of k k)) :=
      {y | y.snd.down ≫ c = y.snd.down ≫ u y.fst}
    ∀ P : (Σ _ : a.support, PointsIn W (CommAlgCat.of k k)) → Polynomial k,
      (∀ y ∈ S,
        IsTangentPoly d ((algPoints k R).map c) ((algPoints k R).map (u y.fst)) y.snd (P y) ∧
        (P y).eval 1 ≠ 0) →
      S.Finite ∧ ∑ᶠ y ∈ S, a y.fst * (P y).coeff h / (P y).eval 1 = 0

end New.Variety

end LocalTerms

/-!
## Additive Yoneda and objectwise exactness for functors to abelian groups

* `New.Variety.freeAb.desc`, `New.Variety.freeAb.hom_ext`: maps out of ℤ[Y] are natural families
  of elements indexed by the points of `Y`.
* `New.Variety.homReprEquiv`: the additive Yoneda lemma; it follows that ℤ[h_A] is projective.
* `New.Variety.exact_of_app`, `New.Variety.shortExact_of_app`: exactness is checked objectwise.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

variable {C C' C'' : Type 1} [Category C] [Category C'] [Category C'']
  {F G N : AbFunctor C} {F' G' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {Y E : C ⥤ Type 1}
  {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} (c : Comparison F F') {A : C} {B : C'}
  (u : Y' ⟶ c.functor ⋙ reprBy A)

/-! ### Bijective comparisons and representable functors -/

namespace Comparison

variable {c} {c' : Comparison F' F''} {α : N' ⟶ c.functor ⋙ N} {α' : N'' ⟶ c'.functor ⋙ N'}

/-- Let `γ : F ⟶ G` and `γ' : F' ⟶ G'` be isomorphisms of coefficient functors. Let
`β : c.functor ⋙ G ⟶ G'` satisfy `β ∘ γ = γ' ∘ c.coeffHom`. Then `c` is bijective along `α` in all
degrees if and only if the comparison `(c.functor, β)` from `G` to `G'` is. -/
lemma isBijective_iff_of_coeff_iso {β : c.functor ⋙ G ⟶ G'} (γ : F ⟶ G) (γ' : F' ⟶ G') [IsIso γ]
    [IsIso γ'] (w : whiskerLeft c.functor γ ≫ β = c.coeffHom ≫ γ') :
    c.IsBijective α ↔ IsBijective ⟨c.functor, β⟩ α := by
  -- the two comparisons differ by the maps induced by `γ` and `γ'`, which are bijective
  simp [IsBijective, bijective_iff_of_comm_sq (c.pull_push β γ γ' w _), push_bijective_of_isIso]

attribute [instance] subsingleton_of_projective

end Comparison

end BijectiveComparisons

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.DenseSubfunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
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

/-!
## Closed classes of functors

Properties of closed classes of functors C → Ab (`New.Variety.IsClosedClass`), used to prove a
property of ℤ[Y] for many set-valued functors Y by cutting them up.
-/

section ClosedClasses

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ShortComplex _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.ShortComplex.Splitting _root_.Equiv

namespace New.Variety

variable {C : Type 1}
  {D : Type _} [Category C] [Category D]
  {P : AbFunctor C → Prop} {E Y : C ⥤ Type 1}

/-- If P is a closed class of functors C → Ab and Φ is an exact functor from functors D → Ab to
functors C → Ab, then the class of all N with Φ(N) in P is closed. -/
lemma IsClosedClass.comap (h : IsClosedClass P) (Φ : AbFunctor D ⥤ AbFunctor C) [IsExactFunctor Φ] :
    IsClosedClass fun N : D ⥤ Ab ↦ P (Φ N) := by
  -- `Φ` sends zero functors to zero functors and short exact sequences to short exact sequences
  obtain ⟨h_zero, h_ses⟩ : (∀ N : AbFunctor C, 𝟙 N = 0 → P N) ∧
      ∀ S : ShortComplex (AbFunctor C), ShortExact S → P S.X₁ → (P S.X₂ ↔ P S.X₃) := h
  refine ⟨fun N hN ↦ h_zero (Φ N) ?_, fun S hS ↦ h_ses (S.map Φ) (hS.map_of_exact Φ)⟩
  rw [← Φ.map_id, hN, Φ.map_zero]

end New.Variety

end ClosedClasses

namespace New.Variety

/-!
## Relations among pull-backs from the relation locus

For finitely many maps `f i : W ⟶ Y` of set-valued functors and integers `c i`,
`New.Variety.relationLocus c f` is the subfunctor of the points `x` of `W` at which the formal sum
`∑ c i [f i x]` vanishes. If its inclusion into `W` is an equivalence for `F`, the same relation
holds among the pull-backs along the `f i` on cohomology.
-/

section Relations

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Preadditive _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor

variable {C : Type _} [Category C] {Y W : C ⥤ Type 1} {F} {n : ℕ} {ι : Type _} [Fintype ι]
  (c : ι → ℤ) (f : ι → (W ⟶ Y))

/-- For finitely many f_i: W → Y and integers c_i, the subfunctor of W of the points x ∈ W(A) with ∑
c_i [f_i(x)] = 0 in ℤ[Y(A)], expressed by `New.Variety.Cancels`. -/
def relationLocus : Subfunctor W :=
  Subfunctor.mk (fun A ↦ {x : W.obj A | Cancels c fun i ↦ f i A x}) fun _ _ hx ↦
    hx.mono fun _ ↦ by simp_all

/-- On the relation locus, the sum `∑ c i • ℤ[f i]` vanishes. -/
lemma relationLocus_sum_eq_zero :
    freeAb.map (relationLocus c f).ι ≫ ∑ i : ι, c i • freeAb.map (f i) = 0 :=
  -- On a generator `x` of the locus the sum vanishes by the defining condition of `x`.
  freeAb.hom_ext fun _ x ↦ sum_app_apply.trans x.prop

lemma H.mapHom_apply {M N : AbFunctor C} (α : M ⟶ N) : H.mapHom F M N n α = H.map F α n :=
  rfl

/-- For finitely many f_i: W → Y and integers c_i, if the inclusion into W of the locus where ∑
c_i [f_i(w)] = 0 is an equivalence for F, then ∑ c_i f_i^* x = 0 for every x in H^n(Y,F). -/
lemma H.sum_map_eq_zero_of_relationLocus {C : Type 1} [Category C] {Y W : C ⥤ Type 1}
    {F : AbFunctor C} {n : ℕ} {ι : Type _} [Fintype ι] (c : ι → ℤ) (f : ι → (W ⟶ Y))
    (h : IsCohomEquiv F (freeAb.map (relationLocus c f).ι)) (x : H (freeAb.obj Y) F n) :
    ∑ i : ι, c i • map F (freeAb.map (f i)) n x = 0 := by
  -- Pull-back along the locus is injective, and pull-back is additive in the morphism.
  apply (h n).injective
  have h_zero : mapHom F (freeAb.obj (relationLocus c f).toFunctor) (freeAb.obj Y) n
      (freeAb.map (relationLocus c f).ι ≫ ∑ i : ι, c i • freeAb.map (f i)) x = 0 := by
    rw [relationLocus_sum_eq_zero, map_zero, AddMonoidHom.zero_apply]
  -- `mapHom` is additive in the morphism, and applied to a morphism it is the pull-back along it
  have h_sum : ∑ i : ι, c i • mapHom F (freeAb.obj (relationLocus c f).toFunctor) (freeAb.obj Y) n
      (freeAb.map (relationLocus c f).ι ≫ freeAb.map (f i)) x = 0 := by
    simpa [comp_sum] using h_zero
  simpa [H.mapHom_apply, ← map_comp] using h_sum

end Relations

/-!
## Partitions along idempotents and Zariski descent

Here `ι` attaches a commutative ring to each object of `C`, and `New.Variety.HasPartitions ι F` says
that objects can be cut along idempotents and that `F` respects products of two rings.
-/

/-! ## Pull-back along composites and equivalences over dense subfunctors -/

end New.Variety

/-!
## Locally constant coefficients on test rings

`New.Variety.hasPartitions_locConstCoeff`: test rings (`New.Variety.IsTest`) can be cut along
idempotents, and the coefficient `New.Variety.locConstCoeff Λ` of locally constant functions
`Spec A → Λ` turns a product of two rings into a product of groups.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pointwise tensor product of functors, total Ext with Yoneda composition, external products

Products in the cohomology `New.Variety.H N F n = Ext^n(N, F)` of functors from `C` to abelian
groups (`New.Variety.AbFunctor C`).

* `New.Variety.abTensor`, `New.Variety.HasFlatValues`: the pointwise tensor product, exact for flat
  values.
* `New.Variety.TotalH`: the direct sum of all `Ext^n(N, F)`, with the Yoneda product
  `New.Variety.TotalH.comp` and the action `New.Variety.TotalH.map` of exact functors
  (`IsExactFunctor`: sending exact sequences to exact sequences). Pull-back and push-forward become
  products with classes of degree zero, so degrees need no tracking.
* `New.Variety.TotalH.exact_triangle`: the long exact sequence, as an exact triangle.
* `New.Variety.cup`: the external product, natural in the spaces (`New.Variety.cup_map`) and in the
  site (`New.Variety.Comparison.pull_cup`).

`comp x y` is written in diagram order: `x` in `TotalH M N`, `y` in `TotalH N F`.

Notions from other files:
* `New.Variety.H.map`, `New.Variety.H.push`: the maps Ext^n(N,F) → Ext^n(N',F) and
  Ext^n(N,F) → Ext^n(N,F') given by α: N' → N and β: F → F'.
* `New.Variety.Comparison`: a comparison from F on C to F' on C' is a functor φ: C' → C with a
  natural transformation β: F∘φ → F' (the field `coeffHom`).
* `New.Variety.Comparison.pull`: for a comparison (φ,β) and α: N' → N∘φ, the homomorphism
  Ext^n(N,F) → Ext^n(N',F') obtained by restricting along φ, pushing by β and pulling by α.
* `New.Variety.restrictAlong`: for a functor φ: C' → C and a category D, the functor N ↦ N∘φ from
  functors C → D to functors C' → D.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.DirectSum _root_.Function _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.LongExactSeq

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

/-! ### The pointwise tensor product and flat functors -/

/-! ### Total cohomology and the Yoneda product -/

namespace TotalH

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.comp_of
attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.map_def
/-- The action of a scalar `r` of `R` on the coefficients `F` (`CoeffAction R F` gives each `r` an
endomorphism `CoeffAction.act r` of `F`) is the product with the class of its action map. -/
lemma smul_eq_comp : r • y = comp y (homClass (End.asHom (CoeffAction.act r))) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => simp_all
  | of a y => simp [← of_smul, smul_eq_push, push]

/-- The Yoneda product is linear in the second factor over the scalars acting on `F`. -/
lemma comp_smul : comp x (r • y) = r • comp x y := by simp [smul_eq_comp, comp_assoc]

variable {y}

/-! ### Reassociated forms -/

/-- Pulling back along `g` and then along `f` is pulling back along `f ≫ g`. -/
lemma pullbackAlong_pullbackAlong (g : F ⟶ G) (u : TotalH G G') :
    pullbackAlong f (pullbackAlong g u) = pullbackAlong (f ≫ g) u := by
  simp [comp_assoc_of_eq]

/-! ### The exact triangle and representable functors -/

end TotalH

variable [HasFlatValues M] [HasFlatValues G] (x : TotalH M F) (y : TotalH N G) [HasFlatValues G']

/-! ### External products -/

variable {K : AbFunctor C} (μ : abTensor F G ⟶ K) (x : H M F a) (y : H N G b)

variable {F' : AbFunctor C'} {c : Comparison F F'}

attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.comp_of
/-- For `x` in Ext^b(N ∘ Θ, F), pulling back along `c` and `η` commutes in total Ext with composing
by `ξ` in Ext^a(N', N) on `A`, restricted along `Θ` before and along `Θ'` after the pull-back. -/
lemma Comparison.pull_comp_restrictAlong {F : AbFunctor C} {a b n : ℕ} {A : Type _} [Category A]
    {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ' : C' ⥤ A} {F' : AbFunctor C'} {c : Comparison F F'}
    {η : Θ' ⟶ c.functor ⋙ Θ} (ξ : H N' N a) (x : H ((restrictAlong Θ).obj N) F b) (h : a + b = n) :
    TotalH.comp (ξ.mapExactFunctor (restrictAlong Θ')).toTotalH
        (c.pull (whiskerRight η N) b x).toTotalH =
      (c.pull (whiskerRight η N') n ((ξ.mapExactFunctor (restrictAlong Θ)).comp x h)).toTotalH := by
  -- Restriction is natural in the functor of sites: `η` commutes with the image of `ξ`.
  have h_total :
      ((push _ (whiskerRight η N) a (ξ.mapExactFunctor (restrictAlong Θ'))).comp
        (push _ c.coeffHom b (x.mapExactFunctor (restrictAlong c.functor))) h).toTotalH =
      ((H.map _ (whiskerRight η N') a (ξ.mapExactFunctor (restrictAlong (c.functor ⋙ Θ)))).comp
        (push _ c.coeffHom b (x.mapExactFunctor (restrictAlong c.functor))) h).toTotalH :=
    congrArg (fun (z : H (Θ' ⋙ N') ((c.functor ⋙ Θ) ⋙ N) a) ↦ (z.comp _ h).toTotalH)
      (mapExactFunctor_naturality ((whiskeringLeft C' A AddCommGrpCat).map η) ξ)
  -- `using!`: restriction along `c.functor ⋙ Θ` and along `Θ` then `c.functor` agree only by
  -- definition.
  simpa [h, pull, H.map, H.push, mapExtAddHom, mapExactFunctor_comp,
    mapExactFunctor_mapExactFunctor, Ext.comp_assoc] using! h_total

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.RelativeChains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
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

/-- The groups `ℤ[V(A)]/ℤ[U(A)]` are flat: each is a direct summand of the free group `ℤ[V(A)]`. -/
instance instHasFlatValuesRelFreeAb : HasFlatValues (relFreeAb U) := by
  refine ⟨fun A ↦ ?_⟩
  -- The inclusion `ℤ[U A] → ℤ[V A]` has a retraction, so the quotient is a retract of `ℤ[V A]`.
  let incl : FreeAbelianGroup (U A) →ₗ[ℤ] FreeAbelianGroup (V A) := (map Subtype.val).toIntLinearMap
  let retr : FreeAbelianGroup (V A) →ₗ[ℤ] FreeAbelianGroup (U A) :=
    (lift (extend Subtype.val of 0)).toIntLinearMap
  have h_retr : retr ∘ₗ incl = LinearMap.id := (basis _).ext (by simp [basis, retr, incl])
  -- `s` is a section of the quotient map by the range of `incl`.
  obtain ⟨-, s, hs⟩ :=
    (incl.exact_map_mkQ_range.split_tfae'.out 1 0 rfl rfl).mp ⟨mk_surjective, retr, h_retr⟩
  exact .of_retract s _ hs

/-- For set-valued functors X, Y, the map ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y] sending [(x, y)] to [x] ⊗ [y]. -/
def freeAb.prod (X Y : C ⥤ Type 1) : freeAb (X ⊗ Y : C ⥤ Type 1) ⟶ abTensor (freeAb X) (freeAb Y) :=
  desc (fun _ x ↦ FreeAbelianGroup.of x.1 ⊗ₜ FreeAbelianGroup.of x.2) fun _ _ _ _ ↦ rfl

/-- The map `ℤ[V × V'] → ℤ[V] ⊗ ℤ[V']`, `[(x, y)] ↦ [x] ⊗ [y]`, is an isomorphism. -/
instance instIsIsoFunctorAbProd : IsIso (freeAb.prod V V') := by
  refine (isoOfAppBijective _ fun A ↦ ?_).isIso_hom
  -- On each object the map sends the standard basis to the tensor product of the standard bases.
  -- `e : ℤ[V(A) × V'(A)] ≃ ℤ[V(A)] ⊗ ℤ[V'(A)]`; with its type written out, `aesop` no longer
  -- proves `he`.
  let e := (basis (V A × V' A)).repr.trans ((basis (V A)).tensorProduct (basis (V' A))).repr.symm
  have he : e.toAddMonoidHom = (freeAb.prod V V' A).hom := lift_ext _ _ (by aesop (add simp basis))
  have h_bij : Bijective e.toAddMonoidHom := e.bijective
  rwa [he] at h_bij

/-! ### Locally zero functors, locally bijective maps and the transfer -/

/-- The pairs `(w, w')` in a fibre of `p : V' → V` (points of `V' ×_V V'`) whose tuples `(f i w)ᵢ`
and `(f i w')ᵢ` agree up to a permutation of `ι`. -/
abbrev permutedPairs {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V) : Subfunctor (cech p 1) where
  obj (A : C) :=
    {x : (cech p 1).obj A | ∃ e : ι ≃ ι, ∀ i : ι, f i A (x.val 1) = f (e i) A (x.val 0)}
  -- the maps of `cech p 1` act on both points at once, so they keep the condition
  map := by
    delta cech
    aesop

namespace relFreeAb

lemma π_map : π U' ≫ map u h' = freeAb.map u ≫ π U := rfl

end relFreeAb

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.CartesianMonoidalCategory _root_.Fin _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.LongExactSeq

variable {C : Type _} [Category C]
  {V X : C ⥤ Type 1} (U : Subfunctor V) {A B : Subfunctor V} (h : A ≤ B)

/-- For subfunctors U and A ⊆ B of V, the map ℤ[A]/ℤ[U ∩ A] → ℤ[B]/ℤ[U ∩ B]. -/
abbrev relFreeAb.restrict : relFreeAb (U.preimage A.ι) ⟶ relFreeAb (U.preimage B.ι) :=
  map (homOfLe h) (id le_rfl)

/-- The inclusion of `A` in `B` followed by that of `B` in `D` is the inclusion of `A` in `D`. -/
lemma homOfLe_comp_homOfLe {A B D : Subfunctor V} (h₁ : A ≤ B) (h₂ : B ≤ D) :
    homOfLe h₁ ≫ homOfLe h₂ = homOfLe (h₁.trans h₂) := rfl

/-- For `U ⊆ V` and `W ⊆ X`, the map `ℤ[V × X] / ℤ[U × X ∪ V × W] → ℤ[V] / ℤ[U] ⊗ ℤ[X] / ℤ[W]` that
sends `[(v, w)]` to `[v] ⊗ [w]`. -/
def relFreeAb.prod (W : Subfunctor X) :
    relFreeAb (U.preimage (fst V X) ⊔ Subfunctor.preimage W (snd V X)) ⟶
      (abTensor.obj (relFreeAb U)).obj (relFreeAb W) :=
  abCoker.desc
      (freeAb.prod V X ≫
        (abTensor.map (π U)).app (freeAb.obj X) ≫ (abTensor.obj (relFreeAb U)).map (π W)) <| by
    -- a pair with first entry in `U` or second entry in `W` has a zero factor
    refine freeAb.hom_ext fun A ⟨⟨v, w⟩, hx⟩ ↦ ?_
    change mk U v ⊗ₜ mk W w = 0
    obtain h | h : v ∈ U.obj A ∨ w ∈ W.obj A := hx <;> simp [mk_eq_zero h]

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.EtaleCharts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.EtaleChart end GRHReadable.New.Variety.EtaleChart
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Functors of points on algebras: open subfunctors, étale charts, atlases, charted schemes

A space over `k` is a functor `X` from commutative `k`-algebras (`New.Variety.CommAlg k`) to types.
`New.Variety.reprBy A` is the functor represented by `A`, and `New.Variety.pointMap y` is the map
`reprBy A ⟶ X` given by a point `y ∈ X(A)`. The file defines open subfunctors and separated
functors. It also defines étale charts `a`, which are algebras `R` with étale coordinates and a
point `y ∈ X(R)` embedding `Spec R` as an open subfunctor `a.locus`. For `k` Noetherian it develops
the calculus of charts and shows that an atlas yields a cover by pieces étale over tori.

## Main definitions and results

* `New.Variety.IsOpenSubfunctor`, `New.Variety.IsSeparatedFunctor`: open subfunctors and separated
  functors, each defined by an ideal attached to one or two points. `New.Variety.IsAffinelyCovered`:
  separated, and covered by one affine after restriction along a functor `ι : C ⥤ CommAlg k`.
* `New.Variety.EtaleChart`, `New.Variety.IsChartCovered`, `New.Variety.HasAtlas`: affine open charts
  with étale coordinates, and covers of the field-valued points by charts.
* `New.Variety.etale_polyEval_iff`: for `k` Noetherian and `R` of finite type, coordinates are étale
  iff maps lift uniquely along square-zero extensions once the values of the coordinates are lifted.
* `New.Variety.HasAtlas.exists_isCharting`: an atlas gives a subfunctor satisfying
  `New.Variety.IsCharting`. It is found as a finite union of charts whose coordinates are units,
  that is, of pieces étale over a torus.
* `New.Variety.Comparison.isClosedClass`: for a comparison of cohomologies on categories over `D`,
  the functors on `D` for which it is bijective form a closed class
  (`New.Variety.IsClosedClass`: contains `0` and, given a short exact sequence whose first term is
  in it, contains the second term iff the third).
* `New.Variety.IsCharted`: a scheme is charted if its functor of points has a subfunctor satisfying
  `New.Variety.IsCharting`.

Notions from other files:
* `New.Variety.IsPointwiseSurjective p`: the map `p : E ⟶ Y` of functors is surjective on `A`-points
  for every object `A`.
* `New.Variety.IsZariskiLocallyTop`: every point maps into the given subfunctor once some element
  outside any given maximal ideal of the algebra is made a unit.
* `CategoryTheory.Subfunctor.whisker`: for a subfunctor `U` of `Y` and `φ : C' ⥤ C`, the subfunctor
  `φ ⋙ U` of `φ ⋙ Y`.
* `New.Variety.restrictAlg k k'`: restriction of scalars, which regards a commutative `k'`-algebra
  as a `k`-algebra.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.ToricTower` for sources.
-/

noncomputable section

/-!
## Open and separated functors, étale charts and atlases

* `New.Variety.fieldLocus`: the subfunctor cut out by a condition on values in fields; examples are
  `New.Variety.offPoints` (avoiding given points) and `New.Variety.offDiagonal` (off the diagonal).
-/

section OpenSubfunctors

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.Set _root_.CategoryTheory.MonoidalCategory _root_.CommAlgCat _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Set.Quotient _root_.Ideal.Quotient

namespace New.Variety

section Definitions

variable {C : Type 1} [Category.{0} C] (k : Type) [CommRing k] (d : outParam ℕ)

variable {k} {X Y : CommAlg k ⥤ Type 1} (V : Subfunctor X) {A B : CommAlg k}
  (P : (K : CommAlg k) → X.obj K → Prop)

/-- The subfunctor of affine d-space of vectors whose entries generate the unit ideal: the
complement of the origin. -/
def unimodular {d : ℕ} : Subfunctor (affineSpace k d) where
  obj _ := {v | span (Set.range v.down) = ⊤}
  map := by
    delta affineSpace
    simp_all [range_comp, ← map_span, Ideal.map_top]

/-- For a set s of k-points of X, the subfunctor of points none of whose values in fields comes
from s. -/
def offPoints (s : Set (X.obj (of k k))) : Subfunctor X :=
  fieldLocus (X := X) fun K x ↦ ¬ComesFromPoints s K x

variable (X) (ι : C ⥤ CommAlg k)

/-- `X` is separated and, after restriction along `ι`, covered by one affine: there are a
`k`-algebra `B` and a point `y` of `X(B)` such that, for every object `c`, each point of `X(ι c)` is
the image of `y` under some map `B → ι c`. -/
def IsAffinelyCovered (X : CommAlg k ⥤ Type 1) : Prop :=
  IsSeparatedFunctor X ∧
  ∃ (B : CommAlg k) (y : X.obj B), IsPointwiseSurjective (ι.whiskerLeft (pointMap y))

/-- Every k-algebra B with a map to some ι(c) has a map y : B → ι(c'), for some c', such that
`pointMap y`, the map from the functor on `C` represented by c' to `ι ⋙ reprBy B`, is surjective on
points: each map B → ι(c'') is ι(f) ∘ y for some f : c' → c''. -/
class HasCoveringPoints where
  /-- Each `k`-algebra with a map to some `ι(c)` has a map to some `ι(c')` through which, followed
  by some `ι(f)` with `f : c' ⟶ c''`, every map to an `ι(c'')` factors. -/
  exists_surjective_point (B : CommAlg k) {c : C} (z : (ι ⋙ reprBy B).obj c) :
      ∃ (c' : C) (y : (ι ⋙ reprBy B).obj c'), IsPointwiseSurjective (pointMap y)

/-- The complement of the diagonal in X × X: pairs of points whose values in every field are
distinct. -/
def offDiagonal : Subfunctor (X ⊗ X) := fieldLocus fun (_ : CommAlg k) x ↦ x.1 ≠ x.2

end Definitions

section Properties

variable {k : Type} [CommRing k] {d : ℕ} {X Y : CommAlg k ⥤ Type 1} {V W : Subfunctor X}
  {A B : CommAlg k} (I : Ideal A)

/-! ### Properties of open subfunctors and of points -/

/-- An open subfunctor stays open after base change to a `k`-algebra `E`. -/
lemma IsOpenSubfunctor.whisker_restrictAlg {E : Type} [CommRing E] [Algebra k E]
    (hV : IsOpenSubfunctor V) :
    IsOpenSubfunctor (X := restrictAlg k E ⋙ X) (V.whisker (restrictAlg k E)) := by
  intro A x
  -- An `E`-algebra map is a `k`-algebra map, so the same ideal works.
  obtain ⟨I, hI⟩ := hV ((restrictAlg k E).obj A) x
  exact ⟨I, fun B φ ↦ hI _ ((restrictAlg k E).map φ)⟩

/-! ### Open subfunctors of separated functors, and covers -/

/-- If `X` is separated and `s` is a finite set of `k`-points of `X`, then `offPoints s`, the
subfunctor of points none of whose values in fields comes from `s`, is open. -/
lemma isOpenSubfunctor_offPoints [IsSeparatedFunctor X] {s : Set (X.obj (of k k))} [Finite s] :
    IsOpenSubfunctor (offPoints s) := by
  classical
  refine isOpenSubfunctor_fieldLocus fun A x ↦ ?_
  -- Separatedness: for each `k`-point `z`, an ideal `J z` cuts out the locus where `x` equals `z`.
  choose J hJ using fun z : X.obj (of k k) ↦
    IsSeparatedFunctor.exists_ideal A x (X.map structureMap z)
  -- A map to a field has prime kernel, so it kills the intersection of the `J z`, `z ∈ s`, exactly
  -- when it kills one of them, that is, when the image of `x` is one of these points.
  refine ⟨s.toFinite.toFinset.inf J, fun K φ hK ↦ not_congr ?_⟩
  have : IsDomain K := hK.isDomain
  calc ComesFromPoints s K (X.map φ x)
    _ ↔ ∃ z ∈ s.toFinite.toFinset, J z ≤ ker φ.hom := by simp [ComesFromPoints, ← hJ]
    _ ↔ s.toFinite.toFinset.inf J ≤ ker φ.hom := (ker_isPrime φ.hom).inf_le'.symm

lemma isOpenSubfunctor_offDiagonal [IsSeparatedFunctor X] : IsOpenSubfunctor (offDiagonal X) :=
  isOpenSubfunctor_fieldLocus fun A ⟨x, y⟩ ↦
    (IsSeparatedFunctor.exists_ideal A x y).imp fun _ hJ K φ _ ↦ (hJ K φ).not

/-- If `X` is separated, two distinct points with values in a field `A` form a pair in the
complement of the diagonal: their images in every field over `A` are distinct. -/
lemma mem_offDiagonal_of_ne [IsSeparatedFunctor X] (hA : IsField A) {x y : X.obj A} (hxy : x ≠ y) :
    (x, y) ∈ offDiagonal X A := by
  obtain ⟨J, hJ⟩ := IsSeparatedFunctor.exists_ideal A x y
  -- The ideal `J` where `x` and `y` agree is not zero, as `x ≠ y`, so it is all of the field `A`,
  -- and no map to a field kills it.
  let : Field A := hA.toField
  have hJ_top : J = ⊤ := J.eq_bot_or_top.resolve_left fun hJ_bot ↦
    hxy (by simpa [hJ_bot] using (hJ A (𝟙 A)).2)
  intro K φ hK h_eq
  have : Nontrivial K := hK.nontrivial
  simpa [hJ_top, ker_ne_top] using (hJ K φ).1 h_eq

end Properties

variable {k : Type} [CommRing k] (d : outParam ℕ) (X : CommAlg k ⥤ Type 1)

/-- Every field-valued point of X lies in some chart, an affine open with d étale coordinates. -/
class IsChartCovered where
  /-- Each point of `X` with values in a field lies in the locus of some chart. -/
  exists_chart (K : CommAlg k) :
      IsField K.carrier → ∀ x : X.obj K, ∃ a : EtaleChart d X, x ∈ a.locus.obj K

end New.Variety

end OpenSubfunctors

/-!
## Calculus of étale charts and covers by pieces étale over tori

* `New.Variety.EtaleChart.exists_eq_iff_coordinate_eq`: two points of a chart are equal iff their
  coordinates agree and a fixed element of `a.coordRing ⊗ a.coordRing` maps to a unit.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.New.Variety.EtaleChart _root_.CommAlgCat _root_.MvPolynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalization.Away _root_.KaehlerDifferential _root_.Set _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.Fin _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.Set.Quotient _root_.AlgHom _root_.Algebra.FormallyUnramified

variable {k : Type} [CommRing k] {X Y : CommAlg k ⥤ Type 1} {A B R : CommAlg k} {d n : ℕ}
  (x : Fin d → R) (a : EtaleChart d X) (b : EtaleChart n Y) (u : Y ⟶ X) [Mono u]

/-- The product of two separated functors is separated. -/
instance instIsSeparatedFunctorTensorObjFunctorCommAlgType [IsSeparatedFunctor X] [IsSeparatedFunctor Y] : IsSeparatedFunctor (X ⊗ Y) := by
  -- Two pairs become equal when both components do: take the sum of the two ideals.
  refine ⟨fun A x y ↦ ?_⟩
  obtain ⟨I, hI⟩ := IsSeparatedFunctor.exists_ideal A x.1 y.1
  obtain ⟨J, hJ⟩ := IsSeparatedFunctor.exists_ideal A x.2 y.2
  refine ⟨I ⊔ J, fun B φ ↦ ?_⟩
  rw [sup_le_iff, ← hI, ← hJ]
  exact Prod.ext_iff

/-! ### The lifting criterion for étale coordinates -/

attribute [local instance] EtaleChart.polyAlgebra

variable {x} [IsNoetherianRing k]

/-- Over a Noetherian ring k, two maps out of the ring of an étale chart are equal if they agree
modulo a square-zero ideal and agree on the coordinates. -/
lemma EtaleChart.lift_unique (a : EtaleChart d X) {π : B ⟶ A} (hπ : IsSquareZero π)
    {s t : a.coordRing ⟶ B} (h_comp : s ≫ π = t ≫ π)
    (h_coord : ∀ i : Fin d, s (a.coordinate i) = t (a.coordinate i)) :
    s = t := by
  have h_exists : ∃! r : a.coordRing ⟶ B,
      r ≫ π = t ≫ π ∧ ∀ i : Fin d, r (a.coordinate i) = t (a.coordinate i) :=
    etale_polyEval_iff.1 a.etale π hπ (t ≫ π) _ fun i ↦ rfl
  exact h_exists.unique ⟨h_comp, h_coord⟩ ⟨rfl, fun i ↦ rfl⟩

/-! ### Shrinking a chart -/

/-- Charts can be shrunk, for k Noetherian: if U ⊂ X is open, charts of dimension d cover the points
of X in fields, and x ∈ U(A) with A a field, then x lies in the image of a chart of dimension d
whose point lies in U. -/
lemma IsOpenSubfunctor.exists_mem_locus_and_point_mem [IsChartCovered d X] {U : Subfunctor X}
    {A : CommAlg k} {x : X.obj A} (hU : IsOpenSubfunctor U) (hA : IsField A) (hx : x ∈ U A) :
    ∃ a : EtaleChart d X, x ∈ a.locus A ∧ a.point ∈ U a.coordRing := by
  -- Take a chart around `x` and invert a function `f` on it that does not vanish at `x` and
  -- whose non-vanishing locus lies in `U`.
  obtain ⟨a, ha⟩ := IsChartCovered.exists_chart (d := d) A hA x
  obtain ⟨φ, rfl⟩ := a.mem_locus_iff.1 ha
  obtain ⟨f, hf, h_sub⟩ := hU.exists_basicOpen φ a.point hA hx
  let : Field A := hA.toField
  exact ⟨a.away f, (a.mem_locus_away f φ).2 hf.isUnit,
    h_sub _ (a.coordRing.toAway f) (algebraMap_isUnit f)⟩

/-! ### Products and intersections of charts -/

/-- If `X` has an atlas of dimension d, charts of dimension d cover the field-valued points of
`X`. -/
instance HasAtlas.isChartCovered [h : HasAtlas d X] : IsChartCovered d X := by
  obtain ⟨n, a, h_cover⟩ := h.exists_finite_charts
  exact ⟨fun K hK x ↦ (h_cover K hK x).elim fun i hi ↦ ⟨a i, hi⟩⟩

/-- Let k be Noetherian. If charts of dimension d cover the field-valued points of `X` and charts
of dimension n cover those of `Y`, then products of such charts, of dimension d + n, cover the
field-valued points of `X × Y`. -/
instance IsChartCovered.prod [IsChartCovered d X] [IsChartCovered n Y] :
    IsChartCovered (d + n) (X ⊗ Y) := by
  -- Take the product of charts around the two components.
  refine ⟨fun K hK ⟨x₁, x₂⟩ ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_chart (d := d) K hK x₁
  obtain ⟨b, hb⟩ := exists_chart (d := n) K hK x₂
  exact ⟨a.prod b, (a.mem_locus_prod_iff b).2 ⟨ha, hb⟩⟩

/-! ### Differentials, equality of points, preimages of charts -/

section

omit [IsNoetherianRing k]

/-- Let a be a chart with ring R, point y and coordinates x_i. There is e ∈ R ⊗ R such that, for
every map χ: R ⊗ R → C, the images of y in X(C) along r ↦ χ(r ⊗ 1) and r ↦ χ(1 ⊗ r)
agree exactly when χ(e) is a unit and χ kills x_i ⊗ 1 - 1 ⊗ x_i for each i. -/
lemma EtaleChart.exists_eq_iff_coordinate_eq (a : EtaleChart d X) :
    ∃ e : ↑(a.coordRing ⊗ a.coordRing), ∀ (C : CommAlg k) (χ : a.coordRing ⊗ a.coordRing ⟶ C),
      X.map χ (X.map tensorInl a.point) = X.map χ (X.map tensorInr a.point) ↔
        IsUnit (χ e) ∧ ∀ i : Fin d, χ (a.coordinate i ⊗ₜ 1 - 1 ⊗ₜ a.coordinate i) = 0 := by
  -- `a.coordRing` is unramified over the polynomial ring `P` of the coordinates, so
  -- `a.coordRing ⊗[P] a.coordRing` has an element `elem` with product 1 on which `1 ⊗ s` and
  -- `s ⊗ 1` act alike; `T` lists its terms.
  obtain ⟨h_etale, h_finite⟩ := a.etale
  obtain ⟨T, hT⟩ := (elem (MvPolynomial (Fin d) k) a.coordRing).exists_finset
  refine ⟨∑ j ∈ T, j.1 ⊗ₜ j.2, fun C χ ↦ ?_⟩
  -- Restate the claim for the restrictions `p`, `q` of `χ` to the two factors, using `a.injective`.
  let p : a.coordRing ⟶ C := tensorInl ≫ χ
  let q : a.coordRing ⟶ C := tensorInr ≫ χ
  have h_point : X.map χ (X.map tensorInl a.point) = X.map χ (X.map tensorInr a.point) ↔
      p = q := by
    simp only [← X.map_comp_apply]
    exact (a.injective C).eq_iff
  have h_tmul (r s : a.coordRing) : χ (r ⊗ₜ s) = p r * q s := by simp [p, q, ← map_mul]
  suffices h_iff : p = q ↔ IsUnit (∑ j ∈ T, p j.1 * q j.2) ∧
      ∀ i : Fin d, p (a.coordinate i) = q (a.coordinate i) by
    simpa [h_tmul, sub_eq_zero] using h_point.trans h_iff
  refine ⟨fun h_eq ↦ ?_, fun ⟨h_unit, h_eq⟩ ↦ ?_⟩
  · -- For `p = q` the sum is the image of the product of `elem`, which is 1.
    have h_elem : IsUnit (p (lmul' _ (∑ j ∈ T, j.1 ⊗ₜ[MvPolynomial (Fin d) k] j.2))) := by
      simp [← hT, lmul_elem]
    simpa [← h_eq] using h_elem
  · -- Equal coordinates make `p` and `q` maps of `P`-algebras, so `p ⊗ q` is defined on
    -- `a.coordRing ⊗[P] a.coordRing`; it turns the property of `elem` into `q s * ∑ = p s * ∑`.
    let : Algebra (MvPolynomial (Fin d) k) C := (polyEval (p ∘ a.coordinate)).toAlgebra
    let p' : a.coordRing →ₐ[MvPolynomial (Fin d) k] C :=
      ⟨p.hom, map_aeval_of_forall_eq p fun i ↦ rfl⟩
    let q' : a.coordRing →ₐ[MvPolynomial (Fin d) k] C :=
      ⟨q.hom, map_aeval_of_forall_eq q fun i ↦ (h_eq i).symm⟩
    have h_elem : productMap p' q' (elem (MvPolynomial (Fin d) k) a.coordRing) =
        ∑ j ∈ T, p j.1 * q j.2 := by
      simp [hT]
      rfl
    refine hom_ext (ext fun s ↦ h_unit.mul_right_cancel ?_)
    calc p s * ∑ j ∈ T, p j.1 * q j.2
      _ = productMap p' q' ((s ⊗ₜ 1) * elem (MvPolynomial (Fin d) k) a.coordRing) := by
        simp [h_elem, show p' s = p s from rfl]
      _ = productMap p' q' ((1 ⊗ₜ s) * elem (MvPolynomial (Fin d) k) a.coordRing) := by
        rw [one_tmul_mul_elem]
      _ = q s * ∑ j ∈ T, p j.1 * q j.2 := by
        simp [h_elem, show q' s = q s from rfl]

/-- For a monomorphism u: Y → X and a point y of Y over the ring of a
chart a with u(y) the point of a, the image of y is the preimage under u of the image of a. -/
lemma EtaleChart.range_pointMap_eq_preimage_locus {y : Y.obj a.coordRing}
    (h : u.app a.coordRing y = a.point) :
    Subfunctor.range (pointMap y) = a.locus.preimage u := by
  ext A z
  simp [← h, (injective_of_mono _).eq_iff, ← pointMap_comp]

end

/-- For u: Y → X injective on points and a chart a of X whose point is u(y), the chart of Y with the
same ring and coordinates and the point y. -/
def EtaleChart.comap (y : Y.obj a.coordRing) (h : u.app a.coordRing y = a.point) :
    EtaleChart d Y where
  coordRing := a.coordRing
  point := y
  coordinate := a.coordinate
  etale := a.etale
  -- `u` sends `Y.map φ y` to `X.map φ a.point`.
  injective A φ ψ e := a.injective A (by simpa [h] using congrArg (u.app A) e)
  isOpenSubfunctor := by
    rw [a.range_pointMap_eq_preimage_locus u h]
    exact a.isOpenSubfunctor.preimage u

/-- Let u: Y → X be a monomorphism with open image, over a Noetherian ring k. If charts of dimension
d cover the field-valued points of X, the same holds for Y. -/
lemma IsChartCovered.comap [IsChartCovered d X] (hu : IsOpenSubfunctor (Subfunctor.range u)) :
    IsChartCovered d Y := by
  -- Shrink a chart around `u K x` until its point is `u _ y` for some `y`, and pull it back.
  refine ⟨fun K hK x ↦ ?_⟩
  obtain ⟨a, hx, y, hy⟩ := hu.exists_mem_locus_and_point_mem (d := d) hK (x := u.app K x) ⟨x, rfl⟩
  exact ⟨a.comap u y hy, (a.range_pointMap_eq_preimage_locus u hy).ge _ hx⟩

/-! ### Covering by pieces étale over tori -/

end New.Variety

/-!
## Closed classes of bijective comparisons and charted schemes

The functors `N` (first arguments of `Extⁿ`) on which a comparison of cohomologies is bijective form
a closed class, as used in the definition of charting subfunctors; a scheme is charted if it has
such a subfunctor. A comparison `c` (`New.Variety.Comparison`) is a functor `φ : C' ⥤ C` with a map
`φ ⋙ F ⟶ F'`. `c.IsBijective α` says that `Extⁿ(N, F) → Extⁿ(N', F')` along `α : N' ⟶ φ ⋙ N` is
bijective for all `n`. Both sides lie over a category `D` through `ψ`, `ψ'` and `η : ψ' ⟶ φ ⋙ ψ`.
-/

section ChartedSchemes

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.AlgebraicGeometry

namespace New.Variety

variable {C C' : Type 1} {D : Type*} [Category C] [Category C'] [Category D]
  {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F') {ψ : C ⥤ D} {ψ' : C' ⥤ D}
  (η : ψ' ⟶ c.functor ⋙ ψ)

/-- Let the comparison `c` consist of a functor `c.functor : C' ⥤ C` and a map of coefficients from
`F` on `C` to `F'` on `C'`. The functors `N : D ⥤ Ab` for which the maps
`Extⁿ(ψ ⋙ N, F) → Extⁿ(ψ' ⋙ N, F')` induced by `c` and `η` are bijective for all n form a closed
class: it contains `0` and, given a short exact sequence whose first term is in it, contains the
second term iff the third. -/
lemma Comparison.isClosedClass :
    IsClosedClass fun N : D ⥤ Ab ↦ c.IsBijective (N := ψ ⋙ N) (whiskerRight η N) :=
  -- Precomposition with `ψ` and with `ψ'` is exact and `η` gives the map between the two results:
  -- use `Comparison.devissage`.
  (c.devissage ((whiskeringLeft C D Ab).obj ψ) ((whiskeringLeft C' D Ab).map η)).isClosedClass

/-- The comparison `c` is bijective on the set-valued functor `P` on `D`: the maps
`Hⁿ(ψ ⋙ P, F) → Hⁿ(ψ' ⋙ P, F')` induced along `η` are bijective for all `n`. -/
abbrev Comparison.IsBijectiveOn (P : D ⥤ Type 1) : Prop :=
  c.IsBijective (freeAbMap (Y := ψ ⋙ P) (whiskerRight η P))

end New.Variety

end ChartedSchemes

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.Site
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesRelFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge cohomology on algebras with free modules; universal points of charts

This file makes the pairs (A, M) of a k-algebra A and a free module M = A^ι
(`New.Variety.HodgeTest`) into a category and defines Hodge cohomology on it. A morphism is a
k-algebra map a together with an a-semilinear map of the modules. A functor of points N on
k-algebras is evaluated on the square-zero extension A ⊕ M, which sees tangent vectors.

* `New.Variety.HodgeTest.sqZeroExt`, `New.Variety.exteriorAlg`: the functors (A, M) ↦ A ⊕ M
  and (A, M) ↦ ⋀_A M.
* `New.Variety.HodgeH`: Hodge cohomology, Ext^q from N(A ⊕ M) to ⋀_A M in functors on pairs, with
  pull-back `New.Variety.HodgeH.map`, scaling `New.Variety.HodgeH.scale` and base change
  `New.Variety.HodgeH.baseChange`.
* `New.Variety.HodgeTest.existsUnique_lift_away`: maps out of (A[1/g], A[1/g]^ι) are the maps
  out of (A, A^ι) that invert g.
* `New.Variety.EtaleChart.univPoint`, `New.Variety.EtaleChart.exists_univPoint`: for a chart with
  ring R and d étale coordinates, the point through which the pair (R, R^d) represents
  (A, M) ↦ Hom(R, A ⊕ M).

Notions from other files:
* `New.Variety.HodgeTest`: a pair (A, M) as above, given by A and a finite ordered index set ι.
* `New.Variety.moduleCoeff`: a functor F from C to k-modules, regarded as a functor to abelian
  groups, so that it can serve as the coefficients of cohomology.
* `New.Variety.Comparison`: a functor φ : C' ⥤ C with a map φ ⋙ F ⟶ F' of coefficients; its `pull`
  along α : N' ⟶ φ ⋙ N maps Ext^n(N, F) to Ext^n(N', F').
* `New.Variety.EtaleChart`: a chart of X: a k-algebra R with finitely many étale coordinates and a
  point y in X(R) that embeds Spec R as an open subfunctor.
* `New.Variety.pointMap`: the map h_A → Y corresponding to a point y of Y(A) by the Yoneda lemma;
  here h_A = `New.Variety.reprBy A` is the functor of maps out of A.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

noncomputable section

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.Function _root_.Module _root_.ExteriorAlgebra _root_.TrivSqZeroExt _root_.CommAlgCat _root_.Pi _root_.CategoryTheory.Pi

namespace New.Variety

set_option backward.isDefEq.respectTransparency false

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (m : M →ₛₗ[a] M')

/-! ### Semilinear maps on exterior algebras -/

variable {k : Type} [CommRing k] (ι : Type) [Fintype ι] [LinearOrder ι]

/-! ### Functors on pairs: square-zero extension and exterior algebra -/

variable {ι} {A B : CommAlg k} (f : A ⟶ B) (a) (v : ι → M')

open _root_.GRHReadable.New.Variety.HodgeTest _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.IsLocalization _root_.CategoryTheory.Functor.IsLocalization
variable {N N' : AbFunctor (CommAlg k)} {q : ℕ} (t : k) {C : Type _} [Category C]
  {P Q : HodgeTest k}

/-! ### Hodge cohomology, scaling, localisation and base change -/

variable {E : Type} [CommRing E] [Algebra E k] {N N' : AbFunctor (CommAlg E)}

variable {k : Type} [Field k] {d : ℕ} {X : CommAlg k ⥤ Type 1} (a : EtaleChart (k := k) d X)

/-! ### The universal point of a chart -/

/-- Étale maps lift uniquely along square-zero extensions, so exactly one k-algebra map u :
a.coordRing → a.coordRing ⊕ a.coordRing^d lifts the identity and sends each coordinate x_i to (x_i,
e_i). -/
lemma EtaleChart.existsUnique_univPoint :
    ∃! u : a.coordRing ⟶ HodgeTest.sqZeroExt.obj ⟨a.coordRing, Fin d⟩,
      u ≫ baseProj ⟨a.coordRing, Fin d⟩ = 𝟙 a.coordRing ∧
        ∀ i : Fin d, u (a.coordinate i) = (a.coordinate i, single i 1) :=
  etale_polyEval_iff.1 a.etale (baseProj ⟨a.coordRing, Fin d⟩) fst_surjective_and_kerIdeal_sq_eq_bot
    (𝟙 _)
    (fun i ↦ (a.coordinate i, single i 1)) fun _ ↦ rfl

/-- The universal point of an étale chart a with ring R = a.coordRing and d coordinates x_i: the
k-algebra map u : R → R ⊕ R^d that lifts the identity of R and sends each x_i to (x_i, e_i), where
e_i is the i-th basis vector of R^d. These two conditions determine u. -/
def EtaleChart.univPoint : a.coordRing ⟶ HodgeTest.sqZeroExt.obj ⟨a.coordRing, Fin d⟩ :=
  (EtaleChart.existsUnique_univPoint a).exists.choose

lemma EtaleChart.univPoint_comp_baseProj :
    a.univPoint ≫ baseProj ⟨a.coordRing, Fin d⟩ = 𝟙 a.coordRing :=
  (EtaleChart.existsUnique_univPoint a).exists.choose_spec.left

lemma EtaleChart.univPoint_coordinate (i : Fin d) :
    a.univPoint (a.coordinate i) = (a.coordinate i, single i 1) :=
  (EtaleChart.existsUnique_univPoint a).exists.choose_spec.right i

lemma EtaleChart.leftInverse_fst_univPoint : LeftInverse fst a.univPoint :=
  -- The projection `baseProj` takes the first part, and after u it is the identity.
  fun r ↦ ConcreteCategory.congr_hom a.univPoint_comp_baseProj r

/-- Through the universal point u of a chart with ring R and d coordinates, the pair (R, R^d)
represents c = (A, M) ↦ (k-algebra maps R → A ⊕ M): at each pair c, `pointMap`, which sends a
morphism of pairs f : (R, R^d) → c to u followed by `sqZeroExt.map f`, is a bijection. -/
lemma EtaleChart.bijective_pointMap_univPoint (c : HodgeTest k) :
    Bijective (pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy a.coordRing) ⟨a.univPoint⟩ c) := by
  -- A map s : R → A ⊕ M is determined by its first part and by the M-parts of the s (x_i), since
  -- étale maps lift uniquely along A ⊕ M → A. These data are a morphism of pairs (R, R^d) → c.
  let inv (s : a.coordRing ⟶ sqZeroExt.obj c) : (⟨a.coordRing, Fin d⟩ : HodgeTest k) ⟶ c :=
    ⟨s ≫ c.baseProj, semilinearOfBasis _ fun i ↦ (s (a.coordinate i)).snd⟩
  -- The algebra map of f is recovered: naturality of the projection, then u followed by the
  -- projection is the identity.
  have h_base (f : ⟨a.coordRing, Fin d⟩ ⟶ c) :
    (a.univPoint ≫ sqZeroExt.map f) ≫ c.baseProj = f.1 := by
    simp [sqZeroExt_map_comp_baseProj, reassoc_of% a.univPoint_comp_baseProj]
  have h_left (f : ⟨a.coordRing, Fin d⟩ ⟶ c) : inv (a.univPoint ≫ sqZeroExt.map f) = f := by
    refine hom_ext (h_base f) fun i ↦ ?_
    -- The basis vector e_i is the M-part of the image of x_i.
    simp [inv, EtaleChart.univPoint_coordinate a i, snd_sqZeroExt_map_apply]
  have h_right (s : a.coordRing ⟶ sqZeroExt.obj c) : a.univPoint ≫ sqZeroExt.map (inv s) = s := by
    -- Both sides lift s followed by the projection, and u sends x_i to (x_i, e_i).
    refine a.lift_unique (π := c.baseProj) fst_surjective_and_kerIdeal_sq_eq_bot (h_base (inv s))
      fun i ↦ ?_
    calc (a.univPoint ≫ sqZeroExt.map (inv s)) (a.coordinate i)
        = sqZeroExt.map (inv s) (a.coordinate i, single i 1) :=
          congrArg (sqZeroExt.map (inv s)) (a.univPoint_coordinate i)
      _ = s (a.coordinate i) := TrivSqZeroExt.ext rfl (semilinearOfBasis_single _ _ i)
  -- `pointMap` sends f to u followed by `sqZeroExt.map f`.
  exact bijective_iff_has_inverse.2 ⟨fun s ↦ ⟨inv s.down⟩,
    fun f ↦ ULift.down_injective (h_left f.down), fun s ↦ ULift.down_injective (h_right s.down)⟩

/-- A chart with ring R and d coordinates has a section u of `fst : R ⊕ R^d → R` through which
(R, R^d) represents (A, M) ↦ (k-algebra maps R → A ⊕ M), namely `EtaleChart.univPoint`. -/
lemma EtaleChart.exists_univPoint :
    ∃ u : a.coordRing ⟶ HodgeTest.sqZeroExt ⟨a.coordRing, Fin d⟩,
      LeftInverse fst u ∧
        AllBijective fun c : HodgeTest k ↦
          pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy a.coordRing) ⟨u⟩ c :=
  ⟨a.univPoint, a.leftInverse_fst_univPoint, a.bijective_pointMap_univPoint⟩

/-- Over a field k of characteristic zero, the values of a functor F to k-vector spaces are flat
as abelian groups: k is flat over ℤ, and every k-vector space is flat over k. -/
instance instHasFlatValuesModuleCoeffOfCharZero [CharZero k] (F : C ⥤ ModuleCat k) : HasFlatValues (moduleCoeff (k := k) (C := C) F) :=
  ⟨fun c : C ↦ Module.Flat.trans ℤ k (ULift (F.obj c))⟩

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.LerayHirsch
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

set_option Elab.async true in
/-- Precomposition with a class ξ of degree e commutes with truncation, up to the shift by e: for
the map `φ` of families `(I →₀ TotalH N F) → (I →₀ TotalH M F)` given by `ξ`, truncating below `n`
and then applying `φ` is applying `φ` and then truncating below `n + e`. -/
lemma degreeTrunc_comp_precomp (ξ : H (C := C) M N e) :
    have φ := mapRange.linearMap (TotalH.comp (F := F) ξ.toTotalH).toIntLinearMap
    φ ∘ₗ degreeTrunc d n = degreeTrunc d (n + e) ∘ₗ φ := by
  aesop (add simp [lof_eq_of, comp_of]) (add safe (by omega))

/-! ### Long exact sequences of truncated families -/

/-! ### Dévissage from representable functors -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.PointsOfProperSchemes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.ProjSpace.coordRatio_mul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- Every open subset `V` of `Spec A` has an ideal `I` of `A` such that, for a ring map
`φ : A → B`, the morphism `Spec φ` lands in `V` iff `φ(I)` generates the unit ideal of `B`. -/
lemma exists_ideal_preimage_eq_top_iff {A : Type} [CommRing A] (V : (Spec (.of A)).Opens) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      specMap φ ⁻¹ᵁ V = ⊤ ↔ I.map φ = ⊤ := by
  -- The complement of `V` is the zero locus of an ideal `I`.
  let V' : Set (PrimeSpectrum A) := V.carrier
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, V'ᶜ = zeroLocus I :=
    (isClosed_iff_zeroLocus_ideal _).1 V.isOpen.isClosed_compl
  refine ⟨I, fun B _ φ ↦ ?_⟩
  calc specMap φ ⁻¹ᵁ V = ⊤
    _ ↔ comap φ ⁻¹' V' = Set.univ := TopologicalSpace.Opens.ext_iff
    _ ↔ comap φ ⁻¹' zeroLocus I = ∅ := by rw [← hI, Set.preimage_compl, Set.compl_empty_iff]
    _ ↔ zeroLocus (I.map φ : Set B) = ∅ := by
      rw [preimage_comap_zeroLocus, Ideal.map, zeroLocus_span]
    _ ↔ I.map φ = ⊤ := zeroLocus_empty_iff_eq_top

/-- Let `t` send points of `W` naturally to points of a scheme `Z` (`ht`). If a subfunctor `U` of
the points of `W` consists of the points whose image lands in an open subset `V` of `Z`, then `U`
is an open subfunctor. -/
lemma isOpenSubfunctor_of_landsIn {Z : Scheme}
    (t : ∀ {A : CommAlg k}, PointsIn (R := R) W A → (Spec ⟨A⟩ ⟶ Z))
    (ht : ∀ (A B : CommAlg k) (φ : A ⟶ B) (x : PointsIn W A),
      t (PointsIn.map φ x) = specMap φ.hom ≫ t x)
    {V : Z.Opens} (U : Subfunctor (algPointsOf k R W))
    (hU : ∀ (A : CommAlg k) (x : PointsIn W A), x ∈ U A ↔ LandsIn (t x) V) :
    IsOpenSubfunctor U := by
  intro A x
  obtain ⟨I, hI⟩ := exists_ideal_preimage_eq_top_iff (t x ⁻¹ᵁ V)
  refine ⟨I, fun B φ ↦ ?_⟩
  calc PointsIn.map φ x ∈ U B
    _ ↔ LandsIn (specMap (φ.hom : A →+* B) ≫ t x) V := by rw [hU, ht]
    _ ↔ specMap (φ.hom : A →+* B) ⁻¹ᵁ t x ⁻¹ᵁ V = ⊤ := eq_top_iff.symm
    _ ↔ I.map (φ.hom : A →+* B) = ⊤ := hI B φ.hom
    _ ↔ I.map φ.hom = ⊤ := by rw [Ideal.map_coe]

/-- A point of `W` with values in a `k`-algebra `A` lies over the composite
`Spec A ⟶ Spec k ⟶ Spec R`, so it is also a point of the base change of `W` to `k`. -/
lemma left_comp_hom {A : CommAlg k} (x : PointsIn W A) :
    x.down.left ≫ W.hom = specMap (algebraMap k A) ≫ specMap (algebraMap R k) :=
  x.down.w.trans (Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _))

lemma PointsIn.eq_of_left_eq {A : CommAlg k} {x y : PointsIn W A}
    (h_left : x.down.left = y.down.left) : x = y :=
  ULift.down_injective (OverMorphism.ext h_left)

/-- The image of a point `x` under `φ : A → B` has underlying morphism `Spec φ ≫ x`. -/
lemma PointsIn.map_left {A B : CommAlg k} (φ : A ⟶ B) (x : PointsIn W A) :
    (x.map φ).down.left = specMap φ.hom ≫ x.down.left := rfl

/-- A ring map `u : A → B` of `k`-algebras whose spectrum commutes with the structure maps to
`Spec k` induces the same morphism of spectra as some map of `k`-algebras `A → B`. -/
lemma exists_hom_specMap_eq {A B : CommAlg k} (u : CommRingCat.of A ⟶ CommRingCat.of B)
    (hu : Spec.map u ≫ specMap (algebraMap k A) = specMap (algebraMap k B)) :
    ∃ φ : A ⟶ B, specMap (φ.hom : A →+* B) = Spec.map u := by
  exact ⟨ofHom ⟨u.hom, ConcreteCategory.congr_hom (map_inj.1 ((Spec.map_comp ..).trans hu))⟩, rfl⟩

section SmoothAtlas

/-- Let `f : Y ⟶ Spec k` be smooth of relative dimension `d`. Each point `z` of `Y` lies in the
image of an open immersion `Spec A ⟶ Y` over `k`, where the `k`-algebra `A` is étale over the
polynomial ring in `d` variables. -/
lemma exists_etale_coordinates_of_smooth (d : ℕ) {Y : Scheme} (f : Y ⟶ Spec (.of k))
    [hf : SmoothOfRelativeDimension d f] (z : Y) :
    ∃ (A : CommAlg k) (j : Spec (.of A) ⟶ Y) (_ : IsOpenImmersion j) (coord : Fin d → A),
      z ∈ j.opensRange ∧
      j ≫ f = specMap (algebraMap k A) ∧
      (MvPolynomial.aeval (R := k) coord).toRingHom.Etale := by
  -- Affine opens `z ∈ V ⊆ Y` over `U ⊆ Spec k` with `Γ(U) → Γ(V)` standard smooth.
  obtain ⟨U, hU, V, hV, hz, hVU, h_smooth⟩ := hf.exists_isStandardSmoothOfRelativeDimension z
  obtain ⟨ρ, hρ⟩ : ∃ ρ : .of k ⟶ Γ(Spec (.of k), U), Spec.map ρ = hU.fromSpec := map_surjective _
  let σ : .of k ⟶ Γ(Y, V) := ρ ≫ f.appLE U V hVU
  let : Algebra k Γ(Y, V) := σ.hom.toAlgebra
  -- `Γ(U)` is étale over `k`, so `Γ(V)` is standard smooth over `k` and has étale coordinates.
  have hρ_etale : Etale (Spec.map ρ) := by rw [hρ]; infer_instance
  have hσ_smooth : σ.hom.IsStandardSmoothOfRelativeDimension d := by
    simpa [σ] using h_smooth.comp
      (etale_iff_isStandardSmoothOfRelativeDimension_zero.1 (Spec_iff.1 hρ_etale))
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin d) k →ₐ[k] Γ(Y, V), g.Etale :=
    hσ_smooth.toAlgebra.exists_etale_mvPolynomial
  have h_struct : hV.fromSpec ≫ f = Spec.map σ := by
    rw [Spec.map_comp, hρ, hU.SpecMap_appLE_fromSpec f hV hVU]
  refine ⟨.of k Γ(Y, V), hV.fromSpec, inferInstance, fun i ↦ g (MvPolynomial.X i),
    by rwa [hV.opensRange_fromSpec], h_struct, ?_⟩
  rwa [MvPolynomial.aeval_unique g] at hg

/-- Suppose the base change `Wₖ` of `W` to `k` is smooth of relative dimension `d`, and `t` sends
each point `x` of `W` with values in a `k`-algebra `A` (`PointsIn`) to the corresponding `A`-point
of `Wₖ`, naturally in `A` and compatibly with the two projections. Then each `z` in `Wₖ` has an open
neighbourhood `V` and an `EtaleChart` of `algPointsOf k R W`. Such a chart is a `k`-algebra `S` with
`d` étale coordinates together with a point `y` of `W` in `S` that embeds `Spec S` as an open
subfunctor. Its `locus` (the points `φ(y)` for `φ : S → A`) consists exactly of the `x` with `t x`
landing in `V` (`LandsIn`). -/
lemma exists_etaleChart_of_smooth (d : ℕ)
    [hW : SmoothOfRelativeDimension d (snd W.hom (specMap (algebraMap R k)))]
    (t : ∀ {A : CommAlg k}, PointsIn (R := R) W A →
      (Spec (.of A) ⟶ Limits.pullback W.hom (specMap (algebraMap R k))))
    (t_fst : ∀ {A : CommAlg k} (x : PointsIn W A),
      t x ≫ fst W.hom (specMap (algebraMap R k)) = x.down.left)
    (t_snd : ∀ {A : CommAlg k} (x : PointsIn W A),
      t x ≫ snd W.hom (specMap (algebraMap R k)) = specMap (algebraMap k A))
    (t_map : ∀ (A B : CommAlg k) (φ : A ⟶ B) (x : PointsIn W A),
      t (x.map φ) = specMap φ.hom ≫ t x)
    (z : (Limits.pullback W.hom (specMap (algebraMap R k)) : Scheme)) :
    ∃ V : (Limits.pullback W.hom (specMap (algebraMap R k))).Opens, z ∈ V ∧
      ∃ a : EtaleChart d (algPointsOf k R W),
        ∀ (A : CommAlg k) (x : PointsIn W A), x ∈ a.locus.obj A ↔ LandsIn (t x) V := by
  let b : Spec (.of k) ⟶ Spec R := specMap (algebraMap R k)
  obtain ⟨B, j, _, coord, hz, hj, h_etale⟩ :
      ∃ (B : CommAlg k) (j : Spec (.of B) ⟶ Limits.pullback W.hom b) (_ : IsOpenImmersion j)
        (coord : Fin d → B), z ∈ j.opensRange ∧ j ≫ snd W.hom b = specMap (algebraMap k B) ∧
          (MvPolynomial.aeval (R := k) coord).toRingHom.Etale :=
    exists_etale_coordinates_of_smooth d (snd W.hom b) z
  -- The point `y` of the chart is the open immersion `j : Spec B ⟶ Wₖ`, read in `W`.
  have h_w : (j ≫ fst W.hom b) ≫ W.hom = specMap (algebraMap k B) ≫ b := by
    rw [assoc, condition, reassoc_of% hj]
  let y : PointsIn (R := R) W B := ⟨homMk (j ≫ fst W.hom b) (h_w.trans (Spec.map_comp ..).symm)⟩
  have hy : t y = j := hom_ext (t_fst y) ((t_snd y).trans hj.symm)
  have t_inj {A : CommAlg k} {x x' : PointsIn W A} (h_eq : t x = t x') : x = x' :=
    PointsIn.eq_of_left_eq (by rw [← t_fst, h_eq, t_fst])
  -- A point is the image of `y` under an algebra map iff it factors through `j`.
  have h_range (A : CommAlg k) (x : PointsIn W A) :
      x ∈ (Subfunctor.range (pointMap y)).obj A ↔ LandsIn (t x) j.opensRange := by
    rw [landsIn_opensRange]
    constructor
    · rintro ⟨⟨φ⟩, hφ : y.map φ = x⟩
      exact ⟨CommRingCat.ofHom (φ.hom : B →+* A), by rw [← hφ, t_map, hy]⟩
    · rintro ⟨u, hu⟩
      obtain ⟨φ, hφ⟩ : ∃ φ : B ⟶ A, specMap (φ.hom : B →+* A) = Spec.map u :=
        exists_hom_specMap_eq u (by rw [← hj, reassoc_of% hu, t_snd])
      exact ⟨⟨φ⟩, t_inj (x := y.map φ) (by rw [t_map, hy, hφ, hu])⟩
  have h_inj (A : CommAlg k) : Function.Injective fun φ : B ⟶ A ↦ y.map φ := by
    intro φ ψ (h_eq : y.map φ = y.map ψ)
    have h_spec : specMap (φ.hom : B →+* A) ≫ j = specMap (ψ.hom : B →+* A) ≫ j := by
      rw [← hy, ← t_map, ← t_map, h_eq]
    simpa [cancel_mono, map_inj, ConcreteCategory.hom_ext_iff] using h_spec
  let chart : EtaleChart d (algPointsOf k R W) :=
    { coordRing := B, point := y, coordinate := coord, etale := h_etale, injective := h_inj
      isOpenSubfunctor := isOpenSubfunctor_of_landsIn t t_map _ h_range }
  exact ⟨j.opensRange, hz, chart, h_range⟩

end SmoothAtlas

end New.Variety

end ProperAtlas

/-!
## Homomorphisms from relations total on an fpqc cover

`New.Variety.exists_hom_of_rel` uses that representable functors are sheaves for the fpqc topology.
-/

section RelationDescent

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.GrothendieckTopology _root_.CategoryTheory.Sheaf _root_.CategoryTheory.Precoverage _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.AddGrpObj

/-- fpqc descent: let f : W → B be a homomorphism of commutative group objects over S and R a
relation between T-points of W and of A. Suppose R is stable under pull-back and under subtraction,
and x ≫ f = 0 whenever x is related to 0. If every member of an fpqc cover P of A is related to
some point of W, then there is a homomorphism F : A → B with y ≫ F = x ≫ f whenever x is related
to y. -/
lemma New.Variety.exists_hom_of_rel {S : AlgebraicGeometry.Scheme} {A B W : Over S} [AddObj A]
    [AddObj B] [AddObj W] (f : W ⟶ B) [IsAdditive f] (R : ∀ {T : Over S}, (T ⟶ W) → (T ⟶ A) → Prop)
    (h_nat : ∀ {T' T : Over S} {x : T ⟶ W} {y : T ⟶ A} (a : T' ⟶ T),
      R x y → R (T := T') (a ≫ x) (a ≫ y))
    (h_sub : ∀ {T : Over S} {x : T ⟶ W} {y : T ⟶ A} {x' : T ⟶ W} {y' : T ⟶ A},
      R x y → R x' y' → R (x - x') (y - y'))
    (h_ker : ∀ {T : Over S} (x : T ⟶ W), R x 0 → x ≫ f = 0) (P : Presieve A.left)
    (hP : P ∈ AlgebraicGeometry.Scheme.fpqcPrecoverage A.left)
    (h_total : ∀ (Z : AlgebraicGeometry.Scheme) (g : Z ⟶ A.left),
      @P Z g → ∃ x : Over.mk (g ≫ A.hom) ⟶ W, R x ((Over.mk (g ≫ A.hom)).homMk g)) :
    ∃ F : A ⟶ B, IsAdditive F ∧
      ∀ (T : Over S) (x : T ⟶ W) (y : T ⟶ A), R x y → y ≫ F = x ≫ f := by
  -- The points of `A` related to some point of `W` form a sieve `D`. It contains the fpqc cover, so
  -- it covers for the canonical topology, for which `B` is a sheaf: the values of `f` glue to `F`.
  let D : Sieve A :=
    { arrows _ y := ∃ x, R x y, downward_closed := fun ⟨x, hx⟩ a ↦ ⟨a ≫ x, h_nat a hx⟩ }
  have hD_fpqc : Sieve.overEquiv A D ∈ AlgebraicGeometry.Scheme.fpqcTopology A.left :=
    mem_toGrothendieck_iff_of_isStableUnderComposition.2
      ⟨P, hP, fun Z g hg ↦ ⟨_, _, 𝟙 _, h_total Z g hg, rfl⟩⟩
  have hD : D ∈ canonicalTopology (Over S) A := le_canonical _ _ ((mem_over_iff _ D).2 hD_fpqc)
  -- Two points related to the same `y` differ by a point related to `0`.
  have same_value {T : Over S} (x x' : T ⟶ W) (y : T ⟶ A) (hx : R x y) (hx' : R x' y) :
      x ≫ f = x' ≫ f := by
    have h_zero : R (x - x') 0 := by simpa using h_sub hx hx'
    rw [← sub_eq_zero, ← sub_comp, h_ker _ h_zero]
  -- The values `hy.choose ≫ f` form a compatible family on `D`.
  let values : Presieve.FamilyOfElements (yoneda.obj B) D.arrows := fun _ _ hy ↦ hy.choose ≫ f
  have h_compatible : values.Compatible := fun T₁ T₂ U a₁ a₂ y₁ y₂ hy₁ hy₂ h_eq ↦ by
    have h_rel : R (a₂ ≫ hy₂.choose) (a₁ ≫ y₁) := by
      simpa only [h_eq] using h_nat a₂ hy₂.choose_spec
    simpa [values, ← Category.assoc] using same_value _ _ _ (h_nat a₁ hy₁.choose_spec) h_rel
  obtain ⟨F, hF⟩ :
      ∃ F : A ⟶ B, ∀ (T : Over S) (y : T ⟶ A) (hy : ∃ x, R x y), y ≫ F = hy.choose ≫ f :=
    (isSheaf_yoneda_obj B D hD values h_compatible).exists
  have hF_spec (T : Over S) (x : T ⟶ W) (y : T ⟶ A) (hxy : R x y) : y ≫ F = x ≫ f := by
    have hy : ∃ x, R x y := ⟨x, hxy⟩
    exact (hF T y hy).trans (same_value _ x y hy.choose_spec hxy)
  refine ⟨F, isAdditive_of_universal ?_, hF_spec⟩
  -- Additivity on the projections `p`, `q` is local on `A × A`: test it on the points at which
  -- `p + q` is related to some `x` and `q` to some `x'`; there `p` is related to `x - x'`.
  have h_cover : D.pullback (fst A A + snd A A) ⊓ D.pullback (snd A A) ∈
      canonicalTopology (Over S) _ :=
    intersection_covering _ (pullback_stable _ _ hD) (pullback_stable _ _ hD)
  refine ((isSheaf_yoneda_obj B).isSeparated _ h_cover).ext fun T a ⟨⟨x, hx⟩, x', hx'⟩ ↦ ?_
  have h_diff : R (x - x') (a ≫ fst A A) := by simpa [comp_add] using h_sub hx hx'
  calc a ≫ (fst A A + snd A A) ≫ F
    _ = x ≫ f := by rw [← Category.assoc, hF_spec T x _ hx]
    _ = (x - x') ≫ f + x' ≫ f := by simp [sub_comp]
    _ = a ≫ (fst A A ≫ F + snd A A ≫ F) := by
      simp [← hF_spec T _ _ h_diff, ← hF_spec T _ _ hx', comp_add]

end RelationDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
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

section CrystallineTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Adic

variable {p : ℕ} [ThePrime p] (S : Type) [CommRing.{0} S]
  {B k : Type} [CommRing B] [CommRing k] (f : B →+* k)

/-- Restriction of scalars along S → B, from p-torsion-free p-complete B-algebras to p-torsion-free
p-complete S-algebras. -/
def CrysTest.restrictScalars [Algebra S B] : CrysTest B ⥤ CrysTest S :=
  lift _ (ι _ ⋙ restrictAlg S B) fun A ↦ A.property

end CrystallineTests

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

/-- The abelian-group-valued functor N : `New.Variety.AbFunctor` C on C has flat base change: M ⊗_S
H^n(N, Φ) → H^n(N, M ⊗_S Φ) is bijective for all n, all functors Φ to S-modules and all S-flat M. -/
def HasFlatBaseChange : Prop :=
  ∀ (S T M : Type) [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M]
      [Module T M] [IsScalarTower S T M] [Module.Flat S M] (Φ : C ⥤ ModuleCat S) (n : ℕ),
    Function.Bijective (baseChangeMap T M N Φ n)

/-! ### Cells and p-adic tests -/

namespace PadicTest

end PadicTest

open _root_.GRHReadable.New.Variety.PadicTest _root_.Int

/-! ### Completion, Witt vectors and functors of points -/

end PadicTests

/-!
## Flatness, reduction modulo an element and Witt vectors

* `New.Variety.pFlat`: the nonzero nonunit p♭ = ξ mod p of O♭. `New.Variety.IsPerfectTorsionFree` is
  the class of perfect, p♭-torsion-free O♭-algebras.
-/

section ReductionModP

open _root_.PrimeSpectrum _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.Function _root_.Module _root_.LinearMap _root_.WittVector _root_.Module.Flat _root_.GRHReadable.New.Period.Ainf _root_.TensorProduct.AlgebraTensorModule _root_.LocallyConstant _root_.GRHReadable.Nat _root_.Nat _root_.ZMod _root_.IsSMulRegular _root_.AlgebraicGeometry.StructureSheaf

variable (M S : Type _) {S' Λ : Type*} [CommRing M] [CommRing S] [CommRing S'] [Algebra M S]
  [AddCommGroup Λ] {f : S →+* S'} {p : ℕ} [ThePrime p]

/-! ### Locally constant functions on the prime spectrum -/

instance instAlgebraZModOFlat : Algebra (ZMod p) OFlat := algebra ..

deriving instance Algebra (ZMod p), IsScalarTower (ZMod p) OFlat for @CFlat p _

/-! ### The element p♭ -/

/-! ### Reduction modulo an integer, flatness and torsion -/

end ReductionModP

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.NoetherNormalization
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions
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

variable (k g v) in
/-- The point `v` lies on the cone of `g`: every homogeneous polynomial over `k` that vanishes at
`g` vanishes at `v`. The two tuples may have entries in different `k`-algebras. -/
def IsHomogeneousSolution : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃F : MvPolynomial ι k⦄, F.IsHomogeneous n → F.aeval g = 0 → F.aeval v = 0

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
-- module Solutions.GRHReadable.Lib.General.Algebra.CohomologyBaseChange
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flat base change in functor cohomology, and the base change adjunction for algebras

Cohomology here is H^n(N, Φ) = Ext^n(N, Φ) in the category of functors from C to abelian groups,
where Φ is a functor to S-modules. For a module M over an S-algebra T, the base change map
`New.Variety.baseChangeMap` goes from M ⊗_S H^n(N, Φ) to H^n(N, M ⊗_S Φ).
`New.Variety.HasFlatBaseChange N` says that this map is bijective for all S, T, Φ, n and all M flat
over S. The file proves bijectivity for N = ℤ[h_A], with h_A the functor represented by A, by the
Yoneda lemma, shows that for flat M the maps admit dévissage in N, and transfers bijectivity along
bijective comparisons. It also shows that base change of algebras is left adjoint to restriction of
scalars, and that ring maps send powers of p to powers of p.

## Main definitions and results

* `New.Variety.HasBaseChange.baseChangeMap_bijective_freeAb_reprBy`: the base change map is
  bijective for N = ℤ[h_A], by the Yoneda lemma.
* `New.Variety.HasBaseChange.devissage`: for M flat it admits dévissage, being compatible with the
  long exact sequences of short exact sequences.
* `New.Variety.Comparison.IsBijective.baseChangeMap_bijective_iff`: along a bijective comparison
  from an N with flat base change, base change by a flat M on the target holds exactly when the
  comparison stays bijective after tensoring the coefficients with M.
* `New.Variety.algBaseChangeAdj`: for a k-algebra S, the functor A ↦ S ⊗_k A
  (`New.Variety.algBaseChange`) is left adjoint to restriction of scalars
  (`New.Variety.restrictAlg`).
* `New.Variety.pointMap_algBaseChange_unit_bijective`: the base change S ⊗_k B represents Hom(B, -)
  on S-algebras.

Notions from other files:
* `New.Variety.moduleCoeff`: A functor F from C to k-modules, regarded as a functor to abelian
  groups, so that it can serve as the coefficients of cohomology.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.tensorWith`: For a module M over the S-algebra T, the functor X ↦ M ⊗_S X from
  S-modules to T-modules.

## Relation to the literature

The arguments are the usual ones: the Yoneda lemma, exactness of tensoring with a flat module, and
the tensor-hom adjunction.
-/

namespace New.Variety

/-! ## Flat base change in functor cohomology: representable case and dévissage -/

section TensorCohomology

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Function _root_.Module _root_.Module.Flat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.LongExactSeq _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor

variable {C C' : Type 1} [Category C] [Category C']
  {S T M : Type} [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M]
  [Module T M] [IsScalarTower S T M]
  {Φ : C ⥤ ModuleCat S} {Φ' : C' ⥤ ModuleCat S} {φ : C' ⥤ C} {N K : AbFunctor C} {N' : AbFunctor C'}
  {n : ℕ} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)

/-- Composition with a class e in Ext^a(N', N), as an S-linear map from H^n(N, Φ) to
H^(a+n)(N', Φ). -/
noncomputable def HasBaseChange.precompₗ (Φ : C ⥤ ModuleCat S) {N N' : AbFunctor C} {a n n' : ℕ}
    (e : H N' N a) (h : a + n = n') : H N (moduleCoeff Φ) n →ₗ[S] H N' (moduleCoeff Φ) n' where
  toFun := e.precomp _ h
  map_add' := map_add _
  map_smul' := by simp [smul_eq_push, push]

/-- The base change map M ⊗_S H^n(N, Φ) → H^n(N, M ⊗_S Φ) turns M ⊗ (composition with a class e,
`precompₗ`) into composition with e. -/
lemma HasBaseChange.baseChangeMap_lTensor_precompₗ {N N' : AbFunctor C} {a n n' : ℕ}
    (e : H N' N a) (h : a + n = n') (x : M ⊗[S] H N (moduleCoeff Φ) n) :
    baseChangeMap T M N' Φ n' ((precompₗ Φ e h).lTensor M x) =
      e.comp (baseChangeMap T M N Φ n x) h := by
  induction x with
  | add => simp [*]
  | tmul m x => simp [precompₗ, H.push]

/-- For M flat, the long exact sequence of Ext(–, Φ) of a short exact sequence X, tensored
with M. -/
noncomputable def HasBaseChange.tensoredSeq (M : Type) [AddCommGroup M] [Module S M] [Flat S M]
    (Φ : C ⥤ ModuleCat S) {X : ShortComplex (AbFunctor C)} (hX : X.ShortExact) : LongExactSeq where
  A n := .of (M ⊗[S] H X.X₃ (moduleCoeff Φ) n)
  B n := .of (M ⊗[S] H X.X₂ (moduleCoeff Φ) n)
  C n := .of (M ⊗[S] H X.X₁ (moduleCoeff Φ) n)
  f n := ((precompₗ Φ (mk₀ X.g) n.zero_add).lTensor M).toAddMonoidHom
  g n := ((precompₗ Φ (mk₀ X.f) n.zero_add).lTensor M).toAddMonoidHom
  δ n := ((precompₗ Φ hX.extClass n.one_add).lTensor M).toAddMonoidHom
  injective_f :=
    lTensor_preserves_injective_linearMap (precompₗ Φ (mk₀ X.g) _)
      (contravariant hX (moduleCoeff Φ)).injective_f
  exact_f_g n := lTensor_exact M ((contravariant hX (moduleCoeff Φ)).exact_f_g n)
  exact_g_delta n := lTensor_exact M ((contravariant hX (moduleCoeff Φ)).exact_g_delta n)
  exact_delta_f n := lTensor_exact M ((contravariant hX (moduleCoeff Φ)).exact_delta_f n)

/-- For M flat over S, with M a module over the S-algebra T, the maps M ⊗_S H^n(N, Φ) → H^n(N,
M ⊗ Φ) admit dévissage in N (`New.Variety.Devissage`): the four and five lemmas apply to them along
short exact sequences, and they are bijective for N = 0. -/
lemma HasBaseChange.devissage [Flat S M] :
    Devissage fun (N : C ⥤ Ab) (n : ℕ) ↦ baseChangeMap T M N Φ n := by
  -- For `M` flat, `M ⊗ –` of the long exact sequence of `Ext (–, Φ)` is again long exact, and
  -- `baseChangeMap` maps it to the long exact sequence of `Ext (–, M ⊗ Φ)`.
  let base {N : AbFunctor C} (n : ℕ) :
      M ⊗[S] H N (moduleCoeff Φ) n →+ H N (moduleCoeff (Φ ⋙ tensorWith T M)) n :=
    (baseChangeMap T M N Φ n).toAddMonoidHom
  have h_hom (X : ShortComplex (AbFunctor C)) (hX : X.ShortExact) :
      Hom (tensoredSeq M Φ hX) (contravariant hX (moduleCoeff (Φ ⋙ tensorWith T M)))
        base base base :=
    { comm_f := fun _ x ↦ baseChangeMap_lTensor_precompₗ _ _ x
      comm_g := fun _ x ↦ baseChangeMap_lTensor_precompₗ _ _ x
      comm_delta := fun _ x ↦ baseChangeMap_lTensor_precompₗ _ _ x }
  refine ⟨⟨fun hX ↦ (h_hom _ hX).four_lemma⟩, fun N hN ↦ ?_, fun X hX ↦ (h_hom X hX).five_lemma⟩
  -- For the zero functor both sides are trivial.
  have (F : AbFunctor C) (n : ℕ) : Subsingleton (H N F n) := subsingleton_of_id_eq_zero hN F n
  simp [nontriviality, AllBijective, Bijective, Surjective]

end TensorCohomology

/-! ## Base change of algebras as left adjoint to restriction of scalars -/

end New.Variety

/-!
## Ring maps and powers of p

A ring map `f : A → B` sends powers of p to powers of p; this is the condition under which it
induces a map of localisations `A[1/p] → B[1/p]`.
-/

/-- Every ring map f : A → B maps the powers of a natural number p in A into the powers of p
in B. -/
lemma New.Variety.powers_le_comap_powers (p : ℕ) {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) :
    Submonoid.powers (p : A) ≤ (Submonoid.powers (p : B)).comap f := by
  simp [Submonoid.powers_le]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.ExtCocycles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ext¹ classes of cocycles of functors, and contraction on exterior algebras

For functors `N`, `F` from `C` to abelian groups (`New.Variety.AbFunctor C`),
`New.Variety.TotalH N F = ⨁ₙ Extⁿ(N, F)` is the total Ext group. Its Yoneda product is
`New.Variety.TotalH.comp x y`, with `x` first. A morphism `f` gives the class
`New.Variety.TotalH.homClass f` of degree 0, and `New.Variety.TotalH.map Φ` applies an exact functor
`Φ` degree by degree. The file proves a sign rule for connecting classes and attaches to a 1-cocycle
a class in `Ext¹`. For a semilinear map `φ = (φ₀, φ₁) : M → T' × M'`, it also defines
`New.Variety.contraction φ : ⋀ M → ⋀ M'`, which contracts with `φ₀` and applies `φ₁` to the
remaining factors, and proves a product rule for it.

## Main definitions and results

* `New.Variety.TotalH.extClass_sign_comm`: the connecting classes of a short exact sequence of
  functors `Ψ → Ξ → Φ` commute with a class of degree `a` up to the sign `(-1) ^ a`.
* `New.Variety.Cocycle`, `New.Variety.Cocycle.cohomClass`: a 1-cocycle from `F` to `G` twists
  `G × F` into an extension of `F` by `G`, hence a class in `Ext¹(F, G)`.
* `New.Variety.contraction_mul`: `New.Variety.contraction φ` is a graded derivation along
  `New.Variety.exteriorMapSnd φ`, the ring map of `φ₁`.

Notions from other files:
* `New.Variety.abTensor`: The pointwise tensor product over ℤ of two such functors, as a bifunctor.
* `New.Variety.restrictAlong`: For φ: C' → C, the functor N ↦ N∘φ from functors on C to functors on
  C', with values in D.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

/-!
## Ext¹ classes of 1-cocycles and signs of connecting classes

* `New.Variety.abTensor_shortExact`: tensoring with a short exact sequence of functors whose
  quotient is flat gives a short exact sequence.
* `New.Variety.Gm`: the unit group of a commutative ring, as a functor to abelian groups.
-/

/-!
## Contraction of exterior algebras along a semilinear map

* `New.Variety.contraction_one`, `New.Variety.contraction_ι_mul`: the recursion that determines
  `New.Variety.contraction φ`.
-/

section Contraction

open _root_.ExteriorAlgebra _root_.CliffordAlgebra

namespace New.Variety

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (φ : M →ₛₗ[a] T' × M')

/-- The map `exteriorMap m` acts on the scalar (degree zero) part through the ring map `a`. -/
lemma algebraMapInv_exteriorMap (m : M →ₛₗ[a] M') (x : ExteriorAlgebra T M) :
    algebraMapInv (exteriorMap m x) = a (algebraMapInv x) := by
  induction x using left_induction with
  | algebraMap r => simp [algebraMapInv, Algebra.algebraMap_eq_smul_one]
  | add x x' ih ih' => simp [ih, ih']
  | ι_mul x m ih => simp [algebraMapInv]

/-- The graded Leibniz rule for `contraction φ` along the ring map `exteriorMapSnd φ`. The sign
when the contraction passes `x` comes from the grade involution `exteriorMap s`, induced by the
map `s = -1` on `M'`. -/
lemma contraction_mul {s : M' →ₗ[T'] M'} (hs : ∀ m : M', s m = -m) (x y : ExteriorAlgebra T M) :
    contraction φ (x * y) =
      exteriorMap s (exteriorMapSnd φ x) * contraction φ y +
        contraction φ x * exteriorMapSnd φ y := by
  induction x using left_induction with
  | algebraMap => simp [Algebra.algebraMap_eq_smul_one]
  | add x x' ih ih' =>
    simp only [add_mul, map_add, ih, ih']
    abel
  | ι_mul x m ih =>
    -- Expand both sides by `contraction_ι_mul`; the sign comes from `s m = -m`.
    simp [ih, hs, mul_assoc, mul_add, sub_mul]
    abel

end New.Variety

end Contraction
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- For φ: C' → C and a section q of X∘φ, the functor a ↦ (φ(a), q(a)) from C' to the category
of elements of X. -/
def sectionLift (q : (φ ⋙ X).sections) : C' ⥤ X.Elements where
  obj c := X.elementsMk (φ.obj c) (q.1 c)
  map f := ⟨φ.map f, q.2 f⟩

/-! ### Total cohomology over a slice -/

/-! ### Tests over a ring, coefficients, families of ideals, theories -/

variable {A : Type}
  [CommRing A]
  {ℓ : ℕ}
  (ι : C ⥤ CommRingCat.{0})

/-- For a functor ι from C to commutative rings, ideals I_c (the field `ideal c`) of ι(c) such that
I_b is generated by the image of I_a for every morphism a → b. -/
structure IdealFamily where
  /-- The ideal `ideal c` (I_c) of the ring `ι.obj c`. -/
  ideal (c : C) : Ideal (ι.obj c)
  /-- For every morphism `f : a ⟶ b`, the image of `ideal a` generates `ideal b`. -/
  map_eq {a b : C} (f : a ⟶ b) : (ideal a).map (ι.map f).hom = ideal b

variable {ι : C ⥤ CommRingCat.{0}}
  (I : IdealFamily ι)

/-- The pull-back of a compatible family of ideals I along a functor φ: C' → C, with ideal
I_{φ(c')} at the object c'. -/
def IdealFamily.whisker (φ : C' ⥤ C) : IdealFamily (φ ⋙ ι) where
  ideal c := I.ideal (φ.obj c)
  map_eq f := I.map_eq (φ.map f)

/-- Let `I` be a compatible family of ideals of the rings `ι c`, for `ι` a functor on the category
`C`. Off the closed locus of `I c` the family becomes the unit ideal: if `m` does not contain
`I c`, some `a ∉ m` has `I d = ⊤` along every map `c ⟶ d` that inverts `a`. -/
lemma IdealFamily.exists_notMem_eq_top {c : C} {m : Ideal (ι.obj c)} (h_not_le : ¬I.ideal c ≤ m) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map (X := c) (Y := d) f a) → I.ideal d = ⊤ := by
  -- any `a ∈ I.ideal c` outside `m` will do: a map that inverts `a` puts a unit into `I.ideal d`
  obtain ⟨a, haI, ham⟩ := SetLike.not_le_iff_exists.1 h_not_le
  exact ⟨a, ham, fun d f hf ↦
    eq_top_of_isUnit_mem _ ((I.map_eq f).le (mem_map_of_mem _ haI)) hf⟩

/-- The quotient of G whose value at c is G(c) modulo the sections killed by every map c → d with
I_d = 0. -/
def IdealFamily.zerosCoeff (G : AbFunctor C) {ι : C ⥤ CommRingCat.{0}} (I : IdealFamily ι) :
    AbFunctor C where
  obj c := .of (G c ⧸ AddSubgroup.ofSub
      {x : G.obj c | ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map (X := c) (Y := d) f x = 0}
      ⟨0, by simp⟩ (by simp_all))
  map f := AddCommGrpCat.ofHom
    (QuotientAddGroup.map _ _ (G.map f).hom fun x hx d g hd ↦ by simpa using hx d (f ≫ g) hd)

/-- The quotient morphism from G to `New.Variety.IdealFamily.zerosCoeff`, sending each section to
its class. -/
def IdealFamily.toZerosCoeff (G : AbFunctor C) {ι : C ⥤ CommRingCat.{0}}
    (I : IdealFamily ι) : G ⟶ I.zerosCoeff G where
  app _ := AddCommGrpCat.ofHom (mk' _)

/-- Let `G` be a functor from the category `C` to abelian groups and `I` a family of ideals on `C`.
At an object `d` where the ideal `I.ideal d` is zero, the quotient map from `G d` to
`I.zerosCoeff G d` is bijective: a section that dies along every map to an object where `I` is zero
dies along the identity of `d`. -/
lemma IdealFamily.bijective_toZerosCoeff (G : AbFunctor C) {ι : C ⥤ CommRingCat.{0}}
    (I : IdealFamily ι) (d : C) (h_bot : I.ideal d = ⊥) :
    Bijective (I.toZerosCoeff G d) := by
  -- a section that dies wherever `I` does dies along the identity of `d`, since `I.ideal d = ⊥`
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, mk_surjective⟩
  have h_dies : ∀ (e : C) (f : d ⟶ e), I.ideal e = ⊥ → G.map f x = 0 := (eq_zero_iff x).1 hx
  simpa using h_dies d (𝟙 d) h_bot

/-! ### The theory of locally constant functions -/

end Theories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.HolomorphicIntegrals
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Strong operator integrals, analyticity of parameter integrals, and Hua's integral bound

In the strong integral, operator-valued functions are integrated vector by vector, so no
measurability in the operator norm is needed. In the results on analytic families, E is a
finite-dimensional complex normed space, K a compact R₁ space and f : E → K → ℂ a family of
functions on K with parameter in E. The file also contains the Schwarz lemma in normed spaces,
holomorphy of dominated parameter integrals, a uniqueness result for analytic functions along
submersions, and Euler's beta integral together with Hua's bound for negative powers of
determinants.

## Main definitions and results

* `New.strongIntegral`: the operator `x ↦ ∫ y, F y x ∂μ`, when this map is a bounded operator.
* `New.DiscreteSeries.IsAnalyticFamily`: the map x ↦ f(x, ·) into the Banach space C(K, ℂ) is
  analytic at a point.
* `New.DiscreteSeries.IsAnalyticFamily.analyticAt_integral`: then x ↦ ∫ f(x, k) dμ(k) is analytic,
  for a finite Borel measure μ.
* `New.analyticAt_of_eventually_differentiableAt`: a map between finite-dimensional complex spaces
  that is differentiable near p is analytic at p.
* `New.eventually_differentiableAt_integral`: an integral of holomorphic functions of a parameter in
  a finite-dimensional space, dominated by an integrable function, is holomorphic.
* `New.hua_integral_le`: Hua's bound for the integral of a negative power of `|det (M + Yᴴ Y)|`,
  where `Y = X S + A`, over the rows of `X`, one row at a time;
  `New.lintegral_norm_det_add_inv_pow_le` is a cruder form for `Y = S X + c` and at least seven
  columns.

## Relation to the literature

Known result: an upper bound for Hua's determinant integral. The integral is bounded only from
above, with an affine change of the rows, instead of being computed exactly. Source: Hua, Harmonic
Analysis of Functions of Several Complex Variables in the Classical Domains, AMS 1963.
-/

/-! ## The strong integral of a family of bounded operators -/

/-!
## Analytic maps into C(K, ℂ) and analyticity of differentiable maps

The idea is Cauchy's formula in one coordinate at a time, the circle being adjoined to K.
The strong integral `New.strongIntegral` serves here as the functional f ↦ ∫ f dμ on C(K, ℂ)
(`New.strongIntegral_eval`).
-/

/-! ## The Schwarz lemma, holomorphic parameter integrals, Mellin integrals -/

section HolomorphicIntegral

open _root_.Complex _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.Module _root_.Set

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- A map P between complex normed spaces that is complex differentiable at 0 and satisfies
P(w + w) = P(w) + P(w) for all w equals its derivative at 0, so is ℂ-linear. -/
lemma New.eq_fderiv_of_double (P : E → F) (hP : DifferentiableAt ℂ P 0)
    (h_double : ∀ w : E, P (w + w) = P w + P w) (w : E) :
    P w = fderiv ℂ P 0 w := by
  -- The difference quotients `2 ^ n • (P ((2 ^ n)⁻¹ • w) - P 0)` tend to the derivative at `0`,
  -- and by the doubling rule they are all equal to `P w`.
  have h_zero : P 0 = 0 := by simpa using h_double 0
  have h_half (x : E) : (2 : ℂ) • P ((2 : ℂ)⁻¹ • x) = P x := by
    rw [two_smul, ← h_double, ← two_smul ℂ, smul_inv_smul₀ two_ne_zero]
  have quotient_eq (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • w) - P 0) = P w := by
    rw [zero_add, h_zero, sub_zero]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_inv_rev, mul_smul, mul_smul, h_half, ih]
  have h_norm : Filter.Tendsto (fun n : ℕ ↦ ‖(2 : ℂ) ^ n‖) .atTop .atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  exact tendsto_const_nhds_iff.1 ((hP.hasFDerivAt.lim w h_norm).congr quotient_eq)

end HolomorphicIntegral

/-!
## Submodules as complex normed spaces

A submodule of a complex normed space is a normed space over ℂ, for the seminormed group structure
that comes from its normed group structure.
-/

/-! ## Analytic functions vanishing on the image of a submersion -/

/-!
## Euler's beta integral and Hua's integral bound

The integrals are lower Lebesgue integrals with values in `[0, ∞]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CharacterTheory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of finite groups: averages, virtual characters and central projections

This file sets up the character theory of a finite group `G` that is used for the characters of
`GL n` over a finite field. From Wedderburn's theorem it derives criteria for irreducibility.

## Main definitions and results

* `New.IsIrreducibleChar`: characters of norm one that satisfy the convolution identity with every
  class function.
* `New.virtualChars S G`: the `S`-span of the characters, a subalgebra of `G → ℂ`; for `S = ℤ` these
  are the virtual characters, for `S = ℕ` the characters (`New.isChar_of_mem_virtualChars`).
* `New.IsCentralProj`: central idempotents e of the group algebra ℂ[H] of any group H. Their
  coefficients are class functions; 1 − e, the image of e under a ring endomorphism of ℂ and tensor
  products are again central idempotents.
* `New.IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast`,
  `New.IsClassFunction.mem_virtualChars`, `New.IsClassFunction.exists_eq_mul_groupAlgElem_mul`:
  criteria for a class function `f` to be an irreducible character, for `f` to be a combination of
  characters with coefficients in a given semiring, and for an element of `ℂ[G]` to be recovered
  from its product with `New.groupAlgElem f`. They are collected in
  `New.isIrreducibleChar_and_mem_virtualChars_and_exists_mul`.
* `New.IsCentralProj.isChar_card_mul_coeff`: for a central idempotent `e` of `ℂ[G]`, the function
  `g ↦ |G| · e(g)` is a character. Its pairing with any character is the rank of an idempotent, so a
  natural number. It is the character of a representation of dimension at most `|G|`
  (`New.IsCentralProj.exists_character_eq_and_finrank_le_card`), so the coefficients of `e` have
  norm at most `1` (`New.IsCentralProj.norm_coeff_le_one`).
* `New.IsCentralProj.self_adjoint`, `New.IsCentralProj.sum_norm_sq_conv_le`: a central idempotent of
  `ℂ[G]` acts self-adjointly for every `G`-invariant form that is sesquilinear for `σ⁻¹ ∘ conj ∘ σ`,
  complex conjugation transported along an automorphism `σ` of `ℂ`. So it acts as an orthogonal
  projection in every unitary representation. Hence convolution with it does not increase `ℓ²`
  norms.
-/

noncomputable section

/-!
## Averages, inner products, characters and group algebra elements

The basic definitions: `New.finMean`, `New.classInner`, `New.groupAlgElem` (a function `f` as the
element `∑ g, f g • g` of the group algebra), `New.IsChar`, `New.IsClassFunction` and
`New.IsIrreducibleChar`.
-/

namespace New

variable {G : Type*} [Group G] [Finite G] (f h : G → ℂ)

/-- The average of a complex function f on a finite type G: the sum of its values divided by the
cardinality of G. -/
def finMean : ℂ := finsum f / Nat.card G

/-- The inner product ⟨f, h⟩ of complex functions on a finite set: the average over g of conj
f(g) · h(g). -/
def classInner : ℂ := finMean fun g ↦ starRingEnd ℂ (f g) * h g

end New

/-! ## Integrality of central projections -/

/-! ## Central projections as orthogonal projections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Completion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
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

open _root_.GRHReadable.New.Variety.CoeffAction _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ModuleCat _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.New.Variety.H _root_.GRHReadable.Finset _root_.Finset _root_.Fact

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S]
  {N G : AbFunctor C} {N' G' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S}
  {Φ' : C' ⥤ ModuleCat S} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶ G} {p : ℕ}
  {B : Type _} [CommRing B] [Algebra S B] {W : Type _} [CommRing W] {π : W}
  {X E Y F : Type*} [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]
  [AddCommGroup Y]

/-! ### Derived completeness -/

/-- The partial sums `t 0 = 0`, `t (j + 1) = t j + π ^ j • y j (t j)` of a series whose `j`-th term
may depend on the partial sum before it. -/
def partialSums (π : W) (y : ℕ → X → X) : ℕ → X
  | 0 => 0
  | j + 1 => partialSums π y j + π ^ j • y j (partialSums π y j)

/-! ### Reduction modulo a scalar and the adic step -/

/-! ### p-adic completion of algebras and modules -/

lemma IsCompleteTorsionFree.isSMulRegular_natCast [ThePrime p] (hB : IsCompleteTorsionFree B) :
    IsSMulRegular B (p : S) :=
  fun _ _ hxy ↦ hB.regular (mod_cast hxy)

open _root_.AdicCompletion _root_.GRHReadable.New.Adic _root_.Submodule.Quotient _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHReadable.New.Variety.Comparison _root_.LinearEquiv

/-- The linear map `j` induces a bijection of the `p`-adic completions. -/
abbrev IsCompletionBijective (p : ℕ) (j : X →ₗ[W] E) : Prop :=
  Bijective (AdicCompletion.map (span {(p : W)}) j)

/-- An algebra map that is onto modulo `p` and injective modulo every power of `p` is bijective
on the `p`-adic completions. -/
lemma IsCompletionBijective.of_dvd_sub_of_pow_dvd {B' : Type*} [CommRing B'] [Algebra S B']
    (κ : B →ₐ[S] B') (h_approx : ∀ y : B', ∃ x : B, (p : B') ∣ y - κ x)
    (h_dvd : ∀ (n : ℕ) (x : B), (p : B') ^ n ∣ κ x → (p : B) ^ n ∣ x) :
    IsCompletionBijective p κ.toLinearMap := by
  -- modulo each `p ^ n`, `κ` is injective
  have h_inj (n : ℕ) : Injective (κ.toLinearMap.reduceModIdeal (span {(p : S)} ^ n)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨b⟩
    simpa [quot_mk_eq_mk, span_singleton_pow, mem_span_singleton, Ideal.map_span] using h_dvd n b
  refine ⟨fun x y e ↦ AdicCompletion.ext fun n ↦ h_inj n (congrArg (fun z ↦ z.val n) e :),
    map_surjective_of_mkQ_comp_surjective ?_⟩
  -- modulo `p`, `κ` is onto
  rintro ⟨b'⟩
  simpa [quot_mk_eq_mk, Submodule.Quotient.eq, mem_span_singleton, dvd_sub_comm, Ideal.map_span]
    using h_approx b'

/-- Every element of the `p`-adic completion of `B` is congruent modulo `p` to the image of an
element of `B`. -/
lemma exists_dvd_sub_algebraMap (y : PrincipalCompletion B p) :
    ∃ x : B, (p : PrincipalCompletion B p) ∣ y - algebraMap B (PrincipalCompletion B p) x := by
  obtain ⟨x, hx⟩ := exists_approx y 1
  -- the coercion of `x` into the completion is, by definition, the algebra map
  exact ⟨x, by simpa using hx⟩

/-- The map from `B` to its `p`-adic completion `PrincipalCompletion B p` is bijective on the
`p`-adic completions. -/
lemma isCompletionBijective_completion :
    IsCompletionBijective p (toAlgHom S B (PrincipalCompletion B p)).toLinearMap :=
  .of_dvd_sub_of_pow_dvd _ (fun y ↦ exists_dvd_sub_algebraMap y) fun _ _ ↦ pow_dvd_iff.mp

/-- If `j : X → E` is bijective on the `p`-adic completions, every linear map from `X` to a
`p`-adically complete module extends uniquely along `j`. -/
lemma IsCompletionBijective.linearMap_comp_bijective {j : X →ₗ[W] E}
    (h_bij : IsCompletionBijective p j) [Module W Y] [IsAdicComplete (span {(p : W)}) Y] :
    Bijective fun f : E →ₗ[W] Y ↦ f ∘ₗ j := by
  -- The inverse extends `g`: map `E` to its completion, identify that with the completion of `X`
  -- by `h_bij`, apply the completion of `g`, and use that `Y` is its own completion.
  let I : Ideal W := span {(p : W)}
  let extend (g : X →ₗ[W] Y) : E →ₗ[W] Y :=
    (ofLinearEquiv I Y).symm.toLinearMap ∘ₗ
      (AdicCompletion.map I g ∘ₗ (ofBijective _ h_bij).symm.toLinearMap).restrictScalars W ∘ₗ of I E
  refine bijective_iff_has_inverse.mpr ⟨extend, fun f ↦ ?_, fun g ↦ ?_⟩
  · ext y
    simp [extend, I, ← map_of, ← AdicCompletion.map_comp_apply, symm_apply_eq]
  · ext x
    simp [extend, I, ← map_of, symm_apply_eq]

variable (S p)

/-- The functor sending an S-module to its p-adic completion. -/
def moduleCompletion : ModuleCat S ⥤ ModuleCat S :=
  CategoryTheory.Functor.mk _ fun f ↦
    ofHom (LinearMap.restrictScalars S (AdicCompletion.map (span {↑p}) f.1))

/-- The `p`-adic completion functor on `S`-modules is additive. -/
instance instAdditiveModuleCatModuleCompletion : (moduleCompletion S p).Additive := ⟨hom_ext (map_ext'' _ rfl)⟩

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Charts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Power series charts Λ⟦z⟧ in A_inf: Weierstrass division and fixed elements

A chart `c` presents a power series ring `S = Λ⟦z⟧` inside `New.Period.Ainf` (A_inf), the Witt
vectors of the tilt `New.Period.OFlat` of the integers of `ℂ_p`. Here `Λ` is the ring of Witt
vectors of the field with `p ^ f` elements, and `z = [ϖ^♭]` is the Teichmüller lift of the chart's
element `ϖ^♭ = c.varpiFlat` of the tilt (`c.seriesMap_X`). The chart sends `X ^ e * A + p`, where
`A` is the unit series `c.unitSeries`, to a generator `E` of the kernel of Fontaine's map `θ`
(`New.Period.theta`). ξ = `New.Period.xi` also generates the kernel of `θ`. `New.Gp p` = G_p, the
absolute Galois group of `ℚ_p`, acts on A_inf; the class `ThePrime p` fixes the prime `p`
throughout. The maps `θ ∘ φ^{-n}` show that elements of the tilt fixed by the Galois elements fixing
`S` are approximated from `S`. `S`-linear maps of A_inf extend to B^+ = `BPlus` = A_max[1/p], where
A_max = `Amax` has image `amaxImage` in B^+.

This file constructs charts and their ring `S`, and gives A_inf a topological basis over `S`. It
proves that Frobenius preserves `S` and proves Weierstrass division by `φ^n E`. It studies the maps
`θ ∘ φ^{-n}` and proves the approximation theorem for fixed elements of the tilt. The extension of
`S`-linear maps to B^+ is treated in `Lib.PadicHodge.Kisin.Bicommutant`.

## Main definitions and results

* `New.Lift.Chart.φ`: Frobenius preserves `S`. `New.Lift.Chart.weierstrass_division`: division by
  `φ^n E`.
* `New.Lift.thetaPhiInv`: the map `θ ∘ φ^{-n}` to the integers of `ℂ_p`. Modulo `p` it is the `n`-th
  component of the reduction modulo `p` (`New.Lift.mk_thetaPhiInv_eq_coeff`), and its kernel is
  generated by `φ^n E` (`New.Lift.frobE_dvd_iff`).
* `New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`: the approximation theorem, from Ax's theorem
  (`New.Period.ax_mem_closure_fixedField`) and `New.Lift.Chart.mem_of_fixed_thetaPhiInvS`.

Notions from other files:
* `New.Lift.AdicBasis`: A topological basis of `M` over `S` for the `I`-adic topology: vectors `b i`
  whose finite combinations are dense, with linear forms `coord i` on `M` that read off the
  coefficients of a finite combination.
* `New.Period.FrobGal`: The monoid ℕ × G_p; the pair (n, g) acts on A_inf as φ^n g.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift

/-!
## Charts, Frobenius and Weierstrass division

* `New.Lift.Chart.dvd_smul_sub_of_fixesLambda`, `New.Lift.Chart.smul_theta_of_fixesThetaZ`: the
  Galois action on `S` is controlled by the action on `Λ` and on `z`.
-/

section Chart

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Ainf _root_.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.Fact _root_.NeZero _root_.IsLocalRing _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.WittVector _root_.WithIdeal

variable {p : ℕ} [ThePrime p] (f : ℕ+)

/-! ### The ring of constants -/

deriving instance Algebra (WittFq f) for @WittCFlat p _

/-! ### Charts and their existence -/

end Chart

/-!
## The maps θφ^{-n} and approximation of fixed elements

An element of the tilt is a sequence of components `PreTilt.coeff n` in the integers of `ℂ_p` modulo
`p`, each the `p`-th power of the next; `constantCoeff` is reduction of Witt vectors modulo `p`.

* `New.Lift.thetaPhiInv`: the map θ ∘ φ^{-n}; modulo `p` it reads off the `n`-th component
  (`New.Lift.mk_thetaPhiInv_eq_coeff`), and its kernel is generated by φ^n E
  (`New.Lift.frobE_dvd_iff`).
* `New.Lift.Chart.mem_of_fixed_thetaPhiInvS`: Galois theory for the values of these maps on `S`,
  which are algebraic over `ℚ_p`.
* `New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`: an element of the tilt fixed by the
  Galois elements that fix `S` has each component approximated by values on `S`.
-/

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.IsogenyFlatness
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Isogenies: factorisation of homomorphisms, finiteness and flatness

Two facts on isogenies. Over an Artinian ring, a homomorphism that kills the kernel of an isogeny
factors through it. Over a local ring, a quasi-finite surjective homomorphism of abelian schemes is
an isogeny.

* `New.Variety.exists_isAdditive_comp_eq_of_isIsogeny`: over an Artinian ring, a homomorphism that
  kills the kernel of an isogeny `f`, tested on finite local algebras, factors through `f`.
* `New.Variety.isIsogeny_of_locallyQuasiFinite`: over a local ring, a locally quasi-finite
  surjective homomorphism of abelian schemes is finite and flat.

Notions from other files:
* `New.specOver`: The spectrum of an R-algebra B, as a scheme over Spec R.
* `New.IsAbelianScheme`: A commutative group scheme that is smooth and proper over the base, and on
  which multiplication by every m ≠ 0 is surjective.
* `New.IsIsogeny`: A homomorphism that is finite, flat and surjective.

## Relation to the literature

Known result: Factorisation through an isogeny, and quasi-finite surjective homomorphisms of abelian
schemes are finite flat. Here an abelian scheme means a smooth and proper commutative group scheme
on which multiplication by every m ≠ 0 is surjective; the base is an Artinian ring for the first
result and a local ring for the second. Source: B. Edixhoven, G. van der Geer, B. Moonen, Abelian
Varieties (draft), ch. IV §3; The Stacks project, Section 0BF9; EGA IV and S. Bosch, W.
Lütkebohmert, M. Raynaud, Néron Models (1990) 7.3, 8.1.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Category _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.AlgebraicGeometry.HasRingHomProperty _root_.CategoryTheory.MorphismProperty _root_.RingHom _root_.Algebra.RingHom _root_.Module _root_.AlgebraicGeometry.Flat _root_.RingHom.Flat _root_.Module.Flat _root_.LinearMap _root_.IsLocalRing _root_.Module.IsLocalRing _root_.CategoryTheory.Over _root_.CategoryTheory.MorphismProperty.Over _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.IsLocalization _root_.IsLocalization.AtPrime _root_.CategoryTheory.AddMonObj

/-- Let D be a local R-algebra whose maximal ideal 𝔪_D is generated by the maximal ideal 𝔪_R of R,
and let P be a D-algebra that is flat over R. Then 𝔪_D ⊗[D] P → P is injective. -/
lemma rTensor_subtype_maximalIdeal_injective_of_map_eq_of_flat {R D P : Type} [CommRing R]
    [IsLocalRing R] [CommRing D] [IsLocalRing D] [CommRing P] [Algebra R D] [Algebra D P]
    [Algebra R P] [IsScalarTower R D P]
    (max_eq : (maximalIdeal R).map (algebraMap R D) = maximalIdeal D) (h_flat : Module.Flat R P) :
    Function.Injective ((maximalIdeal D).subtype.rTensor P) := by
  -- `𝔪_D ⊗[D] P` is a quotient of `𝔪_R ⊗[R] P`, which injects into `P` as `P` is flat over `R`.
  let a : D ⊗[R] maximalIdeal R →ₗ[D] D :=
    liftBaseChange D ((Algebra.linearMap R D).domRestrict (maximalIdeal R))
  have range_eq : maximalIdeal D = a.range := by
    simpa [a, Ideal.map, Ideal.span, Algebra.coe_linearMap] using max_eq.symm
  let e := (AlgebraTensorModule.cancelBaseChange R D P P (maximalIdeal R)).symm
  rw [← lTensor_inj_iff_rTensor_inj, range_eq]
  -- it is enough to prove injectivity after composing with a surjection onto `P ⊗[D] 𝔪_D` and
  -- with `P ⊗[D] D ≅ P`
  have onto : Function.Surjective (lTensor P a.rangeRestrict ∘ e) :=
    (lTensor_surjective P a.surjective_rangeRestrict).comp e.surjective
  suffices h_inj : Function.Injective (⇑(TensorProduct.rid D P) ∘ ⇑(lTensor P a.range.subtype) ∘
      ⇑(lTensor P a.rangeRestrict) ∘ ⇑e) from .of_comp_right (.of_comp h_inj) onto
  -- the composite is the map `𝔪_R ⊗[R] P → P`, injective as `P` is flat over `R`
  have h_comp : (⇑(TensorProduct.rid D P) ∘ ⇑(lTensor P a.range.subtype) ∘
      ⇑(lTensor P a.rangeRestrict) ∘ ⇑e) =
        ⇑(TensorProduct.rid R P) ∘ ⇑(lTensor P (maximalIdeal R).subtype) := by
    ext x
    induction x with simp_all [a, e]
  rw [h_comp]
  exact (TensorProduct.rid R P).injective.comp (iff_lTensor_injective'.1 h_flat (maximalIdeal R))

namespace New.Variety

/-- For a commutative group scheme B over S, with x : T → B and y : Y → B, the sum map T × Y → B,
`(a, t) ↦ x a + y t`, inherits from `x` and from the structure map of `Y` every multiplicative
property that is stable under base change. -/
lemma fst_comp_add_snd_comp_left_mem {S : Scheme.{0}} {B T Y : Over S} [AddObj B]
    {Q : MorphismProperty Scheme}
    [IsMultiplicative Q] [Q.IsStableUnderBaseChange] {x : T ⟶ B} (y : Y ⟶ B) (hx : Q x.left)
    (hY : Q Y.hom) :
    Q (SemiCartesianMonoidalCategory.fst T Y ≫ x +
      SemiCartesianMonoidalCategory.snd T Y ≫ y).left := by
  -- The map is `x ▷ Y`, then a shear of `B ⊗ Y` (an isomorphism), then the projection to `B`.
  let shear (s : Y ⟶ B) : B ⊗ Y ⟶ B ⊗ Y := lift (fst B Y + snd B Y ≫ s) (snd B Y)
  -- the shear by `y` has the shear by `-y` as inverse
  have h_iso : IsIso (shear y) :=
    ⟨shear (-y), by aesop (add simp [AddGrpObj.comp_neg, comp_add])⟩
  have h_comp : Q (x ▷ Y ≫ shear y ≫ SemiCartesianMonoidalCategory.fst B Y).left := by
    apply_rules [pullback_fst, overPullbackMap, RespectsIso.precomp, comp_mem]
  simpa [shear, comp_add] using h_comp

/-- Translation by the first factor identifies the pull-back of a homomorphism f : A → B along
v : A ⊗ Z → B with its pull-back along the map m (a, z) = f a + v (a, z). -/
lemma isPullback_fst_comp_add {S : Scheme.{0}} {A B Z : Over S} [AddObj A] [AddObj B] (f : A ⟶ B)
    [IsAdditive f] (v : A ⊗ Z ⟶ B) :
    IsPullback (pullback.snd f v) (pullback.snd f v ≫ fst A Z + pullback.fst f v)
      (fst A Z ≫ f + v) f := by
  have square : IsPullback (pullback.fst f v) (pullback.snd f v) f v := .of_hasPullback f v
  -- the square commutes, as `pullback.fst f v ≫ f = pullback.snd f v ≫ v`
  have h_w : pullback.snd f v ≫ (fst A Z ≫ f + v) =
      (pullback.snd f v ≫ fst A Z + pullback.fst f v) ≫ f := by
    simp [square.w, comp_add, add_comp]
  -- a point of the pull-back is fixed by its images in `A ⊗ Z` and in `A`
  have h_ext : ∀ ⦃T : Over S⦄ ⦃φ φ' : T ⟶ pullback f v⦄,
      φ ≫ pullback.snd f v = φ' ≫ pullback.snd f v →
      φ ≫ (pullback.snd f v ≫ fst A Z + pullback.fst f v) =
        φ' ≫ (pullback.snd f v ≫ fst A Z + pullback.fst f v) → φ = φ' := by
    simp_all [pullback.hom_ext_iff, ← assoc, comp_add]
  refine .mk' h_w h_ext fun T c b h_eq ↦ ?_
  -- the lift of `(c, b)` is the point `(b - c ≫ fst, c)` of the pull-back along `v`
  have h_sq : (b - c ≫ fst A Z) ≫ f = c ≫ v := by
    simp [← h_eq, AddGrpObj.sub_comp, comp_add]
  exact ⟨square.lift (b - c ≫ fst A Z) c h_sq, by simp [comp_add]⟩

/-- Flatness of morphisms of schemes descends along fpqc covers, that is, along surjective, flat
and quasi-compact morphisms. -/
lemma flat_descendsAlong_fpqc :
    DescendsAlong (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{0})
      (@Surjective ⊓ @AlgebraicGeometry.Flat ⊓ @QuasiCompact) := by
  refine descendsAlong_flat (P := @Flat) <| .mk _ respectsIso <| ?_
  simp_all [flat_algebraMap_iff, faithfullyFlat_algebraMap_iff, iff_flat_tensorProduct]

/-- Let f : A → B be a surjective, quasi-compact homomorphism of abelian schemes over Spec R, and
u : Spec D → B a flat map over Spec R, where D is an R-algebra and Spec D → Spec R is surjective.
If the pull-back g : X → Spec D of f along u is flat, then f is flat, by descent along the fpqc
cover m (a, d) = f a + u d of B. -/
lemma flat_left_of_isPullback_flat {R : Type} [CommRing R] {A B : Over (Spec ⟨R⟩)}
    [IsAbelianScheme A] [IsAbelianScheme B] (f : A ⟶ B) [IsAdditive f]
    (hf_surj : Surjective f.left) (hf_qc : QuasiCompact f.left) {D : Type} [CommRing D]
    [Algebra R D] (u : specOver R D ⟶ B) (u_flat : Flat u.left)
    (D_surj : Surjective (specOver R D).hom) {X : Scheme.{0}} {j : X ⟶ A.left}
    {g : X ⟶ (specOver R D).left} (h_pb : IsPullback j g f.left u.left) (hg : Flat g) :
    Flat f.left := by
  let v : A ⊗ specOver R D ⟶ B := snd A (specOver R D) ≫ u
  let m : A ⊗ specOver R D ⟶ B := fst A (specOver R D) ≫ f + v
  have m_surj : Surjective m.left := fst_comp_add_snd_comp_left_mem u hf_surj D_surj
  have m_flat : Flat m.left := by
    -- `↓`: `comp_left` must fire before simp unfolds the braiding
    simpa [m, v, add_comm, ↓← comp_left, comp_add] using
      comp (β_ A _).hom.left _ (hg := fst_comp_add_snd_comp_left_mem f u_flat inferInstance)
  have m_qc : QuasiCompact m.left :=
    fst_comp_add_snd_comp_left_mem u hf_qc (quasiCompact_of_compactSpace (map _))
  -- Translation by the first factor identifies the pull-backs of `f` along `v` and along `m`.
  have translated :
      IsPullback (pullback.snd f v)
        (pullback.snd f v ≫ fst A (specOver R D) + pullback.fst f v) m f :=
    isPullback_fst_comp_add f v
  -- `v` factors through `u`, so the pull-back along `v` is a base change of `g`.
  have base_flat : Flat (pullback.snd f v).left :=
    of_isPullback (((IsPullback.of_hasPullback f v).map (Over.forget _)).of_right' h_pb) hg
  -- Descend along the fpqc cover `m`.
  exact flat_descendsAlong_fpqc.of_isPullback
    (translated.map (Over.forget _)) ⟨⟨m_surj, m_flat⟩, m_qc⟩ base_flat

/-- Let f : A → B be a finite morphism of abelian schemes over the local ring R, and u : Spec D → B
a flat map, where D is a local R-algebra whose maximal ideal is generated by that of R. If
Spec P → Spec D, given by φ : D → P, is the pull-back of f along u, then φ is flat. -/
lemma flat_of_isPullback_of_map_maximalIdeal_eq {R D : Type} [CommRing R] [IsLocalRing R]
    [CommRing D] [IsLocalRing D] [Algebra R D] {A B : Over (Spec ⟨R⟩)} [IsAbelianScheme A]
    [IsAbelianScheme B] (f : A ⟶ B) (f_fin : IsFinite f.left) (u : specOver R D ⟶ B)
    (u_flat : Flat u.left) (max_eq : (maximalIdeal R).map (algebraMap R D) = maximalIdeal D)
    {P : CommRingCat} {φ : of D ⟶ P} {j : Spec P ⟶ A.left}
    (h_pb : IsPullback j (Spec.map φ) f.left u.left) : φ.hom.Flat := by
  algebraize [φ.hom, φ.hom.comp (algebraMap R D)]
  -- `P` is finitely presented over the local ring `D`, so free once `𝔪_D ⊗ P → P` is injective.
  apply_rules +allowSynthFailures [of_free, free_of_maximalIdeal_rTensor_injective,
    locallyOfFinitePresentation_left, FinitePresentation.of_finite_of_finitePresentation,
    (IsFinite.SpecMap_iff φ).1, of_isPullback, (LocallyOfFinitePresentation.SpecMap_iff φ).1]
  -- `P` is flat over `R`: `j` is a base change of the flat `u`, and `A` is flat over `R`
  have P_flat : Flat (Spec.map (ofHom (algebraMap R D) ≫ φ)) := by
    have h_eq : j ≫ f.left ≫ B.hom = Spec.map φ ≫ u.left ≫ B.hom := h_pb.w_assoc B.hom
    simpa [(of_isPullback h_pb.flip u_flat).comp j A.hom] using
      congrArg (fun g ↦ AlgebraicGeometry.Flat g) h_eq
  exact rTensor_subtype_maximalIdeal_injective_of_map_eq_of_flat max_eq (SpecMap_iff.1 P_flat)

/-- A locally quasi-finite surjective homomorphism of abelian schemes over a local ring is finite
and flat, that is, an isogeny. -/
lemma isIsogeny_of_locallyQuasiFinite {R : Type} [CommRing R] [IsLocalRing R]
    {A B : Over (Spec ⟨R⟩)} [IsAbelianScheme A] [IsAbelianScheme B] (f : A ⟶ B) [IsAdditive f]
    (hf_quasi : LocallyQuasiFinite f.left) (hf_surj : Surjective f.left) :
    IsIsogeny f := by
  -- Localise `B` at a generic point of its special fibre: `u : Spec D ⟶ B` is flat, and the maximal
  -- ideal of `R` generates that of `D`. The pull-back of `f` along `u` is flat by the local
  -- criterion. The translates of `u` by the image of `f` form an fpqc cover of `B`, over which `f`
  -- becomes a base change of that pull-back; so `f` is flat by descent.
  have f_fin : IsFinite f.left := .of_isProper_of_locallyQuasiFinite f.left
  -- Take an affine open `i : Spec L ⟶ B` around the origin `y` of the special fibre, and let
  -- `τ : R ⟶ L` be the ring map that induces `i ≫ B.hom`.
  obtain ⟨L, i, i_open, y, hy⟩ := exists_Spec_apply_eq (ζ[B].left (closedPoint R))
  obtain ⟨τ, hτ⟩ := map_surjective (i ≫ B.hom)
  algebraize [τ.hom]
  -- The special fibre `L ⧸ 𝔪` of the chart is nonzero, and reduced since `B` is smooth.
  let 𝔪 : Ideal L := (maximalIdeal R).map (algebraMap R L)
  have y_over : Spec.map τ y = closedPoint R := by
    -- the origin section `ζ[B]` is a section of `B.hom`
    rw [hτ, Scheme.Hom.comp_apply, hy]
    exact congrArg (fun g ↦ g (closedPoint R)) ζ[B].w
  have proper : 𝔪 ≠ ⊤ :=
    -- `𝔪` lies in the prime ideal of `y`, which lies over the maximal ideal of `R`
    ne_top_of_le_ne_top y.isPrime.ne_top
      (map_le_of_le_comap (congrArg PrimeSpectrum.asIdeal y_over).ge)
  have reduced : IsReduced (L ⧸ 𝔪) := by
    have geom : GeometricallyReduced (Spec.map τ) := by rw [hτ]; infer_instance
    have fibre : IsReduced (L ⊗[R] (R ⧸ maximalIdeal R)) :=
      (affine_isReduced_iff _).1 <| geom.geometrically_isReduced (K := ResidueField R) _ _ _
        (isPullback_SpecMap_of_isPushout (h := isPushout_tensorProduct R L (R ⧸ maximalIdeal R)))
    exact isReduced_of_injective _ (quotIdealMapEquivTensorQuot L (maximalIdeal R)).injective
  -- `q` is a generic point of the special fibre; as that is reduced, `𝔪` generates `𝔪_D`.
  obtain ⟨q, hq⟩ : Nonempty 𝔪.minimalPrimes := nonempty_minimalPrimes proper
  have q_prime : q.IsPrime := Ideal.IsMinimalPrime.isPrime hq
  let D := Localization.AtPrime q
  have max_eq : (maximalIdeal R).map (algebraMap R D) = maximalIdeal D :=
    Ideal.map_maximalIdeal_eq_maximalIdeal_of_mem_minimalPrimes hq reduced
  let u : specOver R D ⟶ B := homMk (Spec.map (ofHom (algebraMap L D)) ≫ i) <| by
    rw [assoc, ← hτ, ← Spec.map_comp]
    -- the algebra map `R → D` is `τ` followed by the algebra map `L → D`
    rfl
  have h_D_flat : Flat (Spec.map (ofHom (algebraMap L D))) :=
    SpecMap_iff.2 (flat_algebraMap_iff.2 inferInstance)
  have u_flat : Flat u.left := inferInstanceAs (Flat (Spec.map (ofHom (algebraMap L D)) ≫ i))
  -- `Spec.map φ : Spec P ⟶ Spec D` is the pull-back of `f` along `u`.
  obtain ⟨P, φ, j, h_pb⟩ := exists_isPullback_SpecMap f.left u.left
  have φ_flat : φ.hom.Flat :=
    flat_of_isPullback_of_map_maximalIdeal_eq f f_fin u u_flat max_eq h_pb
  -- The image of `Spec D` in `Spec R` is stable under generalisation and has the closed point.
  have D_surj : Surjective (specOver R D).hom := by
    have lifts : GeneralizingMap (specOver R D).hom := by
      rw [← u.w]
      exact generalizingMap (u.left ≫ B.hom)
    exact ⟨fun x ↦ lifts.stableUnderGeneralization_range (specializes_closedPoint x)
      ⟨closedPoint D, top_unique (α := PrimeSpectrum R) (le_comap_of_map_le max_eq.le)⟩⟩
  -- Descend along the cover of `B` by the translates of `u`.
  have f_flat : Flat f.left :=
    flat_left_of_isPullback_flat f hf_surj inferInstance u u_flat D_surj h_pb (Spec_iff.2 φ_flat)
  -- `IsIsogeny f` collects the instances: `f` additive, finite (`f_fin`), flat and surjective
  exact .mk

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.Pairings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pairings of line bundle classes on abelian schemes and their fpqc descent

This file studies classes of line bundles on commutative group schemes and abelian schemes. Line
bundles are cocycles (`New.LineBundle`), and `New.Pic` is written additively. For a class `c` and
points `x`, `y`, the pairing `New.Pic.pairing c x y` is the class (x + y)^*c − x^*c − y^*c + 0^*c.
The file proves rules for the pairing, a quasi-finiteness criterion, and stability of abelian
schemes under base change. It also treats the descent of identities between pairings along an fpqc
cover.

## Main definitions and results

* `New.Variety.locallyQuasiFinite_of_pull_picClass`: a map that pulls a class back to a nonzero
  multiple of an embedding class is locally quasi-finite.
* `New.Pic.ParallelogramLaw.pairing_nsmul_left`, `New.Variety.pairing_comm`,
  `New.Variety.pairing_comp`: rules for the pairing.
* `New.Variety.pull_nsmul_eq_sq_smul`: over a local ring, multiplication by `m` pulls `c` back to
  `m² c` if `c` satisfies the parallelogram law.

Notions from other files:
* `New.Pic.atPoint`: For c in Pic A and a T-point x of A, the pull-back x^*c in Pic T.
* `New.Pic.ParallelogramLaw`: (x + y)^*c + (x − y)^*c + 2·0^*c = 2(x^*c + y^*c) for all points.
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.LineBundle.IsProjEmbedding L s`: `L` embeds `X` in projective space over `S`: it is a linear
  system, `s` is proper, and points of one chart with the same coordinates and the same image in `S`
  are equal.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

/-! ## Quasi-finiteness, rules for the pairing, and multiplication by m -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Over _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.AffineSpace _root_.AlgebraicGeometry.AffineSpace _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.Pic _root_.AlgebraicGeometry.IsFinite _root_.CategoryTheory.MorphismProperty

variable {S : Scheme} {A B T : Over S}

/-- Let N be a linear system separating the points of A, proper over S, and let B be separated
over S. An S-morphism f : A → B with f^*c = m[N] for some c in Pic B and m ≠ 0 is locally
quasi-finite. -/
lemma Variety.locallyQuasiFinite_of_pull_picClass [IsSeparated B.hom] {ι : Type} {c : Pic B.left}
    {m : ℕ} {N : LineBundle A.left ι} (hN : N.IsProjEmbedding A.hom) {f : A ⟶ B} (hm : m ≠ 0)
    (hf : Pic.pull f.left c = m • N.picClass) :
    LocallyQuasiFinite f.left := by
  -- On a fibre `X` of `f` the embedding system `N.pow m` is a trivial bundle, so its sections are
  -- global functions. They embed `X` as a closed subscheme of affine space, so `X` is affine.
  have hN_pow : (N.pow m).IsProjEmbedding A.hom := hN.pow hm
  have h_lin : (N.pow m).IsLinearSystem := hN_pow.isLinearSystem
  have hA_proper : IsProper A.hom := hN.isProper
  have hf_proper : IsProper f.left := by
    have h_comp : IsProper (f.left ≫ B.hom) := by rwa [f.w]
    exact IsProper.of_comp f.left B.hom
  refine locallyQuasiFinite_iff_isFinite_fiber.mpr fun b ↦ ?_
  suffices h_fibre_finite : ∀ {X : Scheme} {p : X ⟶ A.left} {s : X ⟶ Spec (B.left.residueField b)},
      IsPullback p s f.left (B.left.fromSpecResidueField b) → IsFinite s from
    h_fibre_finite (IsPullback.of_hasPullback f.left (B.left.fromSpecResidueField b))
  intro X p s h_fibre
  have hs_proper : IsProper s := of_isPullback h_fibre hf_proper
  refine iff_isProper_and_isAffineHom.mpr ⟨hs_proper, ?_⟩
  -- The class of `N.pow m` on `X` comes from the spectrum of a field, so it vanishes.
  have h_class : ((N.pow m).pull p).picClass = 0 := by
    simpa [c.pull_comp, ← picClass_pow, eq_zero_of_isLocalRing, hf] using
      congrArg (fun g ↦ Pic.pull g c) h_fibre.w
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → ι) → PointFn X, ((N.pow m).pull p).IsFrame u :=
    exists_isFrame_of_picClass_eq_zero h_class
  -- The `j`-th section of the system is a global function `a j` times the frame `u`.
  have h_coords (j : Fin m → ι) : ∃ a : Γ(X, ⊤), ∀ (i : Fin m → ι) (R : CommRingCat)
      (t : Spec R ⟶ X), LandsIn t (((N.pow m).pull p).opens i) →
        ((N.pow m).pull p).transition i j R t = (PointFn.ofSection a * u i) R t :=
    hu.exists_eq_mul ((h_lin.pull p).isSection j)
  choose a ha using h_coords
  -- `s` factors as `homOfVector s a` followed by the structure map of affine space.
  rw [← homOfVector_over s a] at h_fibre hs_proper ⊢
  -- Two points with the same image pull back the same system, and `N.pow m` separates points.
  have h_mono : Mono (homOfVector s a) := by
    refine ⟨fun {Z} x y hxy ↦ ?_⟩
    have h_val (l : Fin m → ι) (R : CommRingCat) (t : Spec R ⟶ Z) :
        PointFn.ofSection (a l) R (t ≫ x) = PointFn.ofSection (a l) R (t ≫ y) := by
      rw [← homOfVector_appTop_coord s a l, PointFn.ofSection_appTop, PointFn.ofSection_appTop,
        Category.assoc, Category.assoc, hxy]
    have h_base : (x ≫ p) ≫ A.hom = (y ≫ p) ≫ A.hom := by
      simp only [← f.w, Category.assoc, h_fibre.w_assoc, reassoc_of% hxy]
    suffices h_pull : (N.pow m).pull (x ≫ p) = (N.pow m).pull (y ≫ p) from
      h_fibre.hom_ext (hN_pow.ext h_pull h_base) (by rw [reassoc_of% hxy])
    refine (h_lin.pull _).ext_of_transition_eq_mul (h_lin.pull _) fun i j k R t hi hj ↦ ?_
    simp only [pull_opens, landsIn_preimage, pull_transition, PointFn.pull, Pi.mul_apply,
      ← Category.assoc] at ha hi hj ⊢
    have h_one : PointFn.ofSection (a i) R (t ≫ y) * u i R (t ≫ y) = 1 := by
      rw [← ha i i R (t ≫ y) hi, (N.pow m).transition_self i R _ hi]
    show (N.pow m).transition j k R ((t ≫ x) ≫ p) =
      (N.pow m).transition j i R ((t ≫ x) ≫ p) * (N.pow m).transition i k R ((t ≫ y) ≫ p)
    rw [ha k j R (t ≫ x) hj, ha i j R (t ≫ x) hj, ha k i R (t ≫ y) hi, h_val k, h_val i]
    linear_combination -(PointFn.ofSection (a k) R (t ≫ y) * u j R (t ≫ x)) * h_one
  have h_proper : IsProper (homOfVector s a) :=
    IsProper.of_comp _ (𝔸(Fin m → ι; Spec (B.left.residueField b)) ↘ Spec (B.left.residueField b))
  have h_closed_imm : IsClosedImmersion (homOfVector s a) :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨h_proper, h_mono⟩
  -- A closed immersion followed by the structure map of affine space is affine.
  infer_instance

variable [AddObj A]
  {c : Pic A.left} {S' : Scheme} (b : S' ⟶ S)
  {O : Type} [CommRing O] [ModuleObj O A] (x y z : T ⟶ A) (m : ℕ)

/-! ### The pairing of a class that satisfies the parallelogram law -/

/-- If `c` satisfies the parallelogram law, its pairing `⟨·, ·⟩` (`New.Pic.pairing`) satisfies
`⟨x + y, z⟩ + ⟨x - y, z⟩ = 2 ⟨x, z⟩` for `T`-points `x`, `y`, `z` of `A`. -/
lemma Pic.ParallelogramLaw.pairing_add_add_pairing_sub (hc : c.ParallelogramLaw) (x y z : T ⟶ A) :
    c.pairing (x + y) z + c.pairing (x - y) z = 2 • c.pairing x z := by
  grind [pairing, ParallelogramLaw, sub_add_eq_add_sub]

/-- If c in Pic A satisfies the parallelogram law on a commutative group scheme A over S, then ⟨mx,
y⟩ = m⟨x, y⟩ in Pic T for T-points x, y and natural m, where ⟨x,
y⟩ = (x+y)^*c − x^*c − y^*c + 0^*c. -/
lemma Pic.ParallelogramLaw.pairing_nsmul_left (hc : c.ParallelogramLaw) (x y : T ⟶ A) (m : ℕ) :
    c.pairing (m • x) y = m • c.pairing x y := by
  induction m using Nat.twoStepInduction with
  | zero => simp [pairing]
  | one => simp
  | more m ih ih' =>
    have key : c.pairing ((m + 2) • x) y + c.pairing (m • x) y = 2 • c.pairing ((m + 1) • x) y := by
      simpa [succ_nsmul] using hc.pairing_add_add_pairing_sub ((m + 1) • x) x y
    linear_combination (norm := module) key - ih + 2 • ih'

/-- If `c` satisfies the parallelogram law, the pairing of `m • c` at `(x, y)` is the pairing of `c`
at `(m • x, y)`. -/
lemma Pic.ParallelogramLaw.nsmul_pairing_eq_pairing_nsmul (hc : c.ParallelogramLaw) (x y : T ⟶ A)
    (m : ℕ) :
    (m • c).pairing x y = c.pairing (m • x) y := by
  rw [hc.pairing_nsmul_left]
  simp [pairing, atPoint, smul_sub]

namespace Variety

/-! ### Base change and products -/

/-- The pairing `⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c` of a class `c` in `Pic A` is symmetric
in the `T`-points `x`, `y` of `A`. -/
lemma pairing_comm : c.pairing x y = c.pairing y x := by grind [pairing]

/-- Pairing after pulling `c` back along a homomorphism `f : B → A` is pairing at the images under
`f`. -/
lemma pairing_comp [AddObj B] (f : B ⟶ A) [IsAdditive f] (x y : T ⟶ B) :
    (c.pull f.left).pairing x y = c.pairing (x ≫ f) (y ≫ f) := by
  simp [pairing, Pic.atPoint, ← c.pull_comp, ← comp_left, add_comp]

/-- The product over `S` of two proper schemes over `S` is proper over `S`. -/
instance instIsProperHomSchemeTensorObjOver_solutions [IsProper A.hom] [IsProper B.hom] : IsProper (A ⊗ B).hom := by
  simpa using (inferInstance : IsProper (Limits.pullback.fst A.hom B.hom ≫ A.hom))

/-! ### Group schemes over a local ring -/

end Variety

end New

/-!
## Descent of pairing identities along an fpqc cover

A' is a base change to S of an abelian variety over a field, and f : A → A₁ is flat, surjective and
quasi-compact over S.

* `New.Variety.eq_pull_zero_section`: a class on A₁ × A' that is trivial on A × A' is pulled back
  from A₁ × 0.
* `New.Variety.pairing_eq_of_fpqc_cover`: an identity between two pairings that holds for points
  factoring through f holds for all points.

The idea: global functions on a base change of A' are constant along A'
(`New.Variety.hasConstFunctions_of_isPullback`), so a frame normalised along the zero section
descends.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.TangentCoordinates
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.ProjSpace.coordRatio_mul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- A point of X with values in a local ring B lands in some affine open of X. -/
lemma exists_isAffineOpen_landsIn [IsLocalRing B] (t : Spec B ⟶ X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ LandsIn t V := by
  simpa [landsIn_iff_mem] using
    exists_isAffineOpen_mem_and_subset (x := t (closedPoint B)) (U := ⊤) trivial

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
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.FlatClosure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flat families of ideals cut out by points and the flat closure of theta points

An ideal of polynomials is cut out by points in the chart `c` if it contains `X c - 1`, the forms of
degree `r ^ j` have prescribed ranks modulo the ideal, and its forms of degree `r ^ j` with `j ≤ i`
are those that vanish at given points. When the points are the images of the same `A`-valued points,
such ideals fit into a flat family over `A`, and a degree bound for monomial ideals shows that
finitely many degrees suffice.

## Main definitions and results

* `New.Variety.ThetaNull.IsCutDegree`, `New.Variety.ThetaNull.eventually_isCutDegree`: for every
  large enough `d`, a monomial ideal with at most `σ i` standard monomials of degree `r ^ i` for all
  `i ≤ d` has at most `σ i` of them in every degree `r ^ i`.
* `New.Variety.ThetaNull.eq_map_and_flat_of_isCutOut`: let `I₀` and the `I n` be cut out by the
  images of the same `A`-valued points along a local map `φ` and jointly injective maps `ψ n` to one
  field `K`, with `r > 1` and `i` such a bound. Let `T` be the polynomials over `A` that map into
  every `I n`. Then `I₀` is the reduction of `T`, and the quotient by `T` is flat.
* `New.Variety.ThetaNull.IsCutOutAt`: at a field-valued point `t` of `S`, the vanishing ideals of a
  set `Z` in the affine charts are cut out (`New.Variety.ThetaNull.IsCutOut`) by the values at `t`
  of given maps `P a` from `S` to projective space.
* `New.Variety.ThetaNull.exists_isFlatClosure`: for points `θ n z` of projective space over complex
  points `η n` of a reduced `S`, cut out (`New.Variety.ThetaNull.IsCutOutAt`) at each `η n` by
  linear systems `P`, with `r > 1` and `i` a degree bound (`New.Variety.ThetaNull.IsCutDegree`),
  where every point of `S` specialises to a geometric point at which some set is cut out, the
  reduced closure of the points over a finite dense set of the `η n` is flat over `S`, and every
  point of `S` specialises to a geometric point with reduced fibre.

Notions from other files:
* `AddSemigroupIdeal (J →₀ ℕ)` (Mathlib): a set of exponents that is closed under adding any
  exponent, that is, a monomial ideal.
* `New.LineBundle` with `New.LineBundle.IsLinearSystem`: a map from a scheme to projective space,
  given by charts and the ratios of coordinates on them.
* `New.IsDenseFamily`: a family of complex points of a scheme whose images are dense.
* `New.Variety.AllSpecializeTo`: every point of a scheme S specialises to the image of some point
  over an algebraically closed field that satisfies a property Q of field-valued points.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

noncomputable section

namespace New.Variety.ThetaNull

/-!
## Ideals cut out by points and a degree bound for monomial ideals

Commutative algebra for flat families of ideals cut out by points. Polynomials are in finitely many
variables `J`. Monomials are exponents `J →₀ ℕ`, and a monomial outside a monomial ideal is called
standard.

The idea: explicit determinants give forms in `T` with all needed leading monomials. Division by
them shows that the standard monomials span, and ranks give freeness.
-/

section CutOutIdeals

open _root_.AddSemigroupIdeal _root_.Finsupp _root_.Set

variable {ι κ J A k K : Type} [CommRing A] [Field k] (φ : A →+* k) {d : ℕ}
  (T : Ideal (MvPolynomial J A)) [IsLocalHom φ]

/-! ### A degree bound for monomial ideals -/

open _root_.MvPolynomial _root_.Module _root_.Submodule _root_.Ideal.Quotient _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap _root_.GRHReadable.Finite _root_.Finite _root_.Set.Finite _root_.Module.Finite

/-- The image of a submodule of `A[X]` in the quotient `A[X] ⧸ T`. -/
abbrev imageMod : Submodule A (MvPolynomial J A) → Submodule A (MvPolynomial J A ⧸ T) :=
  Submodule.map (mkₐ A T).toLinearMap

/-- An ideal `I` of polynomials over the field `k` in the variables `J` is cut out by the points
`p a` of `k ^ J` in the chart `c`, with ranks `σ j` in every degree `r ^ j` and the vanishing
condition in the degrees `r ^ j` with `j ≤ i`: the ideal `I` contains `X c - 1`. For each `j`,
the forms of degree `r ^ j` span a space of dimension `σ j` modulo `I`. For `j ≤ i`, the forms of
degree `r ^ j` in `I` are exactly those that vanish at all the points `p a`. -/
structure IsCutOut (r i : ℕ) (σ : ℕ → ℕ) (c : J) (p : ι → J → k) (I : Ideal (MvPolynomial J k)) :
    Prop where
  /-- The coordinate `X c` is `1` modulo `I`: the ideal lives in the affine chart `c`. -/
  X_sub_one_mem : X c - 1 ∈ I
  /-- The forms of degree `r ^ j` span a space of dimension `σ j` modulo `I`. -/
  rank (j : ℕ) : finrank k (imageMod I (homogeneousSubmodule J k (r ^ j))) = σ j
  /-- For `j ≤ i`, a form of degree `r ^ j` lies in `I` iff it vanishes at all the points `p a`. -/
  mem_iff_vanish (j : ℕ) (hj : j ≤ i) (f : MvPolynomial J k)
    (hf : f ∈ homogeneousSubmodule J k (r ^ j)) : f ∈ I ↔ ∀ a : ι, eval (p a) f = 0

/-- A polynomial supported on exponents of total degree `d` outside a set `M` is a form of degree
`d`. -/
lemma restrictSupport_le_homogeneousSubmodule {M : Set (J →₀ ℕ)} :
    restrictSupport A (degree ⁻¹' {d} \ M) ≤ homogeneousSubmodule J A d :=
  (restrictSupport_mono A sdiff_le).trans (homogeneousSubmodule_eq_finsupp_supported J A d).ge

variable [Finite J] in
/-- In finitely many variables the forms of degree `d` form a finite `A`-module. -/
instance instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions : Module.Finite A (homogeneousSubmodule J A d) := of_fg (homogeneousSubmodule_fg J A d)

/-! ### Flatness -/

/-- If the monomials in `S` span modulo `I` a space of dimension at least their number, they are
independent modulo `I`. -/
lemma eq_zero_of_ncard_le_finrank {I : Ideal (MvPolynomial J k)} {S : Set (J →₀ ℕ)} [Finite S]
    (h_rank : S.ncard ≤ finrank k (imageMod I (restrictSupport k S))) {s : MvPolynomial J k}
    (hs : s ∈ restrictSupport k S) (hsI : s ∈ I) : s = 0 := by
  let b : Basis S k (restrictSupport k S) := basisRestrictSupport k S
  have : Module.Finite k (restrictSupport k S) := of_basis b
  have h_disj : Disjoint (restrictSupport k S) (ker (mkₐ k I).toLinearMap) :=
    disjoint_ker_of_finrank_le _ ((finrank_eq_nat_card_basis b).trans_le h_rank)
  exact disjoint_def.mp h_disj s hs (eq_zero_iff_mem.mpr hsI)

/-- Among the monomials in `S` there are as many independent ones modulo `I` as the dimension of
the space they span modulo `I`. -/
lemma exists_independent_monomials (I : Ideal (MvPolynomial J k)) (S : Set (J →₀ ℕ)) [Finite S] :
    ∃ e : Fin (finrank k (imageMod I (restrictSupport k S))) → S,
      LinearIndependent k fun b : Fin (finrank k (imageMod I (restrictSupport k S))) ↦
        mkₐ k I (monomial (e b) 1) := by
  rw [restrictSupport_eq_span, imageMod, ← span_image, image_image]
  -- The classes of the monomials in `S` contain a basis `v` of their span.
  let C : Set (MvPolynomial J k ⧸ I) := (fun m : J →₀ ℕ ↦ mkₐ k I (monomial m 1)) '' S
  have h_finite : Module.Finite k (span k C) := Module.Finite.span_of_finite k (toFinite C)
  obtain ⟨v, hv, -, h_indep⟩ : ∃ v : Fin (finrank k (span k C)) → MvPolynomial J k ⧸ I,
      (∀ b : Fin (finrank k (span k C)), v b ∈ C) ∧
        span k (Set.range v) = span k C ∧ LinearIndependent k v :=
    exists_fun_fin_finrank_span_eq k C
  choose e he hev using hv
  refine ⟨fun b ↦ ⟨e b, he b⟩, ?_⟩
  rwa [← funext hev] at h_indep

/-- The determinant whose first row is the `n + 1` monomials `μ l` and whose other rows are their
values at the `n` points `p s`, expanded along the first row. -/
def cofactorForm {n : ℕ} (p : Fin n → J → A) (μ : Fin (n + 1) → J →₀ ℕ) : MvPolynomial J A :=
  ∑ l : Fin (n + 1),
    ((of fun s b : Fin n ↦ eval (p s) (monomial (μ (l.succAbove b)) 1)).det * (-1) ^ l.val) •
      monomial (μ l) 1

open scoped _root_.Classical in
/-- The exponents that lead, for the monomial order `o`, the nonzero reduction along `φ` of a form
in `T`. They form a monomial ideal. -/
def leadingExponents (o : MonomialOrder J) : AddSemigroupIdeal (J →₀ ℕ) where
  carrier :=
    {m : J →₀ ℕ | ∃ g ∈ T, m = o.degree (g.map φ) ∧ g.IsHomogeneous m.degree ∧
      m ∈ (g.map φ).support}
  vadd_mem' n m := by
    -- If `g` shows that `m` is leading, then `X ^ n * g` shows that `n + m` is leading.
    rintro ⟨g, hgT, hm_lead, hg_form, hm_supp⟩
    have h_map : (monomial n 1 * g).map φ = monomial n 1 * g.map φ := by simp
    have hn_ne : (monomial n 1 : MvPolynomial J k) ≠ 0 := by simp
    have hg_ne : g.map φ ≠ 0 := ne_zero_iff.mpr ⟨m, MvPolynomial.mem_support_iff.mp hm_supp⟩
    have h_lead : n + m = o.degree ((monomial n 1 * g).map φ) := by
      rw [h_map, o.degree_mul hn_ne hg_ne, o.degree_monomial, ite_eq_right one_ne_zero, ← hm_lead]
    refine ⟨monomial n 1 * g, T.mul_mem_left _ hgT, h_lead, ?_, ?_⟩
    · simpa using (isHomogeneous_monomial 1 rfl).mul hg_form
    · simpa [h_lead, h_map] using o.degree_mem_support (mul_ne_zero hn_ne hg_ne)

/-- Let `S j` be sets of exponents such that modulo `T` every polynomial of total degree at most `j`
is congruent to one supported on `S j`, and no nonzero polynomial supported on `S j` lies in `T`.
Then `A[X] ⧸ T` is flat over `A`. -/
lemma flat_of_exists_restrictSupport_of_eq_zero {S : ℕ → Set (J →₀ ℕ)}
    (h_span : ∀ (j : ℕ) (x : MvPolynomial J A), x.totalDegree ≤ j →
      ∃ s ∈ restrictSupport A (S j), mkₐ A T s = mkₐ A T x)
    (h_free : ∀ (j : ℕ) (s : MvPolynomial J A), s ∈ restrictSupport A (S j) → s ∈ T → s = 0) :
    Flat A (MvPolynomial J A ⧸ T) := by
  -- Lift the `x l` to polynomials supported on one `S j`. The relation then holds in the
  -- polynomial ring, which is flat over `A`, so it is trivial there and in the quotient.
  refine .of_forall_isTrivialRelation fun {len b x} hx ↦ ?_
  have h_lift (l : Fin len) : ∃ s ∈ restrictSupport A (S (⨆ l, (x l).out.totalDegree)),
      mkₐ A T s = x l := by
    simpa using h_span _ (x l).out (le_ciSup (fun l ↦ (x l).out.totalDegree) l)
  choose s hs hsx using h_lift
  have h_sum_mem : ∑ l, b l • s l ∈ T := by
    rw [← eq_zero_iff_mem, ← mkₐ_eq_mk A]
    simpa only [map_sum, map_smul, hsx] using hx
  have h_rel : ∑ l, b l • s l = 0 := h_free _ _ (sum_smul_mem _ b fun l _ ↦ hs l) h_sum_mem
  obtain ⟨n, a, y, hy_s, hy_b⟩ := Flat.isTrivialRelation_of_sum_smul_eq_zero h_rel
  have hx_sum (l : Fin len) : x l = ∑ i, a l i • mk T (y i) := by simp [← hsx, hy_s]
  exact ⟨n, a, mk T ∘ y, hx_sum, hy_b⟩

end CutOutIdeals

/-!
## The flat projective closure of a dense family of theta points

A map to projective space is a line bundle `New.LineBundle` with `New.LineBundle.IsLinearSystem`.
Its transition functions `transition i j` are the ratios of coordinates `s j / s i` on the chart
`opens i`. `New.LineBundle.IsHomogeneousCoords` gives the homogeneous coordinates of a point.
`New.IsSeparatingFamily ξ` adds to `New.IsDenseFamily ξ` that the scheme is reduced.
-/

section FlatClosure

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.GRHReadable.New.LineBundle _root_.MvPolynomial _root_.AlgebraicGeometry.Scheme _root_.RingHom _root_.AlgebraicGeometry.Flat _root_.RingHom.Flat _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.Over _root_.GRHReadable.New.PointFn

/-- The ideals of a set `Z ⊂ K ^ J` are cut out at a point `t` of `S` with values in the field `K`
by the maps `P a` to projective space. That is: for every choice of charts `l a` of the `P a` that
contain `t` and every chart `c`, the vanishing ideal of the points `v ∈ Z` with `v c ≠ 0`, scaled to
`v c = 1`, satisfies `New.Variety.ThetaNull.IsCutOut r i σ c` for the affine coordinates of the
points `P a` at `t` (ranks `σ j` in the degrees `r ^ j`, and in the degrees `r ^ j` with `j ≤ i`
the forms of the ideal are those that vanish at these points). -/
def IsCutOutAt {J I K : Type} [Field K] {S : Scheme} (r i : ℕ) (σ : ℕ → ℕ) (P : I → LineBundle S J)
    (t : Spec (CommRingCat.of K) ⟶ S) (Z : Set (J → K)) : Prop :=
  -- `l a` is a chart of `P a` that contains `t`, in which `P a` gives a point of `K ^ J`
  ∀ l : I → J,
    (∀ a : I, LandsIn t ((P a).opens (l a))) →
    ∀ c : J,
      IsCutOut r i σ c (fun a j ↦ (P a).transition (l a) j (CommRingCat.of K) t)
        (⨅ v ∈ {v ∈ Z | v c ≠ 0}, RingHom.ker (MvPolynomial.eval fun j ↦ v j / v c))

/-- Let the `P a` be linear systems on `S` with charts `l a` that contain the point
`s : Spec R ⟶ S`, and let `t = Spec φ ≫ s` for a ring map `φ : R → K` to a field. If the
ideals of `Z` are cut out by `P` at `t`, then in each chart `c` they are cut out by the images
under `φ` of the affine coordinates of the `P a` at `s`. -/
lemma isCutOut_of_isCutOutAt {J I K : Type} {S : Scheme} {r i : ℕ} {σ : ℕ → ℕ} [Field K]
    {P : I → LineBundle S J} (hP : ∀ a : I, (P a).IsLinearSystem) {R : CommRingCat} {s : Spec R ⟶ S}
    {l : I → J} (hl : ∀ a : I, LandsIn s ((P a).opens (l a))) {φ : R ⟶ CommRingCat.of K}
    {t : Spec (CommRingCat.of K) ⟶ S} {Z : Set (J → K)} (ht : Spec.map φ ≫ s = t)
    (hZ : IsCutOutAt r i σ P t Z) (c : J) :
    IsCutOut r i σ c (fun a : I ↦ φ.hom ∘ fun j : J ↦ (P a).transition (l a) j R s)
      (⨅ v ∈ {v ∈ Z | v c ≠ 0}, RingHom.ker (MvPolynomial.eval fun j : J ↦ v j / v c)) := by
  subst ht
  -- The coordinates are regular on the chart, so they commute with `φ`.
  have h_coord (a : I) (j : J) :
      (P a).transition (l a) j (CommRingCat.of K) (Spec.map φ ≫ s) =
        φ ((P a).transition (l a) j R s) :=
    ((hP a).isRegularOn_transition (l a) j) φ s (hl a)
  simpa only [h_coord, Function.comp_def] using hZ l (fun a ↦ (hl a).comp (Spec.map φ)) c

/-- The chart `c` of the linear system `L` on a scheme `X` over `Spec R` is affine, and `u` presents
its ring of sections as a quotient of the polynomial ring in the affine coordinates. Here
`specMap ψ` is the morphism of spectra given by a ring map `ψ`, and `ofSection g B t` is the value
of a section `g` at a `B`-valued point `t`. -/
structure IsChartPresentation {J : Type} {X : Scheme} {R : CommRingCat} (L : LineBundle X J)
    (s : X ⟶ Spec R) (c : J) (u : MvPolynomial J R →+* Γ(X, L.opens c)) : Prop where
  /-- The chart is affine. -/
  isAffineOpen : IsAffineOpen (L.opens c)
  /-- Every section over the chart is a polynomial in the coordinates. -/
  surjective : Function.Surjective u
  /-- `u` is compatible with the structure maps to `Spec R`. -/
  specMap_comp_C : specMap (u.comp C) = isAffineOpen.fromSpec ≫ s
  /-- At a point `t` of the chart, `u f` is the value of `f` at the affine coordinates of `t`. -/
  ofSection_eq {B : CommRingCat} {t : Spec B ⟶ X} (ht : LandsIn t (L.opens c))
    (f : MvPolynomial J R) :
    ofSection (u f) B t = eval₂Hom (Spec.preimage (t ≫ s)).hom (L.transition c · B t) f

section Charts

variable {J : Type} {X : Scheme} {R : CommRingCat} {L : LineBundle X J} {s : X ⟶ Spec R}
  {u : ∀ c : J, MvPolynomial J R →+* Γ(X, L.opens c)}

/-- `X` is flat over `Spec R` if the ring of each chart is a flat `R`-module. -/
lemma flat_of_isChartPresentation (hu : ∀ c : J, IsChartPresentation L s c (u c))
    (h_flat : ∀ c : J, Module.Flat R (MvPolynomial J R ⧸ ker (u c))) : Flat s := by
  let charts : X.OpenCover :=
    (AffineOpenCover.ofIsOpenCover _ (cover L) fun c ↦ (hu c).isAffineOpen).openCover
  refine HasRingHomProperty.instIsZariskiLocalAtSource.of_openCover charts fun c ↦ ?_
  -- (`RespectsIso` takes the property with its implicit arguments, hence `@`)
  obtain ⟨h_comp_equiv, -⟩ : RingHom.RespectsIso @RingHom.Flat := respectsIso
  have h_alg : ((u c).comp C).Flat := h_comp_equiv _
    (quotientKerEquivOfSurjective (hu c).surjective) (flat_algebraMap_iff.mpr (h_flat c))
  have h_spec : Flat (specMap ((u c).comp C)) := SpecMap_iff.mpr h_alg
  rwa [(hu c).specMap_comp_C] at h_spec

/-- `X` is reduced if the ideal of each chart is radical. -/
lemma isReduced_of_isChartPresentation (hu : ∀ c : J, IsChartPresentation L s c (u c))
    (h_rad : ∀ c : J, (ker (u c)).IsRadical) : IsReduced X := by
  let charts : X.OpenCover :=
    (AffineOpenCover.ofIsOpenCover _ (cover L) fun c ↦ (hu c).isAffineOpen).openCover
  have h_chart (c : charts.I₀) : IsReduced (charts.X c) :=
    (affine_isReduced_iff _).mpr
      ((ker_isRadical_iff_reduced_of_surjective (hu c).surjective).mp (h_rad c))
  exact IsReduced.of_openCover X charts

end Charts

/-- In the chart `c` of the base change of `z : A ⟶ S` along `b`, a map `φ` kills the ideal of the
chart exactly when the `φ (X j)` are the coordinates of a point of `A` in the chart `c` that lies
over the point of `S` given by `φ.comp C` and `b`. -/
lemma IsChartPresentation.ker_le_ker_iff {J B : Type} [CommRing B] {A S : Scheme}
    {N : LineBundle A J} {z : A ⟶ S} {R : CommRingCat} {b : Spec R ⟶ S} {c : J}
    {u : MvPolynomial J R →+* Γ(pullback z b, (N.pull (fst z b)).opens c)}
    (hu : IsChartPresentation (N.pull (fst z b)) (snd z b) c u) (φ : MvPolynomial J R →+* B) :
    ker u ≤ ker φ ↔ ∃ y : Spec (CommRingCat.of B) ⟶ A, LandsIn y (N.opens c) ∧
      y ≫ z = specMap (φ.comp C) ≫ b ∧
      ∀ j : J, N.transition c j (CommRingCat.of B) y = φ (X j) := by
  constructor
  · intro h_le
    -- `φ` factors as `ψ ∘ u`; the point is `Spec ψ` followed by the chart.
    obtain ⟨ψ, rfl⟩ : ∃ ψ : Γ(pullback z b, (N.pull (fst z b)).opens c) →+* B, ψ.comp u = φ :=
      ⟨u.liftOfSurjective hu.surjective ⟨φ, h_le⟩, u.liftOfSurjective_comp hu.surjective ⟨φ, h_le⟩⟩
    let y : Spec (CommRingCat.of B) ⟶ pullback z b := specMap ψ ≫ hu.isAffineOpen.fromSpec
    have h_in : LandsIn y ((N.pull (fst z b)).opens c) := landsIn_fromSpec _ _
    have h_eval : ψ.comp u = eval₂Hom (Spec.preimage (y ≫ snd z b)).hom
          ((N.pull (fst z b)).transition c · (CommRingCat.of B) y) :=
      ext fun f ↦ (ofSection_map_fromSpec _ (u f) _).symm.trans (hu.ofSection_eq h_in f)
    refine ⟨y ≫ fst z b, landsIn_preimage.1 h_in, ?_, ?_⟩
    · simp [h_eval, condition, specMap]
    · simp [h_eval]
  · rintro ⟨y, hy_in, hy_over, hy_coord⟩ f hf
    let y' : Spec (CommRingCat.of B) ⟶ pullback z b := lift y (specMap (φ.comp C)) hy_over
    have h_in : LandsIn y' ((N.pull (fst z b)).opens c) := by simpa [y', lift_fst]
    -- At the lift of `y`, the value of `u f` is `φ f`; it is zero as `u f = 0`.
    have h_value : ofSection (u f) (CommRingCat.of B) y' = φ f := by
      simpa [y', hy_coord, ← hom_eval₂, lift_snd, lift_fst] using hu.ofSection_eq h_in f
    simp [mem_ker, ← h_value, mem_ker.1 hf]

/-- If the base change of `z` to the local ring at `p` is flat, then `z` is flat at every point
whose image generalises `p`. -/
lemma flat_stalkMap_of_flat_snd {A S : Scheme} {z : A ⟶ S} {p : S}
    (h_flat : Flat (snd z (S.fromSpecStalk p))) {a : A} (ha : z a ⤳ p) :
    (z.stalkMap a).hom.Flat := by
  let s : Spec (S.presheaf.stalk p) ⟶ S := S.fromSpecStalk p
  have h_flat_comp : Flat (fst z s ≫ z) := by
    rw [condition]
    infer_instance
  -- `a` comes from a point `y` of the base change, and `fst z s` is bijective on stalks.
  obtain ⟨y, rfl⟩ : a ∈ Set.range (fst z s) :=
    (Pullback.range_fst z s).ge (range_fromSpecStalk.ge ha)
  have h_bij : Function.Bijective ((fst z s).stalkMap y) :=
    ⟨stalkMap_injective_of_flat _ y, Hom.stalkMap_surjective _ y⟩
  have h_stalk : ((fst z s ≫ z).stalkMap y).hom.Flat := stalkMap _ y
  rw [Hom.stalkMap_comp] at h_stalk
  exact (comp_iff_of_bijective_left h_bij).1 h_stalk

/-- Complex points `ξ w` of `S` and nonzero vectors `θ w` give points of `ℙ^J × S`. Their reduced
closure `A` is projective over `S`, with dense points `x w` over `ξ w` with coordinates `θ w`. -/
lemma exists_reduced_projective_closure {J Ω : Type} [Finite J] {S : Scheme}
    (ξ : Ω → (Spec (CommRingCat.of ℂ) ⟶ S)) {θ : Ω → J → ℂ} (hθ : ∀ w : Ω, θ w ≠ 0) :
    ∃ (A : Scheme) (z : A ⟶ S) (N : LineBundle A J) (x : Ω → (Spec (CommRingCat.of ℂ) ⟶ A)),
      N.IsProjEmbedding z ∧
      IsSeparatingFamily x ∧
      (∀ w : Ω, x w ≫ z = ξ w) ∧
      ∀ w : Ω, N.IsHomogeneousCoords (x w) (θ w) := by
  -- Each `θ w` has a nonzero, hence unit, entry `θ w (c w)`.
  choose c hc using fun w : Ω ↦ Function.ne_iff.1 (hθ w)
  -- `p w` is a point of `ℙ^J × S` over `ξ w` with homogeneous coordinates `θ w` for `O(1)`.
  choose p hp_over hp_coords using fun w : Ω ↦
    ProjSpace.exists_isHomogeneousCoords (ξ w) (hc w).isUnit
  -- `A` is the reduced closure of the points `p w`, embedded by the pull-back of `O(1)`.
  obtain ⟨A, ε, x, h_closed, h_fac, h_sep⟩ := exists_reduced_closure p
  refine ⟨A, ε ≫ Limits.prod.snd, ((ProjSpace.hyperplaneBundle J).pull Limits.prod.fst).pull ε, x,
    isProjEmbedding_projSpace.comp ε, h_sep, ?_, ?_⟩
  · simpa [← h_fac] using hp_over
  · simpa [← h_fac, ← IsHomogeneousCoords.pull_iff] using hp_coords

/-- Let `N` embed `A` in projective space over `S` along `z`, let `ξ` be a complex point of `S`, and
let `u` present the chart `c` of the fibre of `A` over `ξ`. A vector `θ₀` with `θ₀ c ≠ 0` whose
evaluation (scaled to `θ₀ c = 1`) vanishes on the ideal of the chart is the vector of homogeneous
coordinates of a point of `A` over `ξ`. -/
lemma exists_isHomogeneousCoords_of_ker_le_ker {J : Type} {A S : Scheme} {z : A ⟶ S}
    {N : LineBundle A J} (h_emb : N.IsProjEmbedding z) {ξ : Spec (CommRingCat.of ℂ) ⟶ S} {c : J}
    {u : MvPolynomial J (CommRingCat.of ℂ) →+* Γ(pullback z ξ, (N.pull (fst z ξ)).opens c)}
    (hu : IsChartPresentation (N.pull (fst z ξ)) (snd z ξ) c u) {θ₀ : J → ℂ} (hc : θ₀ c ≠ 0)
    (h_le : ker u ≤ ker (eval (θ₀ · / θ₀ c))) :
    ∃ x : Over.mk ξ ⟶ Over.mk z, N.IsHomogeneousCoords x.left θ₀ := by
  obtain ⟨y, hy_in, hy_over, hy_coord⟩ : ∃ y : Spec (CommRingCat.of ℂ) ⟶ A, LandsIn y (N.opens c) ∧
      y ≫ z = specMap ((eval (θ₀ · / θ₀ c)).comp C) ≫ ξ ∧
      ∀ j : J, N.transition c j (CommRingCat.of ℂ) y = eval (θ₀ · / θ₀ c) (X j) :=
    (hu.ker_le_ker_iff _).mp h_le
  -- `θ₀` is `θ₀ c` times the affine coordinates of `y` in the chart `c`.
  have h_scale : θ₀ c • (N.transition c · (.of ℂ) y) = θ₀ :=
    funext fun k ↦ by simp [hy_coord, mul_div_cancel₀ _ hc]
  have hy : N.IsHomogeneousCoords y θ₀ := by
    rw [← h_scale]
    exact (h_emb.isLinearSystem.isHomogeneousCoords_transition hy_in).smul hc.isUnit
  have hy_w : y ≫ z = ξ := by simp [hy_over, MvPolynomial.eval, specMap]
  exact ⟨Over.homMk y hy_w, hy⟩

end FlatClosure

end New.Variety.ThetaNull

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Zeros.PrimeError
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A weighted prime-counting error term and its poles at zeros of L-functions

Let `d` be a prime and `χ_K = (·/d)` the Legendre symbol. We study the remainder `R_q` of a weighted
sum over the prime powers `n ≡ 1` modulo `q` with `χ_K(n) ≠ 1`. Its Laplace transform sees the zeros
of the Dirichlet `L`-functions modulo `q` and of their twists by `χ_K`.

* `New.lambdaKResidueClass`: the weight `λ(n) = Λ(n) (1 - χ_K(n))` on `n ≡ 1` modulo `q`; it is
  nonnegative.
* `New.logDerivMean`: the mean `G_q` over the characters `ψ` modulo `q` of the differences of the
  logarithmic derivatives of `New.entireL (New.quadTwist ψ d)` and `New.entireL ψ`, less `1 / φ(q)`.
* `New.primeRemainder`: `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - re G_q(1)`.
* `New.LSeries_lambdaKResidueClass_eq_add_logDerivMean`: for odd `d` prime to `q`, the Dirichlet
  series of `λ` is `s / (φ(q) (s - 1)) + G_q(s)` in `re s > 1`.
* `New.isPolar_primeRemainder`: for `d ≡ 7` modulo `8` prime to `q`, the transform of
  `v ↦ R_q(e ^ v)` has at most simple poles in `re s > 0`, none at `1`, and at `s ≠ 1` with the
  residue `(n(s) - n'(s)) / (φ(q) s (1 - s))`, where `n(s)` and `n'(s)` are the sums of the orders
  at `s` of these `L`-functions and of their twists.

Here `New.entireL ψ` is `L(s, ψ)`, times `s - 1` if `ψ` is principal, `New.quadTwist ψ d` is the
character `ψ χ_K`, and `New.chowlaSelbergConst d` is, for odd `d`, `γ - re L'/L(1, χ_K)`, with `γ`
Euler's constant.

## Relation to the literature

The transform of a weighted prime sum in a residue class is computed by orthogonality of characters
and partial summation. Source: Davenport, Multiplicative Number Theory.
-/

noncomputable section

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Real _root_.Topology _root_.ArithmeticFunction.vonMangoldt

namespace New

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/-! ### The weights, their partial sums and the error term -/

/-- The sum `y ^ (-r) ∑_{1 ≤ n ≤ y} λ(n) n ^ (r - 1)` with `λ = lambdaKResidueClass d q`, used for
`r = 0` and `r = 1`. -/
def lambdaKSum (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, lambdaKResidueClass d q n / n * n ^ r) / y ^ r

/-- The remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`, with
`λ = lambdaKResidueClass d q` and `c_q = re G_q(1)`, `G_q = logDerivMean d q`; see
`primeRemainder_eq_sum_posPart`. For odd `d` prime to `q` this is the constant for which
`R_q(x) → 0` as `x → ∞`, as `tendsto_primeRemainder` in `New.Reduction.Zeros.PrimeNumberTheorem`
proves. -/
def primeRemainder [NeZero q] (x : ℝ) : ℝ :=
  lambdaKSum d q 0 x - lambdaKSum d q 1 x - x.log / φ q - re (logDerivMean d q 1)

/-! ### The Dirichlet series and the Laplace transform -/

/-! ### The poles of the Laplace transform -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Zeros.PrimeNumberTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The prime number theorem for the remainders `R_q`

Let `d` be a prime and `q ≥ 1`. The remainder `R_q(y)` is an integral of the error `𝓔_q(t)` in the
weighted count (`primeRemainder_eq_integral_countError_sub`), so it varies slowly. For odd `d` prime
to `q` its absolute value is at most `(log y) ^ (-B)` for all large `y`, for every natural number
`B`; so it tends to `0`, which characterises the constant `c_q` in its definition.

Notions from other files:
* `lambdaKResidueClass d q n` is `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q`, and `0` for other
  `n`.
* `entireL ψ` is `L(s, ψ)`, multiplied by `s - 1` if `ψ` is principal; `quadTwist ψ d` is the
  product of `ψ` and the Legendre symbol `(·/d)`.
* `logDerivMean d q` is the function `G_q` that continues `∑ λ(n) n ^ (-s) - s / (φ(q) (s - 1))`
  when `d` is odd and prime to `q`.
* `primeRemainder d q y` is `R_q(y) = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q` with
  `c_q = re G_q(1)`.

## Relation to the literature

Known result: Prime number theorem in arithmetic progressions with an error term that saves every
power of the logarithm. It is a case of the Siegel–Walfisz theorem. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Cor. 11.19. Form here: the modulus is fixed, and the count is
the smoothed sum `∑_{n ≤ y} λ(n) (1/n - 1/y)` over the prime powers `n ≡ 1` mod `q`; for `d ≡ 3` mod
`4` the primes that split in `ℚ(√-d)` have weight zero.
-/

open _root_.ArithmeticFunction.vonMangoldt _root_.Complex _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Nat _root_.Nat _root_.Filter.Nat _root_.Finset.Nat _root_.Real _root_.Topology

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

variable (d q) in
/-- The error `𝓔_q(t) = ∑_{n ≤ t} λ(n) - t / φ(q)` in the count with the weights
`λ = lambdaKResidueClass d q`, that is `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q` and `λ(n) = 0`
otherwise. -/
noncomputable def countError (t : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n - t / φ q

end New
end GRHReadable
end


