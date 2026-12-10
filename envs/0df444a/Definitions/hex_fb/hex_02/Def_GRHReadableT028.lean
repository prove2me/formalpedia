-- Prove2me | Definitions.hex_fb.hex_02.Def_GRHReadableT028
-- name    : GRHReadableT028
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:12:24.121244+00:00
-- url     : https://prove2.me/theorems/fb025e4a-24e4-5b80-b53f-793a8fe421d5
-- title:
--   Definitions bundle GRHReadableT028 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 126 declarations of that development: 29 definitions, 2 inductive types or structures, 5 instances and 90 theorems. The definitions and types are `GRHReadable.New.DiscreteModule.HoldsCorestrictions`, `GRHReadable.New.DiscreteModule.Hom.mapZ1`, `GRHReadable.New.DiscreteModule.cartierDual`, `GRHReadable.New.DiscreteModule.evalCup`, `GRHReadable.New.IsFinAdelePresentation`, `GRHReadable.New.Parameters.bigOmega`, `GRHReadable.New.Period.Bmax.pUnit`, `GRHReadable.New.Period.coordAction`, `GRHReadable.New.Period.matrixRep`, `GRHReadable.New.Period.overZp`, `GRHReadable.New.Period.periodTensorMap`, `GRHReadable.New.Period.repMatrix`, `GRHReadable.New.Period.χ`, `GRHReadable.New.Variety.HasCohomDenseImage`, `GRHReadable.New.Variety.IsAcyclicOver`, `GRHReadable.New.Variety.IsCohomContinuous`, `GRHReadable.New.Variety.IsTestCohomEquiv`, `GRHReadable.New.Variety.TestCohomology.antitoneFamily`, `GRHReadable.New.Variety.TestCohomology.map`, `GRHReadable.New.Variety.ellAdicCoeff`, `GRHReadable.New.Variety.ellAdicCohom`, `GRHReadable.New.Variety.ellAdicPull`, `GRHReadable.New.Variety.locConstClass`, `GRHReadable.New.adjoinRootAdelePowerBasis`, `GRHReadable.New.detChar`, `GRHReadable.New.faithfulChar`, `GRHReadable.New.hyperplaneSum`, `GRHReadable.New.inertiaAbove`, `GRHReadable.New.mass`, `GRHReadable.New.monicsOfDegree`, `GRHReadable.New.unitaryLevel`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Unitary.ComponentsAndBlockSums`, `Lib.Adelic.Unitary.Defs`, `Lib.Adelic.Witt.WittTheorem`, `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.GaloisCohomology.ShapiroCorestriction`, `Lib.ClassField.Local.ArtinMap`, `Lib.ClassField.Places.DecompositionCyclotomic`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.EllAdicCohomology`, `Lib.Cohomology.Etale.FilteredLimits`, `Lib.Cohomology.Etale.ProperFunctors`, `Lib.Cohomology.ProperBaseChange.SubringSplitting`, `Lib.DiscreteSeries.Haar.GramCoordinates`, `Lib.GLn.SchurModule.SchurMatrix`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Analysis.MeanValueAndTaylor`, `Lib.General.LinearAlgebra.IdempotentRadical`, `Lib.General.LinearAlgebra.IntegralLattices`, `Lib.General.NumberTheory.CMFields`, `Lib.LocalGL.Green.CuspidalFunctions`, `Lib.LocalGL.Green.TauFunctions`, `Lib.PadicComparison.Completion`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.PadicHodge.Kisin.Bicommutant`, `Lib.PadicHodge.Kisin.Charts`, `Lib.PadicHodge.PeriodRings.Ainf`, `Lib.PadicHodge.PeriodRings.CrystallineRings`, `Lib.PadicHodge.TateSen`, `Lib.Shimura.ThetaModuli.FlatClosure`, `Lib.Shimura.Uniformisation.AdelicFrames`, `Lib.Weil.Fock.Basic`, `Lib.Weil.Fock.WeightedNorms`, `New.Derivatives.Divisibility.NullFrames`, `New.Reduction.Data.FieldsAndPlaces`, `New.UpperBound.ElementaryDivisors.DefectCount`.
--
--   **Imports.** It imports the bundles `GRHReadableT013`, `GRHReadableT014`, `GRHReadableT015`, `GRHReadableT016`, `GRHReadableT017`, `GRHReadableT018`, `GRHReadableT019` and `GRHReadableT020` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT036`, `GRHReadableT037`, `GRHReadableT038`, `GRHReadableT039`, `GRHReadableT040`, `GRHReadableT041` and `GRHReadableT043`; the proof of `GRHReadable.New.rankInner_greenCuspidal_mulMoebius`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fd.hex_3b.Def_GRHReadableT013
import Definitions.hex_2b.hex_b9.Def_GRHReadableT014
import Definitions.hex_31.hex_93.Def_GRHReadableT015
import Definitions.hex_60.hex_ea.Def_GRHReadableT016
import Definitions.hex_8f.hex_d6.Def_GRHReadableT017
import Definitions.hex_e6.hex_a9.Def_GRHReadableT018
import Definitions.hex_ed.hex_25.Def_GRHReadableT019
import Definitions.hex_20.hex_40.Def_GRHReadableT020

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

attribute [local simp] G.adeleMatrix

variable (E : Type*) [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-! ### Hermitian spaces with a point -/

variable (n)

/-- The mass of the genus of O_E^l: the sum of 1/#(Γ ∩ gK_0g⁻¹) over the classes ΓgK_0 in G_f,
where Γ is the image of U_l(E), the rational unitary group of the standard space `stdSpace`. -/
def mass (l : ℕ) : ℝ := (classSum (stdSpace E (Fin l)).Γf (stdLevel E (Fin l)) 1 : ℝ)

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Set end GRHReadable.Set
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

section CocycleCounts

open _root_.Function _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.AddSubgroup _root_.AddSubgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  {M N P : DiscreteModule R Γ} (ι : M.Hom N) {π : N.Hom P}

/-- For a morphism ι: M → N of Γ-modules, the map on continuous 1-cocycles Z¹(M) → Z¹(N) given
by composing with ι. -/
abbrev Hom.mapZ1 : New.Z1 M.ρ →+ New.Z1 N.ρ :=
  pairMapZ1 (ContinuousMonoidHom.id Γ) ι.toLinearMap ι.isIntertwining

end New.DiscreteModule

end CocycleCounts

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.besselFrame_castSucc _root_.GRHReadable.New.besselFrame_top _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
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

section AdelicRingDefs

open _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {l m : Type*} {n : Type*} (M N : Matrix m n A)

/-! ### Integral vectors and matrices -/

variable {R M N}

lemma IsIntMatrix.add (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) : IsIntMatrix R (M + N) :=
  fun i j ↦ R.add_mem (hM i j) (hN i j)

lemma IsIntMatrix.sub (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) : IsIntMatrix R (M - N) :=
  fun i j ↦ R.sub_mem (hM i j) (hN i j)

lemma IsIntMatrix.one [DecidableEq n] : IsIntMatrix R (1 : Matrix n n A) :=
  fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

variable [Fintype n]

variable [DecidableEq n] (R M) (g : Aˣ) [StarRing A] [TopologicalSpace A]

/-! ### Adelic pairs, indices, lattices and levels -/

/-- The subgroup of the unitary group U(J) over A of elements lying in GL_n(R) and congruent to
1 modulo the unit g of A, that is, with g⁻¹(k − 1) integral. -/
def unitaryLevel (J : Matrix n n A) : Subgroup (U J) :=
  ((congruenceGL (R ∙ (g : A)) id).subgroupOf (U J)).copy
      {k : U J | k.val ∈ intGL n R ∧ IsIntMatrix R (g⁻¹ • ((k.val : Matrix n n A) - 1))} <| by
    ext k
    change k.val ∈ intGL n R ∧ (∀ i j : n, (g⁻¹ • ((k.val : Matrix n n A) - 1)) i j ∈ R) ↔
      k.val ∈ intGL n R ∧ ∀ i j : n, ((k.val : Matrix n n A) - 1) i j ∈ R ∙ (g : A)
    -- An entry `a` lies in `R ∙ g` if and only if `g⁻¹ * a ∈ R`.
    simp only [Filling.mem_span_unit_iff, Matrix.smul_apply, Units.smul_def, smul_eq_mul]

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

section UnimodularForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex

variable {A l n μ : Type*} [CommRing A] {R : Subring A} {M : Matrix l μ A}
  [Fintype n] [DecidableEq n] {𝔰 : Shape} {k : GL n A}

variable {u : Aˣ} [StarRing A] {J : Matrix n n A} {T : 𝔰.Form A} {x : U J}

/-- An isometry `x` of `J` lies in the principal congruence subgroup of level `u` if and only if
`x` lies in GL_n(R) and `u⁻¹ (x - 1)` has entries in `R`. -/
lemma mem_unitaryLevel_def :
    x ∈ unitaryLevel R u J ↔ x.val ∈ intGL n R ∧
      IsIntMatrix R (u⁻¹ • ((x.val : Matrix n n A) - 1)) := .rfl

section

omit [StarRing A]

lemma IsIntMatrix.neg (hM : IsIntMatrix R M) : IsIntMatrix R (-M) :=
  fun i j ↦ R.neg_mem (hM i j)

/-- If the Gram matrix `T` of the middle space has entries in `R`, then so has the Gram matrix
`T.splitGram` with `ϱ` hyperbolic planes added: its entries are `0`, `1` or entries of `T`. -/
lemma IsIntMatrix.isInt_splitGram (hT : IsIntMatrix R T) : IsIntMatrix R T.splitGram := by
  aesop (add simp [IsIntMatrix, splitGram, Matrix.one_apply])

end

/-! ### Congruence subgroups and unimodular forms -/

/-- The principal congruence subgroup of level `1` is the group of isometries of `J` in GL_n(R). -/
lemma unitaryLevel_one : unitaryLevel R 1 J = (intGL n R).subgroupOf (U J) := by
  ext x
  simpa [mem_unitaryLevel_def, Subgroup.mem_subgroupOf] using fun hx ↦ hx.isIntMatrix.sub .one

namespace IsUnimodular

lemma isIntMatrix (hJ : IsUnimodular R J) : IsIntMatrix R J := by
  obtain ⟨-, g, hg, rfl⟩ := hJ
  exact hg.isIntMatrix

/-- A unimodular matrix (hermitian and in GL_n(R)) has a unit as determinant, and its inverse has
entries in `R`. -/
lemma isUnit_det_and_isIntMatrix_inv (hJ : IsUnimodular R J) :
    IsUnit J.det ∧ IsIntMatrix R J⁻¹ := by
  obtain ⟨-, g, hg, rfl⟩ := hJ
  exact ⟨isUnits_det_units g, by simpa using hg.isIntMatrix_inv⟩

/-- If the Gram matrix T of the middle space is unimodular (hermitian and invertible over the
subring R), then so is the Gram matrix `T.splitGram` of the space obtained by adding ϱ hyperbolic
planes. -/
lemma splitGram (hT : IsUnimodular R T) : IsUnimodular R T.splitGram := by
  obtain ⟨hT_herm, g, hg, rfl⟩ := hT
  -- The inverse of `splitGram g` is `splitGram` of the inverse of `g`.
  let g' : GL 𝔰.BesselIndex A :=
    ⟨Shape.Form.splitGram g.val, Shape.Form.splitGram g⁻¹.val,
      splitGram_mul_splitGram_eq_one g.mul_inv, splitGram_mul_splitGram_eq_one g.inv_mul⟩
  have hg' : g' ∈ intGL _ R :=
    mem_intGL.2 ⟨hg.isIntMatrix.isInt_splitGram, hg.isIntMatrix_inv.isInt_splitGram⟩
  refine ⟨?_, g', hg', rfl⟩
  simpa [New.splitGram, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose] using hT_herm

end IsUnimodular

end UnimodularForms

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

/-- The lift of `f` along `π` takes the value `f (π M₀)` at a matrix `M₀` over `R`, viewed as a
matrix over `A`. -/
lemma liftIntegralFn_map_subtype {B : Type*} (π : R → B) [Fintype m] (f : Matrix m n B → ℂ)
    (M₀ : Matrix m n R) : liftIntegralFn π f (M₀.map R.subtype) = f (M₀.map π) :=
  dif_pos fun i j ↦ (M₀ i j).property

/-- The lift of `f` along `π` vanishes at a matrix with an entry outside `R`. -/
lemma liftIntegralFn_of_not_isIntMatrix {B : Type*} (π : R → B) [Fintype m]
    (f : Matrix m n B → ℂ) (hM : ¬IsIntMatrix R M) : liftIntegralFn π f M = 0 :=
  dif_neg hM

variable [DecidableEq n]

omit [Fintype n] in
lemma single_mem_intVectors (j : n) : Pi.single j 1 ∈ intVectors R n :=
  fun i ↦ by by_cases hij : i = j <;> simp [hij]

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
-- module Solutions.GRHReadable.Lib.GaloisRep.Hilbert90.UnitaryGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.U end GRHReadable.New.U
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

section UnitaryHilbert90

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.U _root_.RingHom

namespace New

variable {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n] [StarRing O] {τ : O →+* O} {p : ℕ}

/-- Hilbert 90 for the unitary group `U 1` (matrices with `gᴴ g = 1`) at level `m`. Let `O` be
profinite, let `τ` be tame at level `0` and at level `m`, commute with `star` and fix `c`, with
`c - star c` a unit, and let `star m = m`. Tame at level `m` means: `τ m = m`, `τ ^ p = 1`, `0 < p`,
some `e` has `∑ i < p, τ^i e ≡ 1` mod `m`, and every prime modulo which some `τ^i` with `0 < i < p`
is the identity contains `m`. If the unitary `s` is `1 + m Y` and its twisted norm
`s · τ s ⋯ τ^{p-1} s` is `1` (`mapEnd hτ` applies `τ` to the entries), then `s · τ g = g`, that is
`s = g · (τ g)⁻¹`, for a unitary `g = 1 + m W`. -/
lemma unitary_hilbert90_at_level (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) (s : U (1 : Matrix n n O)) {Y : Matrix n n O}
    (hm_star : star m = m) (h_tame : IsTameAtLevel τ p m) (hs : (s : Matrix n n O) = 1 + m • Y)
    (hs_norm : ((twistedNorm (mapEnd hτ) p s : U (1 : Matrix n n O)) : Matrix n n O) = 1) :
    ∃ (g : U (1 : Matrix n n O)) (W : Matrix n n O),
      s * mapEnd hτ g = g ∧ (g : Matrix n n O) = 1 + m • W := by
  -- Split `s` in `GL n O` by some `k ≡ 1 mod m`, then correct `k` to a unitary `k * g` by a
  -- `τ`-fixed orthonormal frame `g` of the hermitian matrix `kᴴ * k`.
  have h_norm : twistedNorm (GeneralLinearGroup.map τ) p (s : GL n O) = 1 :=
    (map_twistedNorm (U 1).subtype (fun g ↦ rfl) p s).symm.trans (Units.ext hs_norm)
  obtain ⟨k, W, hk_cob, hk⟩ := h_tame.hilbert90_gl (.inr hO) (s : GL n O) hs h_norm
  -- `kᴴ * k` is fixed by `τ` because `sᴴ * s = 1`.
  have h_prod : ((s : Matrix n n O) * k.val.map τ)ᴴ * ((s : Matrix n n O) * k.val.map τ) =
      k.valᴴ * k.val := by rw [hk_cob]
  have h_fix : (k.valᴴ * k.val).map τ = k.valᴴ * k.val := by
    simpa [conjTranspose_map _ hτ, ← inv_val_eq_conjTranspose, mul_assoc] using h_prod
  have hkk_unit : IsUnit (k.valᴴ * k.val) := (star k * k).isUnit
  obtain ⟨g, V, hg, hg_fix, hg_frame⟩ :=
    exists_fixed_orthonormal_frame hO h_tame_zero hc hc_unit hτ hkk_unit (by simp) h_fix
  have h_lev : k.valᴴ * k.val - 1 = m • (W + Wᴴ * k.val) := by
    simp [hk, hm_star, mul_add, add_mul, smul_add, smul_smul, add_comm, add_left_comm, add_assoc,
      sub_eq_iff_eq_add']
  refine ⟨of isUnit_one (k.val * g) (by simpa [conjTranspose_mul, Matrix.mul_assoc] using hg_frame),
    W + k.val * V * (W + Wᴴ * k.val), ?_, ?_⟩
  · -- on matrices, `s * τ (k g) = (s * τ k) * τ g = k * g`
    simp [Units.ext_iff, U.map, ← mul_assoc, hk_cob, hg_fix, Subtype.ext_iff]
  · calc k.val * g = k.val + m • (k.val * V * (W + Wᴴ * k.val)) := by
          simp [hg, h_lev, mul_add, mul_assoc]
      _ = 1 + m • (W + k.val * V * (W + Wᴴ * k.val)) := by rw [smul_add, ← add_assoc, ← hk]

end New

end UnitaryHilbert90

/-!
## Hilbert 90 for finite ideles

`New.hilbert90_finite_idele` is Hilbert's Theorem 90 for the finite adeles of `L` and an
automorphism `σ` of `L/K`, acting through `New.adeleMap`. It follows from Galois descent for the
semilinear map `x ↦ u * σ x`, together with the fact that two of its fixed points have a common
divisor that is again fixed.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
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

section OrthonormalAdelic

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.New

variable {E : Type _} {n : Type _} [Field E] [NumberField E] [Fintype n]
variable [IsCMField E] [HasPrimitiveRoot5040 E]

/-- Let the CM field `E` contain a primitive root of unity of order 5040, and let `Ô E` be its ring
of integral finite adeles. A hermitian matrix `b` with entries in the finite adeles `𝔸f E`, lying in
`GL_n(Ô E)` (`IsUnimodular (Ô E) b`) satisfies `kᴴ b k = 1` for some `k` in `GL_n(Ô E)`.

An adelic variant, over all finite places at once, of the local fact that unimodular hermitian
lattices in the unramified case have orthonormal bases (Kirschmer). -/
lemma New.exists_orthonormal_Ô [DecidableEq n] {b : Matrix n n (𝔸f E)}
    (hb : IsUnimodular (Ô E) b) : ∃ k ∈ intGL n (Ô E), k.valᴴ * b * k.val = 1 := by
  -- `b` comes from an invertible hermitian matrix `B` over the ring `Ô E`, where
  -- `exists_orthonormal_frame_Ô` gives an orthonormal frame.
  obtain ⟨hb_herm, u, hu, rfl⟩ := hb
  obtain ⟨B, rfl⟩ : ∃ B : GL n (Ô E), GeneralLinearGroup.map (Ô E).subtype B = u := hu
  have hB_herm : B.valᴴ = B := by simpa [← ext_iff, Subtype.ext_iff] using hb_herm
  obtain ⟨g, -, -, hg : gᴴ * B * g = 1⟩ := exists_orthonormal_frame_Ô B.isUnit hB_herm
  -- `g` is invertible over `Ô E`, with inverse `gᴴ * B`; map everything to the adeles
  let G : GL n (Ô E) := ⟨g, gᴴ * B, mul_eq_one_symm hg, hg⟩
  refine ⟨GeneralLinearGroup.map (Ô E).subtype G, ⟨G, rfl⟩, ?_⟩
  change (g.map (Ô E).subtype)ᴴ * B.val.map (Ô E).subtype * g.map (Ô E).subtype = 1
  rw [← map_conjTranspose_mul_mul (Ô E).subtype (by simp), hg]
  simp

end OrthonormalAdelic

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

omit [IsCMField E] in
/-- A square matrix over the ring `Ô E` of integral finite adeles is invertible if its reduction
to the residue field at every finite place is invertible. -/
lemma isUnit_of_forall_isUnit_reduceAt {M : Matrix n n (Ô E)}
    (hM : ∀ w : FinPlace E, IsUnit ((reduceAt w).mapMatrix M)) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, isUnit_Ô]
  intro w
  have h_ne : reduceAt w M.det ≠ 0 := by
    simpa [RingHom.map_det] using ((isUnit_iff_isUnit_det _).1 (hM w)).ne_zero
  exact (mem_Ô.1 M.det.property w).eq_of_not_lt (by rwa [← reduceAt_eq_zero])

omit [IsCMField E] in
/-- For square matrices `a`, `x`, `y` over the ring `Ô E` of integral finite adeles of a number
field `E`, there is a matrix `c` such that `a + (1 - a * x) * c * (1 - y * a)` is invertible. -/
lemma exists_isUnit_add_Ô (a x y : Matrix n n (Ô E)) :
    ∃ c : Matrix n n (Ô E), IsUnit (a + (1 - a * x) * c * (1 - y * a)) := by
  -- Write `a = p * D * q` in Smith form and take `c = p * e * q`, where the diagonal idempotent `e`
  -- has `i`-th entry `1` at the places where `d i` reduces to zero, and `0` at the others.
  classical
  obtain ⟨p, -, q, -, d, rfl : a = p.val * diagonal d * q.val⟩ :=
    isValuationPair_Ô.top.smith_normal_form a
  set D : Matrix n n (Ô E) := diagonal d
  let ε (i : n) : Ô E := ⟨idem {w : FinPlace E | reduceAt w (d i) = 0}, idem_mem_Ô _⟩
  let e : Matrix n n (Ô E) := diagonal ε
  refine ⟨p * e * q, isUnit_of_forall_isUnit_reduceAt fun w ↦ ?_⟩
  set r : Matrix n n (Ô E) →+* Matrix n n (ResField w) := (reduceAt w).mapMatrix (m := n)
  -- modulo `w`, in each diagonal position exactly one of `D` and `e` is non-zero
  have hε_red (i : n) : reduceAt w (ε i) = if reduceAt w (d i) = 0 then 1 else 0 := by
    -- `reduceAt_eq_zero` would rewrite the condition that defines `ε i`
    simp [ε, -reduceAt_eq_zero]
  have hr_diagonal (v : n → Ô E) : r (diagonal v) = diagonal fun i ↦ reduceAt w (v i) :=
    diagonal_map (map_zero _)
  have ⟨D_mul_e, e_mul_D, e_mul_e⟩ : r D * r e = 0 ∧ r e * r D = 0 ∧ r e * r e = r e := by
    simp [D, e, hr_diagonal, hε_red, funext_iff, -reduceAt_eq_zero]
  have d_add_ε (i : n) : reduceAt w (d i) + reduceAt w (ε i) ≠ 0 := by grind [hε_red i]
  have h_add_unit : IsUnit (r D + r e) := by
    simp [D, e, hr_diagonal, isUnit_iff_isUnit_det, Finset.prod_ne_zero_iff, d_add_ε]
  -- these relations show that `D + e` is a two-sided multiple of the matrix modulo `w`
  have h_multiple : r ((1 + D * q * x * p * e) * p⁻¹ *
      (p * D * q + (1 - p * D * q * x) * (p * e * q) * (1 - y * (p * D * q))) *
      (q⁻¹ * (1 + e * q * y * p * D))) = r D + r e := by
    simp [add_assoc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, D_mul_e, e_mul_D, e_mul_e,
      ← mul_assoc (r D) (r e), ← mul_assoc (r e) (r D), ← mul_assoc (r e) (r e)]
  rw [← h_multiple, map_mul, map_mul] at h_add_unit
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h_add_unit)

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

section EichlerMaps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Fin _root_.Matrix.Fin

namespace New

variable {A : Type*} [CommRing A] [StarRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

variable {𝔰 : Shape} {T : 𝔰.Form A} {γ : T.G}

/-- The matrix `T.frameGram γ` is `fᴴ J (γ f)`, where `J = T.splitGram` and `frameImage γ` consists
of the columns of `γ` at the frame indices, so that `f = frameImage 1` is the frame itself. -/
lemma Filling.frameGram_eq_frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
    T.frameGram γ =
      (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))ᴴ * (T.splitGram * frameImage γ) := by
  ext i j
  simp [frameGram, Matrix.mul_apply, Matrix.one_apply]

end New

end EichlerMaps
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.ComponentsAndBlockSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable {S w}

/-! ### Integrality and supports in the unitary group -/

/-- The elements supported outside `S ∪ S̄` are those whose components at the places of `S`
are `1`. -/
lemma Gf.supportedOn_compl : supportedOn n S.conjClosureᶜ = trivialOn n S := by
  ext g
  grind [mem_supportedOn, mem_trivialOn, atPlace_star_eq_one_iff, star_star]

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
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ShapiroCorestriction
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Shapiro's lemma, corestriction and reduction of H² statements to steps of prime index

Let `Γ` be a compact group, `U` an open subgroup and `M` a discrete `Γ`-module. `M.restrictTo U` is
`M` as a `U`-module, and `M.resH2 U` is restriction `H²(Γ, M) → H²(U, M)`. `M.funModule U` is the
module of functions `Γ ⧸ U → M` with `(g F) x = g (F (g⁻¹ x))`. The file proves the parts of
Shapiro's lemma that are needed, the norm from `U` on invariants with a projection formula for the
symbols `(χ, w)`, and the fact that a class in `H²` that dies on `U` is killed by `[Γ : U]`.

## Main definitions and results

* `New.DiscreteModule.shapiroZ1`, `New.DiscreteModule.shapiroH2`: restrict a cocycle to `U` and
  evaluate it at the coset `U`.
* `New.DiscreteModule.shapiro_H0`, `New.DiscreteModule.shapiro_H1`,
  `New.DiscreteModule.shapiroH2_injective`: the parts of Shapiro's lemma that are used. In degree
  zero, every `Γ`-invariant function is `x ↦ x.out y` for some `U`-invariant `y`. In degree one, a
  cocycle whose image is a coboundary is itself a coboundary. In degree two, the map is injective.
* `New.DiscreteModule.corestrictH0`: the norm from `U`.
  `New.DiscreteModule.cyclicClass_corestrictH0` gives the projection formula: if `α` restricts on
  `U` to `(χ|U, w)`, then `(χ, N w)` is `[Γ : U] α`.
* `New.DiscreteModule.mem_of_prime_step`: a class `α` in `H²(Γ, M)` lies in a subgroup `S` if it
  dies on an open normal subgroup `W` and the vanishing of `α - s` (some `s ∈ S`) can be lifted
  through normal steps of prime index. The proof climbs a chain of `l`-subgroups of a finite
  quotient `Γ ⧸ W`, as in Sylow's theorem.
* `New.DiscreteModule.HoldsCorestrictions`: a group of cocycles of `Γ` contains the coboundaries and
  corestrictions of a given group of cocycles of an open subgroup `U`; it is used in local duality.

Notions from other files:
* `New.cyclicClass`: The symbol (χ, w) = δχ ∪ w in H²(G,M) of a continuous character χ: G → ℚ/ℤ
  (`New.QZChar`) and an invariant w. It is the class of (g,h) ↦ carry(χ(g), χ(h))·w.
* `New.H2`: Continuous cohomology H²(G,M): continuous 2-cocycles of ρ modulo coboundaries of
  continuous 1-cochains.

## Relation to the literature

Known; see `Lib.ClassField.GaloisCohomology.KummerCyclicClasses` for sources.
-/

noncomputable section

/-!
## Shapiro's lemma, norms and corestriction for open subgroups

Corestriction on `H²` is not defined as a map. `New.DiscreteModule.mapH2_sum_eq_index_smul`
expresses corestriction after restriction through a class `β` with values in the functions
`Γ ⧸ U → M`. This class is summed over the cosets by `New.DiscreteModule.sum`.
-/

/-! ## Reduction to steps of prime index and corestriction of cocycles -/

section SylowReduction

open _root_.QuotientGroup _root_.QuotientAddGroup _root_.GRHReadable.Subgroup _root_.Subgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {M : DiscreteModule R Γ} [CompactSpace Γ]

/-- The group `Y ≤ Z¹(Γ, M)` of cocycles contains every coboundary and a corestriction of each
cocycle in `Y' ≤ Z¹(U, M)`, for an open subgroup `U` of `Γ`. -/
structure HoldsCorestrictions (U : OpenSubgroup Γ) (Y' : AddSubgroup (Z1 (M.restrictTo U).ρ))
    (Y : AddSubgroup (Z1 M.ρ)) : Prop where
  /-- Every coboundary `g ↦ g m - m` lies in `Y`. -/
  coboundary_mem : ∀ m : M.V, M.coboundary m ∈ Y
  /-- Each `y ∈ Y'` is the Shapiro image (restrict to `U`, evaluate at the trivial coset) of a
  cocycle `F` with values in the functions `Γ ⧸ U → M` whose sum over `Γ ⧸ U` lies in `Y`. -/
  exists_corestriction :
    ∀ y ∈ Y', ∃ F : ↥(Z1 (M.funModule U).ρ), M.shapiroZ1 U F = y ∧ (M.sum U).mapZ1 F ∈ Y

end New.DiscreteModule

end SylowReduction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCyclotomic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

open _root_.Function _root_.NeZero _root_.ZMod _root_.HasEnoughRootsOfUnity _root_.PadicInt _root_.Units _root_.rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

variable (l)

/-- Let `Γ` act on the algebraically closed field `Ω` of characteristic `0`, let `σ ∈ Γ` be a
Frobenius for the natural number `q` at the valuation subring `A` of `Ω`, and let the prime `l` be
a unit of `A`. Then the `l`-adic cyclotomic character takes the value `q` at `σ`. -/
lemma IsFrob.cyclotomicChar_eq (h_frob : IsFrob A q σ) (hl : A l = 1) :
    (cyclotomicChar Ω l σ).val = q := by
  -- an `l`-adic integer is determined by its residues modulo the powers of `l`, and each residue is
  -- the value at `σ` of the character modulo `l ^ r`
  have h_res (r : ℕ) : (cyclotomicCharMod Ω (l ^ r) σ).val = q :=
    h_frob.cyclotomicCharMod_eq (by simp [hl])
  simpa [← ext_of_toZModPow, cyclotomicCharMod_prime_pow_eq] using h_res

/-- An element of the inertia group of `A` lies in the kernel of the `l`-adic cyclotomic character
when the prime `l` is a unit of `A`. -/
lemma cyclotomicChar_eq_one_of_mem_inertiaGroup (hσ : σ ∈ inertiaGroup Γ A) (hl : A l = 1) :
    cyclotomicChar Ω l σ = 1 :=
  ext (hσ.cyclotomicChar_eq l hl)

variable {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω']
  [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'}

variable [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

open _root_.IntermediateField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.IsCyclotomicExtension

variable (Ω N)

/-! ### Roots of unity and the cyclotomic field -/

/-- For a natural number `N ≠ 0` and the Galois group of `New.Ω` (ℚ̄, an algebraically closed field
of characteristic `0`) over `ℚ`, the character modulo `N` is surjective. -/
lemma cyclotomicCharMod_surjective :
    Surjective (cyclotomicCharMod (Γ := Gal(New.Ω/ℚ)) New.Ω N) := by
  -- The image has as many elements as the index of the kernel, which is the degree `φ(N)` of the
  -- cyclotomic field that the kernel fixes.
  refine range_eq_top.mp (eq_top_of_card_eq _ ?_)
  rw [← index_ker, ← finrank_fixedFieldOf, Rat.finrank N]
  simp

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instBorelSpace𝔸 _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGfForall𝔸f _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceGeneralLinearGroup𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopology𝔸f _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-!
## The prime induced by a p-adic embedding and its extension to finite adeles

Conventions: `New.FinPlace E` is the type of nonzero primes of `𝓞 E`, `New.LocField w` the
completion at `w` with valuation `v`, and `New.Ô E` the ring of integral finite adeles. The field
`F` is a normed field over `ℚ_p` (`New.PadicField F p`) whose norm is ultrametric.
-/

section PadicEmbedding

open _root_.NumberField _root_.Valued _root_.NormedField _root_.Valuation _root_.ComplexConjugate _root_.IntermediateField _root_.Module _root_.IsDenseInducing _root_.NNReal

namespace New

variable {E : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)

/-! ### The prime induced by an embedding -/

/-! ### Extension to the completion and to finite adeles -/

/-- The extension of `σ` sends every finite adele `x` that is integral at all primes to an element
of norm at most one. -/
lemma norm_adeleExtension_le_one {x : 𝔸f E} (hx : x ∈ Ô E) : ‖adeleExtension σ x‖ ≤ 1 :=
  (valuation_comap_placeOfEmbExtension_isEquiv σ).le_one_iff_le_one.mpr
    (mem_Ô.mp hx (placeOfEmb σ))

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
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.KummerCyclicClasses
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {Γ}
  (W : DiscreteModule S Γ) (M : DiscreteModule R Γ) (N : DiscreteModule R' Γ) (b : A →+ B →+ C)

/-! ### Annihilators -/

/-! ### Hom modules and cup products -/

/-- For a finite discrete Γ-module `M`, the discrete Γ-module `Hom(M, Ω^×)` of additive maps to
`New.unitsModule`, on which `g` acts by `(g f)(m) = g f(g⁻¹ m)`. -/
abbrev DiscreteModule.cartierDual [Finite M] : DiscreteModule ℤ Γ :=
  let W : DiscreteModule ℤ Γ := unitsModule Γ
  of (V := M →+ W)
      -- `g` sends `f` to `g ∘ f ∘ g⁻¹`.
      { toFun g :=
          toIntLinearMap
            (AddMonoidHom.mk'
              (fun f : M →+ W ↦ AddMonoidHom.comp (W.ρ g) (AddMonoidHom.comp f (M.ρ g⁻¹)))
              (by simp [ext_iff]))
        map_one' := by simp [ext_iff]
        map_mul' := by simp [ext_iff] } <| by
    -- A map from the finite set `M` is a finite tuple of values, each continuous in `g`.
    refine .congr ?_ fun _ ↦ leftInverse_invFun coe_injective _
    simp [continuous_prod_of_discrete_right]
    fun_prop

variable (b : M →+ N →+ W)
  (e : ∀ (g : Γ) (x : M.V) (y : N.V), b (M.ρ g x) (N.ρ g y) = W.ρ g (b x y))

/-- For a finite discrete Γ-module `M`, the cup product `Z¹(Hom(M, Ω^×)) × Z¹(M) → H²(Ω^×)` of the
evaluation pairing `(f, m) ↦ f m` (`Hom(M, Ω^×)` is `New.DiscreteModule.cartierDual`). -/
abbrev DiscreteModule.evalCup [Finite M] :
    ↥(Z1 M.cartierDual.ρ) →+ ↥(Z1 M.ρ) →+ (unitsModule Γ).H2 :=
  cupProduct (unitsModule Γ) M.cartierDual M (AddMonoidHom.id M.cartierDual.V) (by simp)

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
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.Ainf
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.OFlat end GRHReadable.New.Period.OFlat
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring A_inf, the elements ε, μ, τ, ξ, the kernel of θ and adic completeness

`G_p` is the absolute Galois group of `ℚ_p`, and `O_C` is the ring of integers of `ℂ_p`. Fontaine's
ring `A_inf = W(O^♭)` is built from the tilt `O^♭` of `O_C`, together with Fontaine's map
`θ : A_inf → O_C`, the Frobenius `φ`, and an action of `ℕ × G_p`.

## Main definitions and results

* `New.Period.OFlat`, `New.Period.CFlat`: the tilt O^♭ of O_C and its fraction field;
  `New.Period.Ainf`, `New.Period.WittCFlat`: their rings of Witt vectors; `New.Period.theta`:
  Fontaine's θ : A_inf → O_C.
* `New.Period.epsPow`: a homomorphism s ↦ ε^s from ℚ to O^♭ that untilts to primitive roots of
  unity; `New.Period.tau` = [ε^(1/p)] − 1, `New.Period.mu` = [ε] − 1, `New.Period.xi` with ξ τ = μ.
* `New.Period.FrobGal` = ℕ × G_p acts on O^♭ and A_inf, (n, g) as φⁿ g. Groups acting on O^♭ also
  act on C^♭ and W(C^♭). `New.Period.frobEnd` is φ.
* `New.Period.theta_eq_zero_iff_xi_dvd`: the kernel of `θ` is generated by `ξ`.
* `New.Period.mu_dvd_of_theta_frobEnd`: `μ` divides every element killed by all `θ φ ^ j`.
  `New.Period.tau_dvd_of_theta_frobEnd` gives the same for `τ` when only `j ≥ 1` is assumed.
* `New.Period.Ainf.isAdicComplete_span_pair`: `A_inf` is adically complete for the ideal of any two
  non-units.

Notions from other files:
* `New.actionOfHoms`: The action of a monoid M on a ring B by ring endomorphisms given by a family
  f(m) with f(1) the identity and f(ab) = f(a)∘f(b).
* `New.Variety.tiltMap`: For a ring homomorphism f: R → R', the induced ring homomorphism between
  the inverse limits of R/p and R'/p along x ↦ x^p.
* `New.shiftDiff`: For π in R, the operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in an R-module.
* `New.Variety.IsAbsIntegrallyClosed`: A ring is absolutely integrally closed if every monic
  polynomial of positive degree over it has a root.
* `PreTilt.untilt`: The multiplicative map x ↦ x^♯ from the tilt of a ring R to R.
* `New.ThePrime p`: The class saying that the natural number p is prime.

## Relation to the literature

Known; see `Lib.PadicHodge.PeriodRings.DeRhamPeriods` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Fontaine's ring A_inf from the tilt of O_C, with Frobenius and Galois actions -/

section Ainf

open _root_.MulSemiringAction _root_.GRHReadable.New.Variety _root_.Polynomial _root_.PreTilt _root_.IsOfFinOrder _root_.nonZeroDivisors _root_.WittVector _root_.Perfection _root_.NeZero _root_.Ideal.Quotient _root_.Fact _root_.ZMod _root_.ValuationRing _root_.Cardinal _root_.Complex _root_.IsPrimitiveRoot

variable {p : ℕ} [ThePrime p]

/-! ### The rings -/

/-! ### The elements ε, τ, μ, ξ -/

variable {A R N S : Type*} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R]
  [CharP R p] [CommRing S] {M : Type*} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

/-! ### Frobenius, the Galois action and the ℤ_p-algebra structures -/

open _root_.algebraMap

variable {G : Type*} [Group G] [MulSemiringAction G OFlat] [MulSemiringAction FrobGal S]

instance instSMulDistribClassAinfWittCFlat : SMulDistribClass G Ainf WittCFlat :=
  smulDistribClass_of_tower fun _ : Ainf ↦ ext fun _ ↦ smul_algebraMap_eq_algebraMap_smul ..

end Ainf

/-!
## The kernel of θ on A_inf and divisibility by ξ, μ and τ

The method is successive approximation: a claim is checked modulo `p`, on the constant coefficient
in the valuation ring `O^♭`, and then lifted.
-/

section ThetaKernel

open _root_.WittVector _root_.IsLocalRing _root_.MulSemiringAction _root_.GRHReadable.New.Variety _root_.ZMod _root_.GRHReadable.Set _root_.Set

variable {p : ℕ} [ThePrime p]

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

/-! ### Witt vectors over a perfect ring: lifting from the reduction modulo `p` -/

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period.Witt _root_.Function _root_.RingHom _root_.PadicComplex _root_.Pi _root_.GRHReadable.New.Period.OFlat _root_.NeZero _root_.Fact _root_.SModEq _root_.IsUltrametricDist

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

/-! ### The actions of Frobenius and Galois, units, and generators of the kernel of `θ` -/

variable {c a δ y : Ainf}

open _root_.GRHReadable.New.Period.Ainf _root_.Multiplicative

/-- If `p` does not divide `a` in `A_inf`, then `a` becomes a unit in the Witt vectors `W(C^♭)` of
the fraction field `C^♭` of `O^♭`. -/
lemma isUnit_algebraMap_wittCFlat_of_not_p_dvd (h : ¬↑p ∣ a) :
    IsUnit (algebraMap Ainf WittCFlat a) := by
  -- The constant coefficient `a₀` of `a` is not zero, so it is a unit of the field `C^♭`; and a
  -- Witt vector over a perfect field is a unit when its constant coefficient is.
  have h_ne : constantCoeff a ≠ 0 := mt p_dvd_iff.mpr h
  simp_all [WittCFlat, algebraMap_toAlgebra, isUnit_iff_isUnit_constantCoeff]

/-! ### The elements `ξ`, `μ`, `τ` under `φ`, `θ` and reduction, and the kernel of `θ` -/

variable {t g}

/-! ### Adic separation of `O^♭` and divisibility by `μ` and `τ` -/

lemma OFlat.isHausdorff_and_shiftDiff_surjective (h : ¬IsUnit t) :
    IsHausdorff (span {t}) OFlat ∧ Surjective (shiftDiff OFlat t) :=
  ⟨OFlat.isHausdorff_span_singleton_of_not_isUnit h, OFlat.shiftDiff_surjective_of_not_isUnit h⟩

/-! ### Primes and adic completeness of `A_inf` -/

end ThetaKernel

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.CrystallineRings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The period rings A, B⁺, B and B_dR⁺: θ, Frobenius, domains and contraction

`New.Period.Ainf` is `A_inf`, for the prime `p` supplied by the class `ThePrime p`. In it, `ξ`
(`New.Period.xi`) generates the kernel of Fontaine's `θ`, `μ = [ε] - 1 = ξ τ` with
`τ = [ε^(1/p)] - 1`, where `ε ∈ O^♭` is a compatible system `(1, ζ_p, ζ_{p²}, …)` of `p`-power roots
of unity and `[·]` is the Teichmüller lift, and `φ` is the Frobenius. The map `θ` is defined on `A`,
`B⁺` and `B_dR⁺` (`New.Period.thetaBdR`). The file studies `A` modulo `p` and its divisibility by
powers of `p`. It shows that `θ` has kernel `ξ B⁺` on `B⁺` and that `B_dR⁺` is a discrete valuation
ring. It deduces that `A`, `B⁺` and `B` are domains.

## Main definitions and results

* `New.Period.Amax`: `A`, the `p`-adic completion of `A_inf[X] / (p X - ξ)`, with the existence half
  of its universal property, `New.Period.Amax.exists_lift`.
* `New.Period.BPlus`: `B⁺ = A[1/p]`; `New.Period.Bmax`: `B = B⁺[1/μ]`; `New.Period.BdRPlus`: the
  `ξ`-adic completion `B_dR⁺` of `B⁺`.
* `New.Period.actBmax`: the monoid `New.Period.FrobGal = ℕ × G_p`, with `G_p` the absolute Galois
  group of `ℚ_p`, in which `(n, g)` stands for `φ^n g`, acts on `A`, `B⁺` and `B`. On `B` this needs
  `New.Period.isUnit_smul_of_dvd_mu`, which rests on `New.Period.associated_p_frobEnd_xi`: `φ ξ` is
  `p` times a unit.
* `New.Period.thetaBPlus`: `θ` extends to `A`, with `X ↦ 0`, and to a map from `B⁺` onto `ℂ_[p]`
  (`New.Period.thetaBPlus_surjective`).
* `New.Period.BdRPlus.prime_xi`: `ξ` is prime in `B_dR⁺`, so `B_dR⁺` is a discrete valuation ring
  with uniformiser `ξ`.
* `New.Period.exists_Ainf_eq_of_contraction`: let `V ⊆ B⁺` (`New.Period.BPlus`) lie in the image
  `New.Period.amaxImage` of the period ring `A`, and let every `v ∈ V` satisfy `ξ ^ n v = u φ(w)`
  for some `w ∈ V`, with `u ∈ A_inf` fixed and `φ` the Frobenius. Then `p ^ (n + 1) V` lies in the
  image of `A_inf`: each application of `φ` improves an approximation by `A_inf` by one power of
  `p`.

Notions from other files:
* `New.Period.Ainf`: the ring `A_inf` of `p`-typical Witt vectors over the tilt `O^♭` of the ring of
  integers of `ℂ_p`.
* `New.Period.xi`: the element `ξ = ∑_{i < p} [ε^{1/p}]^i` of `A_inf`, so that `ξ τ = μ`.
* `New.Period.theta`: Fontaine's ring homomorphism `θ` from `A_inf` onto the ring `New.OC p` of
  integers of `ℂ_p`, sending the Teichmüller lift `[x]` to `x^♯`.

## Relation to the literature

Known; see `Lib.PadicHodge.PeriodRings.DeRhamPeriods` for sources.
-/

noncomputable section

section PeriodRings

namespace New.Period

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Polynomial _root_.AdjoinRoot _root_.nonZeroDivisors _root_.GRHReadable.New.Adic _root_.Localization _root_.IsScalarTower _root_.algebraMap

/-! ### The rings -/

/-! ### The ring `B_dR⁺` -/

open _root_.GRHReadable.New.Period.Amax _root_.IsLocalization _root_.Localization.Away _root_.IsLocalization.Away _root_.Function _root_.MulSemiringAction

/-! ### The action of Frobenius and of the Galois group -/

/-! ### The map `θ` -/

end New.Period

end PeriodRings

/-!
## Structure of A: reduction modulo p and divisibility by powers of p

* `New.Period.Amax.exists_reduction_mod_p`: modulo `p` the ring A is the polynomial ring over
  `A_inf / (p, ξ)`.
* `New.Period.Amax.mem_span_pow_of_p_pow_dvd`: divisibility by `p ^ m` in A, of an element of
  `A_inf`, means membership in `(p, ξ) ^ m`.
-/

/-!
## The kernel of θ on B⁺ and B_dR⁺; B_dR⁺ is a discrete valuation ring

* `New.Period.thetaBPlus_eq_zero_iff`, `New.Period.thetaBdR_eq_zero_iff`: on `B⁺` and on
  `B_dR⁺` the kernel of `θ` is generated by `ξ`.
* `New.Period.BdRPlus.isUnit_iff`: the units of `B_dR⁺` are the `x` with `θ x ≠ 0`.
* `New.Period.BdRPlus.prime_xi`: `ξ` is prime in `B_dR⁺`, which is a discrete valuation ring;
  `A`, `B⁺` and `B` are domains.
-/

section BdRPlus

namespace New.Period

open _root_.algebraMap _root_.GRHReadable.New.Adic _root_.GRHReadable.Ideal _root_.Ideal _root_.Polynomial _root_.IsLocalization.Away _root_.IsScalarTower _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.GRHReadable.New.Period.Amax _root_.Function _root_.GRHReadable.New.Period.BPlus

variable {p : ℕ} {R : Type*} [ThePrime p]
  {y : BPlus} [CommRing R] [Algebra R BPlus] {x : BdRPlus} {a : Ainf}

/-! ### The ring `B⁺` -/

/-! ### `A_inf ∩ y B⁺ = y A_inf`: reduction modulo `(y, p ^ n)` extends to `Amax` -/

/-! ### Approximation by `A_inf` and the kernel of `θ` on `B⁺` -/

open _root_.GRHReadable.New.Period.BdRPlus

/-! ### `B_dR⁺` is a discrete valuation ring; the period rings are domains -/

attribute [local simp ←] _root_.GRHReadable.New.Period.thetaBPlus_eq_zero_iff
attribute [local simp ←] _root_.GRHReadable.New.Period.thetaBdR_eq_zero_iff
/-- Let `Λ` be a ring that is complete for a maximal ideal `I = (p)`, and let the period ring `A`
be a `Λ`-algebra. Then `A` has an `I`-adic topological basis over `Λ` (`New.Lift.AdicBasis`):
vectors whose finite combinations are dense, with coordinate forms. -/
lemma Amax.nonempty_adicBasis (Λ : Type) [CommRing Λ] [Algebra Λ Amax] {I : Ideal Λ}
    (hI_span : I = span {(p : Λ)}) [I.IsMaximal] [IsAdicComplete I Λ] :
    Nonempty (Lift.AdicBasis I Amax) := by
  -- `Lift.exists_adicBasis` for the generators `0, p` of `I` (in this order) and no given vectors;
  -- its hypotheses then only ask that `p` is regular on `Amax`
  have hI : I = span {0, (p : Λ)} := hI_span.trans span_insert_zero.symm
  have h_regular : ∀ a b : Amax, (p : Λ) • a = (0 : Λ) • b → ∃ c : Amax, a = (0 : Λ) • c := by
    simp [NeZero.ne, smul_def]
  exact (Lift.exists_adicBasis hI h_regular ∅ (by simp) (by simp)).nonempty

end New.Period

end BdRPlus

/-! ## The contraction lemma -/

section Contraction

open _root_.algebraMap _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period.Amax _root_.IsScalarTower _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra

/-- Divisibility by `ξ ^ n` in `B⁺` of an element `a` of `A_inf` descends to `A_inf`, since in both
rings the multiples of `ξ` are the kernel of `θ`. -/
lemma New.Period.xi_pow_dvd_of_algebraMap_BPlus_dvd {p : ℕ} [ThePrime p] {a : Ainf} {n : ℕ}
    (h_dvd : (xi : BPlus) ^ n ∣ a) : xi ^ n ∣ a := by
  have hξ_reg : (xi : BPlus) ∈ nonZeroDivisors BPlus := by simpa using Ainf.prime_xi.ne_zero
  have h_one (b : Ainf) (hb : (xi : BPlus) ∣ b) : xi ∣ b := by
    rw [← thetaBPlus_eq_zero_iff, thetaBPlus_ainf] at hb
    exact theta_eq_zero_iff_xi_dvd.mp (by simpa using hb)
  exact pow_dvd_of_map (map_mul (algebraMap Ainf BPlus) xi) hξ_reg h_one h_dvd

/-- Contraction: let `B⁺ = A[1/p]`, where `A` is the period ring `Amax`, and let `V ⊆ B⁺` lie in
`amaxImage`, the image of `A` in `B⁺`. Let `u` be in `A_inf`, and suppose every `v` in `V` satisfies
`ξ ^ n • v = u • φ w` for some `w` in `V`. Here `ξ = ∑_{i<p} [ε^{1/p}]^i ∈ A_inf`, and `φ`
(`frobEnd`) is the Frobenius of `B⁺` given by the generator of `ℕ` in its `ℕ × G_p` action. Then for
every `v` in `V`, `p ^ (n + 1) * v` is the image in `B⁺` of an element of `A_inf`. -/
lemma New.Period.exists_Ainf_eq_of_contraction {p : ℕ} [ThePrime p] (V : Set BPlus) (n : ℕ)
    (u : Ainf) (hV : ∀ v ∈ V, v ∈ amaxImage)
    (h_phi : ∀ v ∈ V, ∃ w ∈ V, xi ^ n • v = u • frobEnd w) (v : BPlus) (hv : v ∈ V) :
    ∃ a : Ainf, ↑a = p ^ n.succ * v := by
  -- By induction on `k`, `p ^ (n + 1) * v` is congruent modulo `τ ^ (n + 1) * p ^ k * Amax` to some
  -- `a k ∈ A_inf`. The `a k` converge `(p, ξ)`-adically, and the limit is `p ^ (n + 1) * v`.
  -- Here `y v ∈ Amax` is a preimage of `v ∈ V`.
  have h_preimage : ∀ v ∈ V, ∃ y : Amax, (y : BPlus) = v := hV
  choose! y hy using h_preimage
  have h_approx (k : ℕ) :
      ∃ (a : Ainf) (z : Amax), a = p ^ n.succ * y v - tau ^ n.succ * z * p ^ k := by
    induction k generalizing v with
    | zero =>
      simpa [eq_sub_iff_add_eq, eq_comm] using
        (y v).exists_p_pow_mul_eq_add exists_tau_dvd_xi_sub_p_mul n.succ
    | succ k ih =>
      obtain ⟨w, hw, hvw⟩ : ∃ w ∈ V, xi ^ n • v = u • frobEnd w := h_phi v hv
      obtain ⟨c, z, hc⟩ := ih w hw
      -- Apply `φ` to `hc` and map to `B⁺`; here `φ τ = μ = ξ τ`.
      have h_frob : ((frobEnd c : Ainf) : BPlus) =
          p ^ n.succ * frobEnd w - (xi * tau) ^ n.succ * (frobEnd z : Amax) * p ^ k := by
        have h_w : algebraMap Amax BPlus (frobEnd (y w)) = frobEnd w :=
          (frobEnd_algebraMap (y w)).symm.trans (congrArg frobEnd (hy w hw))
        simpa [h_w, ← xi_mul_tau, ← IsScalarTower.algebraMap_apply, -p_mul_X] using
          congrArg (fun x : Amax ↦ algebraMap Amax BPlus (frobEnd x)) hc
      -- Multiply by `u`. On the first term `u φ w = ξ ^ n v`. On the second, one of the `n + 1`
      -- factors `ξ = p X` gains a power of `p`.
      have h_uw : (u : BPlus) * frobEnd w = xi ^ n * v := by simpa [smul_def] using hvw.symm
      have h_pX : (xi : BPlus) = p * (xiDivP : Amax) := by
        simp [IsScalarTower.algebraMap_apply Ainf Amax BPlus]
      let z' : Amax := u * xiDivP * frobEnd z
      have h_mul : ((u * frobEnd c : Ainf) : BPlus) =
          xi ^ n * (p ^ n.succ * y v - tau ^ n.succ * z' * p ^ (k + 1) : Amax) :=
        calc ((u * frobEnd c : Ainf) : BPlus)
            = p ^ n.succ * (u * frobEnd w) -
                xi ^ n * xi * tau ^ n.succ * u * (frobEnd z : Amax) * p ^ k := by
              rw [algebraMap.coe_mul, h_frob, mul_pow, pow_succ (xi : BPlus)]
              ring
          _ = xi ^ n * (p ^ n.succ * v -
                tau ^ n.succ * (u * (xiDivP : Amax) * (frobEnd z : Amax)) * p ^ (k + 1)) := by
              rw [h_uw, h_pX]
              ring
          _ = _ := by simp [z', hy v hv, ← IsScalarTower.algebraMap_apply]
      -- So `u φ c = ξ ^ n d` with `d` in `A_inf`; cancel `ξ ^ n`.
      obtain ⟨d, hd⟩ : xi ^ n ∣ u * frobEnd c := xi_pow_dvd_of_algebraMap_BPlus_dvd ⟨_, h_mul⟩
      have hξ_ne : (xi : BPlus) ^ n ≠ 0 := pow_ne_zero n (by simpa using Ainf.prime_xi.ne_zero)
      rw [hd, algebraMap.coe_mul, algebraMap.coe_pow, mul_right_inj' hξ_ne] at h_mul
      exact ⟨d, z', injective_Amax_BPlus h_mul⟩
  choose a z ha using h_approx
  -- For `k ≤ l`, `p ^ k` divides `a k - a l` in `Amax`, which puts it in `(p, ξ) ^ k`.
  have h_cauchy {k l : ℕ} (hk : k ≤ l) : a k - a l ∈ span {↑p, xi} ^ k := by
    have h_dvd : (p : Amax) ^ k ∣ ((a k - a l : Ainf) : Amax) := by
      simp [ha, dvd_sub, (pow_dvd_pow _ hk).trans]
    exact mem_span_pow_of_p_pow_dvd h_dvd
  -- `A_inf` is `(p, ξ)`-adically complete, so the sequence `a` has a limit `b`.
  have h_smod {k l : ℕ} (hk : k ≤ l) :
      a k ≡ a l [SMOD (span {↑p, xi} ^ k • ⊤ : Submodule Ainf Ainf)] :=
    SModEq.sub_mem.mpr ((mul_top _).ge (h_cauchy hk))
  obtain ⟨b, hb⟩ : ∃ b : Ainf, ∀ k : ℕ, a k - b ∈ span {↑p, xi} ^ k := by
    simpa [SModEq.sub_mem] using IsPrecomplete.prec' a h_smod
  -- `Amax` is `p`-adically separated, and `(p, ξ) ^ k` maps into `p ^ k * Amax`.
  have h_lim : p ^ n.succ * y v = b := by
    refine eq_of_forall_pow_dvd_sub (p : Amax) fun k ↦ ?_
    have h_dvd : (p : Amax) ^ k ∣ ((a k - b : Ainf) : Amax) := p_pow_dvd_of_mem_pow (hb k)
    simpa [ha, sub_right_comm, dvd_sub_left] using h_dvd
  refine ⟨b, ?_⟩
  simpa [hy v hv, ← IsScalarTower.algebraMap_apply] using
    congrArg (algebraMap Amax BPlus) h_lim.symm

end Contraction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline and potentially crystalline representations and admissibility

This file concerns a representation `ρ` of a group `Γ` on an `R`-module `T`. The group `Γ` carries a
homomorphism `j` (the field `toGp` of `New.Period.OverGp`) with open image in the Galois group
`New.Gp p` of `ℚ_[p]`. Tensor products are over `ℤ_[p]` and the period ring is `New.Period.Bmax`;
the class `ThePrime p` makes `p` a prime (it supplies the `Fact p.Prime` needed by `OverGp`).

"Near `1`" means along the filter `New.Period.nearOne`, which takes the place of passing to a finite
extension. Let `B` be a `ℤ_[p]`-algebra with an action of `New.Gp p`. The diagonal action
`New.Period.tensorAction` of `g` on `B ⊗ T` is `j(g) ⊗ ρ(g)`. For a filter `F` on `Γ`,
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by the diagonal action for
`F`-almost all `g`. `New.Period.IsAdmissible ρ F` says that for `B = Bmax` this set spans `B ⊗ T`
over `B`.

## Main definitions and results

* `New.Period.IsCrystalline`, `New.Period.IsPotentiallyCrystalline`: the vectors of `Bmax ⊗ T` fixed
  by `Γ`, or fixed near `1` (`New.Period.Dpcris`), span `Bmax ⊗ T`.
* `New.Period.crysCocycles`: the functions `Γ → T` that become coboundaries in `Bmax ⊗ T`.
* `New.Period.hodgeTateMaps`, `New.Period.HasJumps`: Hodge–Tate maps `T → ℂ_[p]` of weight `u` along
  `γ : R → ℂ_[p]`, and the multiset of weights counted with the dimensions of these spaces.
* `New.Period.IsWeilPair`, `New.Period.linearFrob`, `New.Period.IsKilledBy`: the action of `φ ^ m s`
  on `Dpcris`, extended linearly, and the polynomials over `R` that annihilate it.
* `New.Period.IsAdmissible.tate_twist`, `New.Period.isAdmissible_of_cyclotomicGp_zpow`: twists by
  powers of the cyclotomic character, through the unit of `New.Period.exists_tate_twist_unit`.
* `New.Period.equivFun_tensorAction`: in the coordinates given by a finite basis `e` of `T`, the
  diagonal action is `New.Period.coordAction`.

Notions from other files:
* `New.Period.Bmax`: the period ring B⁺[1/μ] (Colmez's B_max), used here in place of B_cris.
* `New.Period.FrobGal`: the monoid ℕ × `Gp p`; on the period rings with a Frobenius `φ`, the pair
  `(n, g)` acts as `φ ^ n ∘ g`.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.BlochKato` and
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Crystalline representations, Hodge–Tate weights and linear Frobenius -/

section Defs

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

attribute [instance] GroupOverGp.group GroupOverGp.overGp

export OverGp (toGp)

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (u : ℤ)

/-! ### Periods and crystalline cocycles -/

/-! ### Weil pairs and potentially crystalline representations -/

/-- The p-adic cyclotomic character of `Γ`: the cyclotomic character of `Gp p` composed with `j`. -/
abbrev χ : Γ →* ℤ_[p]ˣ := cyclotomicGp.comp 𝒥.toGp

/-- For a homomorphism `r` from `Γ` to `GL n R`, the representation on `n → R` in which `g` acts
by multiplying column vectors by `r g`. -/
abbrev matrixRep {n : Type _} [Fintype n] [DecidableEq n] (r : Γ →* GL n R) :
    Representation R Γ (n → R) :=
  actionRep R (n → R) ((Units.coeHom (Matrix n n R)).comp r)

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

/-!
## The filter near 1, fixed fields and embeddings of Q̄_p in ℂ_p

* `New.Period.flat_padicInt_of_algebra_padic`: a `ℚ_p`-algebra is flat over `ℤ_p`.
* `New.Period.nearOne_eq_nhds_one`: if `toGp` is an open embedding, the filter near `1` on `Γ` is
  the filter of neighbourhoods of `1`.
* `New.Period.localFieldOf`: the subfield of Q̄_p fixed by the image of `toGp`.
-/

section NearOne

open _root_.Module _root_.Filter _root_.Topology _root_.nonZeroDivisors _root_.AlgHom

variable {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [𝒥 : OverGp Γ p]

/-- Every `ℤ_p`-algebra map from `Q̄_p` to `ℂ_p` is an element of the Galois group `Gp p` followed
by the inclusion. -/
lemma exists_gp_eq_algHom (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ s : Gp p, ∀ x : PadicAlgCl p, γ x = s x := by
  -- `γ` is `ℚ_[p]`-linear, so it restricts to an automorphism of the normal extension
  -- `PadicAlgCl p` of `ℚ_[p]`.
  let γ' : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := γ.extendScalarsOfIsLocalization ℚ_[p] ℤ_[p]⁰
  refine ⟨γ'.restrictNormal' (PadicAlgCl p), fun x ↦ ?_⟩
  -- The restriction followed by the inclusion into `ℂ_[p]` is `γ'`, which agrees with `γ`.
  simp [γ', restrictNormal', PadicComplex.coe_eq, AlgHom.restrictNormal_commutes]

end NearOne

end New.Period

/-!
## An order instance, and base change of bilinear pairings

The ideals of `O^♭` are linearly ordered, and a `ℤ_p`-bilinear pairing extends to `A ⊗ T`
compatibly with maps `ψ ⊗ f`.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.LinearMap

variable {p : ℕ} [ThePrime p] {T T' T'' A A' : Type} [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup T'] [Module ℤ_[p] T'] [AddCommGroup T''] [Module ℤ_[p] T''] [CommRing A]
  [CommRing A'] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A']
  (b : T →ₗ[ℤ_[p]] T' →ₗ[ℤ_[p]] T'')

/-- Let `ψ : A → A'` be `ℤ_p`-linear and multiplicative (`hψ_mul`), and let the endomorphisms `f`,
`f'`, `f''` of `T`, `T'`, `T''` be compatible with `b`: `b (f t) (f' t') = f'' (b t t')`. Then the
extended pairings satisfy the same identity for the maps `ψ ⊗ f`, `ψ ⊗ f'` and `ψ ⊗ f''`. -/
lemma baseChangePairing_map_of_map_mul {ψ : A →ₗ[ℤ_[p]] A'} {f : T →ₗ[ℤ_[p]] T}
    {f' : T' →ₗ[ℤ_[p]] T'} {f'' : T'' →ₗ[ℤ_[p]] T''}
    (h_equiv : ∀ (t : T) (t' : T'), b (f t) (f' t') = f'' (b t t'))
    (hψ_mul : ∀ a a' : A, ψ (a * a') = ψ a * ψ a') (x : A ⊗[ℤ_[p]] T) (y : A ⊗[ℤ_[p]] T') :
    baseChangePairing b (map ψ f x) (map ψ f' y) = map ψ f'' (baseChangePairing b x y) := by
  -- Both sides are additive in `x` and in `y`; on pure tensors this is `h_equiv` and `hψ_mul`.
  induction x with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul a t =>
    induction y with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | _ => simp [baseChangePairing, smul_tmul', h_equiv, hψ_mul]

/-- `New.Lift.baseChangePairing_map_of_map_mul` in the form in which `simp` proves the
multiplicativity `hψ_mul` of `ψ` by default. -/
lemma baseChangePairing_map {ψ : A →ₗ[ℤ_[p]] A'} {f : T →ₗ[ℤ_[p]] T} {f' : T' →ₗ[ℤ_[p]] T'}
    {f'' : T'' →ₗ[ℤ_[p]] T''} (h_equiv : ∀ (t : T) (t' : T'), b (f t) (f' t') = f'' (b t t'))
    (x : A ⊗[ℤ_[p]] T) (y : A ⊗[ℤ_[p]] T')
    (hψ_mul : ∀ a a' : A, ψ (a * a') = ψ a * ψ a' := by simp) :
    baseChangePairing b (map ψ f x) (map ψ f' y) = map ψ f'' (baseChangePairing b x y) :=
  baseChangePairing_map_of_map_mul b h_equiv hψ_mul x y

end New.Lift

namespace New.Period

/-!
## Admissibility: equivariant maps, finer filters, pull-back, Tate twists

* `New.Period.periodTensorMap`, `New.Period.tensorAction_periodTensorMap`: the map `b ⊗ x ↦ b ⊗ f x`
  and the diagonal actions.
* `New.Period.fixedPeriods.periodTensorMap_mem`,
  `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods`: transfer along equivariant maps.
* `New.Period.IsAdmissible.mono`, `New.Period.IsAdmissible.tate_twist`,
  `New.Period.IsPotentiallyCrystalline.comp`: finer filters, Tate twists and pull-back.
-/

section Admissible

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Module _root_.Function _root_.GRHReadable.Set _root_.Set _root_.Multiplicative _root_.TensorProduct.AlgebraTensorModule

variable {p : ℕ} [ThePrime p]
  {Γ R T R' T' : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [CommRing R'] [AddCommGroup T'] [Module R' T']
  [Algebra ℤ_[p] R'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [𝒥 : OverGp Γ p]
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {F F' : Filter Γ}
  {B B' M : Type*} [CommRing B] [Algebra ℤ_[p] B] [Monoid M] [MulSemiringAction M B]
  [SMulCommClass M ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] [MulSemiringAction M B']
  [SMulCommClass M ℤ_[p] B'] [Algebra B B'] [IsScalarTower ℤ_[p] B B'] [SMulDistribClass M B B']
  {f : T →ₗ[ℤ_[p]] T'} {Γ' : Type*} [Group Γ'] (φ : Γ' →* Γ) (m n : M) (g k : End R T)

variable (ρ) in
/-- A representation over `R`, read as a representation over `ℤ_[p]`. -/
noncomputable abbrev overZp : Representation ℤ_[p] Γ T := actionRep ℤ_[p] T ρ

variable (B B' f) in
/-- The `B`-linear map `B ⊗ T → B' ⊗ T'`, `b ⊗ x ↦ b ⊗ f x`, along the algebra map `B → B'`. -/
noncomputable def periodTensorMap : B ⊗[ℤ_[p]] T →ₗ[B] B' ⊗[ℤ_[p]] T' :=
  AlgebraTensorModule.map (Algebra.linearMap B B') f

lemma baseChange_eq_periodTensorMap : f.baseChange B = periodTensorMap B B f := rfl

/-! ### The semilinear maps `tensorAction` -/

/-! ### Criteria for admissibility and its stability -/

/-- The prime `p` as a unit of `Bmax`: the image of `p`, which is a unit of `B⁺`. -/
noncomputable def Bmax.pUnit : Bmaxˣ := (BPlus.isUnit_p.map (algebraMap BPlus Bmax)).unit

lemma Bmax.coe_pUnit : (Bmax.pUnit : Bmax) = p := by simp [Bmax.pUnit]

/-! ### Pull-back and the filter of elements near 1 -/

end Admissible

/-!
## The action on B ⊗ T in the coordinates of a basis of T

* `New.Period.coordAction`: apply `toGp g` to each coordinate, then multiply by the matrix of `ρ g`.
-/

section PeriodCoordinates

open _root_.Algebra _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap

variable {p : ℕ} [ThePrime p]
  {Γ ι B R T : Type _} [Group Γ] [Fintype ι] [DecidableEq ι] [OverGp Γ p] [CommRing B]
  [Algebra ℤ_[p] B] [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] [CommRing R]
  [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
  (ρ : Representation R Γ T) (e : Basis ι ℤ_[p] T)

/-- The monoid homomorphism sending `g` in `Γ` to the matrix over `ℤ_[p]` of `ρ g` in a finite
`ℤ_[p]`-basis `e` of `T`. -/
noncomputable def repMatrix : Γ →* Matrix ι ι ℤ_[p] :=
  (toMatrixAlgEquiv e).toMonoidHom.comp (overZp ρ)

/-- The action on `B ⊗ T` in coordinates. `g` acts on a vector `y : ι → B` by applying `toGp g` to
each coordinate. It then multiplies by the matrix `New.Period.repMatrix ρ e g`, read over `B`. -/
noncomputable def coordAction : Representation ℤ_[p] Γ (ι → B) where
  toFun g := ((repMatrix ρ e g).map (algebraMap ℤ_[p] B)).mulVecLin ∘ₗ
    actionRep ℤ_[p] (ι → B) toGp g
  map_one' := by aesop
  -- `Gp p` fixes the entries of `repMatrix ρ e g`, which come from `ℤ_[p]`
  map_mul' := by simp [LinearMap.ext_iff, mul_smul, mulVec_eq_sum, Finset.smul_sum]

end PeriodCoordinates

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The complex conjugate of the idele with component `x` at `v` and `1` elsewhere is the idele
with the conjugate of `x` at the conjugate place `star v` and `1` elsewhere. -/
lemma star_locIdele {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] {v : FinPlace E}
    (x : (LocField v)ˣ) :
    star (locIdele v x) = locIdele (star v) (x.map (conjLoc rfl).toMonoidHom) :=
  Units.ext (by simp [locIdele, star_singleAdele])

end New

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

section

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} (h : IsPlaceOver A w)

/-- The union of all inertia groups in the Galois group of Ω over K at places of Ω above the
places in S. -/
def inertiaAbove (S : Set (FinPlace K)) : Set Gal(Ω/K) :=
  {g : Gal(Ω/K) | ∃ v ∈ S, ∃ A : ClosurePlace, IsPlaceOver A v ∧ g ∈ inertiaGroup Gal(Ω/K) A}

end

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsRightAdjointOverPointFunctorPullbackOver _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.IsAbsIntegrallyClosed end GRHReadable.New.Variety.IsAbsIntegrallyClosed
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

section TestCohomology

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor

namespace New.Variety

variable (A : Type*) [CommRing A] (Λ : Ab.{0})

/-! ### Test rings -/

/-! ### Spaces and their cohomology -/

variable {X Y : PointFunctor} (u : X ⟶ Y) {R : CommRingCat} (s : X ⟶ reprBy R) (I : Set R)
  {B : CommRingCat} (φ : R ⟶ B)

/-- For u: X → Y and each degree n, the pull-back homomorphism Hⁿ(Y, Λ) → Hⁿ(X, Λ) on
cohomology computed on test rings. -/
abbrev TestCohomology.map :
    (n : ℕ) →
    H (freeAb.obj (testIncl ⋙ Y)) (locConstCoeff Λ) n →+
      H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n :=
  H.map (locConstCoeff Λ) (freeAb.map (mapOnTests u))

/-- The map u: X → Y of functors on rings induces isomorphisms Hⁱ(Y, Λ) → Hⁱ(X, Λ) in each degree i,
for cohomology computed on test rings with locally constant coefficients. -/
abbrev IsTestCohomEquiv : Prop := IsCohomEquiv (locConstCoeff Λ) (freeAb.map (mapOnTests u))

/-- The image of u: X → Y, restricted to test rings, is cohomologically dense in Y for the
coefficient functor of locally constant functions Spec A → Λ. -/
abbrev HasCohomDenseImage : Prop := IsCohomDense (locConstCoeff Λ) (range (mapOnTests u))

/-! ### Spaces over a ring -/

end New.Variety

end TestCohomology
namespace New.Variety

/-!
## Stability of test rings; local rings as valuation rings

Stability properties of test rings, the rings on which points and cohomology are evaluated.

* `New.Variety.isTest_of_preValuationRing`: an absolutely integrally closed domain in which of any
  two elements one divides the other is a test ring.
* `New.Variety.IsTest.pi`, `New.Variety.IsTest.localization`, `New.Variety.IsTest.quotient`:
  products, localisations and quotients by radical ideals of test rings are test rings.
* `New.Variety.IsTest.exists_valuationSubring_atPrime`: the local rings of a test ring are valuation
  rings of algebraically closed fields.
-/

section TestRings

open _root_.IsLocalRing _root_.ValuationRing _root_.IsLocalization _root_.GRHReadable.New.Variety.IsAbsIntegrallyClosed _root_.LocallyConstant _root_.Ideal.Quotient

universe u

variable {A : Type u}
  {B : Type*} [CommRing A] [CommRing B]
  {M : Submonoid A} {f : A →+* B} (K : Type*) [Field K] [IsAlgClosed K]

/-- A valuation subring of an algebraically closed field is an absolutely integrally closed local
domain. -/
instance instIsAbsIntegrallyClosedLocalSubtypeMemValuationSubring (V : ValuationSubring K) : IsAbsIntegrallyClosedLocal V := {of_isIntegrallyClosedIn K with}

/-! ### Products, localisations and quotients of test rings -/

end TestRings

/-!
## Functoriality of cohomology and induction by dimension shifting

For a comparison `c = (φ, β)` (`New.Variety.Comparison`), `c.pull α` restricts along the functor
`φ`, pushes by `β` and pulls by `α`.

* `New.Variety.Comparison.map_pull_eq_pull_map`, `New.Variety.Comparison.pull_push`,
  `New.Variety.Comparison.pull_trans`: comparisons commute with pull-back and push-forward, and they
  compose.
-/

end New.Variety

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
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.FilteredLimits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Continuity of cohomology along filtered limits, via test rings and relatively affine maps

The cohomology of a set-valued functor `Y` on rings is Hⁿ(Y) = Extⁿ(ℤ[Y], F). Here ℤ[Y] is the free
abelian group functor, and h_A = Hom(A, −) is the functor represented by `A`. The question is when
Hⁿ turns a cofiltered limit of functors into a filtered colimit of groups. Cohomology is computed on
test rings, with coefficients the locally constant functions to an abelian group Λ. Test rings have
no higher cohomology, and their cohomology commutes with filtered colimits. Relatively affine maps
are maps whose pull-backs to representable functors are representable.

## Main definitions and results

* `New.Variety.ContinuousUpTo`: for a cone `c` over a cofiltered diagram `D` of set-valued functors,
  the maps colim_j Hⁿ(D j) → Hⁿ(c.pt) satisfy the first `r` conditions of
  `New.Variety.BijectiveUpTo`.
* `New.Variety.ContinuousUpTo.of_cech`: the property descends along covers, by
  `New.Variety.cech_descent_step`.
* `New.Variety.continuousUpTo_locConstCoeff`: the cohomology of test rings, with locally constant
  coefficients, commutes with filtered colimits.
* `New.Variety.Envelope.exists_natTrans_isTest_and_factors`: a functorial map θ : A → E(A) to a test
  ring through which, for A in a given family, every map to a test ring factors.
* `New.Variety.IsCohomContinuous`: continuity over X, for coefficients Λ. On a filtered inverse
  system of functors affine over X, the cohomology of the limit is the colimit of the cohomologies.
  `New.Variety.IsCohomContinuous.of_isRelAffine` passes it to functors affine over X.
* `New.Variety.IsCohomContinuous.of_hasCohomDenseImage`: continuity holds over Y if a representable
  functor h_T maps to Y by a map that is affine and has dense image.

Notions from other files:
* `New.Variety.IsTest`: A is a test ring: reduced, absolutely integrally closed, and any a, b admit
  an idempotent e with a ∣ eb and b ∣ (1 − e)a. `New.Variety.TestRing` is their category.
* `New.Variety.IsCover`: p: E → Y is a cover for F: the inclusion of the image of p in Y induces
  bijections on Ext^n(Z[−],F) for all n.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.
* `New.Variety.BijectiveUpTo`: for maps f_n : A_n → B_n, the first r of the conditions f₀
  injective, f₀ surjective, f₁ injective, f₁ surjective, and so on.

## Relation to the literature

Known result: Descent of torsion étale cohomology along v-covers, with excision, transfer and
limits. Here cohomology is defined as Ext of presheaves on test rings. The local rings of a test
ring are valuation rings of algebraically closed fields. Descent, excision, transfer and limits are
proved from this definition, while equality with étale cohomology is neither proved nor used.
Source: Scholze, Berkovich Motives, arXiv 2412.03382 (2024), Thm 4.1 and Lemmas 4.7, 4.8 (descent
and limits from finitary functors on test rings); Bhatt, Mathew, The arc-topology, Duke Math. J. 170
(2021), Prop 5.2, Thm 5.4; Stacks project, Tag 09YQ; Scholze, Étale cohomology of diamonds,
7.15-7.16.

See also `Lib.Cohomology.ProperBaseChange.Theorem`.
-/

noncomputable section

namespace New.Variety

/-!
## The colimit condition for cohomology along cofiltered systems

* `New.Variety.IsFilteredColimit`: a cocone of abelian groups is a filtered colimit, stated on
  elements; by `New.Variety.isFilteredColimit_iff_bijective` this holds exactly when the map from
  the colimit to the vertex is bijective.
* `New.Variety.ContinuousUpTo` and `New.Variety.ContinuousUpTo.of_cech`: continuity of
  cohomology up to a level, and its descent along covers.
-/

section FilteredColimits

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.AddCommGrpCat _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.Limits.colimit _root_.CategoryTheory.Arrow _root_.CategoryTheory.MorphismProperty.Arrow _root_.GRHReadable.New.Variety.LongExactSeq _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison

variable {C : Type 1} [Category C] {F : AbFunctor C}
  {J : Type} [SmallCategory.{0} J] [IsFiltered J] {D : Jᵒᵖ ⥤ C ⥤ Type 1} {T : Type*} [Category* T]

attribute [local instance] preservesSmallestFilteredColimits_of_preservesFilteredColimits

/-- Cover lemma for continuity. Let `a` be a cone over a cofiltered system `A` of maps `E j ⟶ Y j`
of set-valued functors, each a cover for the coefficients `F` (`hp`), whose vertex `E ⟶ Y` is a
cover too (`hq`). If `New.Variety.ContinuousUpTo` holds at level `r` for the sources `E j`
(`leftFunc`) and at level `r - 1` for each of their fibre powers over the `Y j` (`cechFunctor m`),
then it holds at level `r` for the targets `Y j` (`rightFunc`). For a cone over a system `X j`,
level `r` means that the maps colim_j Extⁿ(ℤ[X j], F) → Extⁿ(ℤ[vertex], F) meet the first `r`
conditions: injective in degree 0, surjective in degree 0, injective in degree 1, and so on. -/
lemma ContinuousUpTo.of_cech {A : Jᵒᵖ ⥤ Arrow (C ⥤ Type 1)} (a : Cone A)
    (hp : ∀ j : Jᵒᵖ, IsCover F (A j).hom) (hq : IsCover F a.pt.hom) {r : ℕ}
    (h_src : ContinuousUpTo F (leftFunc.mapCone a) r)
    (h_cech : ∀ m : ℕ, ContinuousUpTo F ((cechFunctor m).mapCone a) (r - 1)) :
    ContinuousUpTo F (rightFunc.mapCone a) r := by
  -- A functor N from arrows of sets to groups, read on a map p : E ⟶ Y pointwise, gives a
  -- functor N(p) on C; `(k n).obj ⟨N⟩` is p ↦ Extⁿ(N(p), F). With p_j the maps of the system and
  -- p the vertex, both N ↦ colim_j Extⁿ(N(p_j), F) and N ↦ Extⁿ(N(p), F) are δ-functors, so
  -- `cech_descent_step` applies to the canonical map `η` between them, for the universal arrow
  -- `leftToRight` (which read on p is p itself).
  let k (n : ℕ) : (Arrow (Type 1) ⥤ Ab.{1})ᵒᵖ ⥤ (Arrow (C ⥤ Type 1))ᵒᵖ ⥤ Ab.{2} :=
    (toArrowFunctor ⋙ whiskeringLeft C (Arrow (Type 1)) Ab.{1}).flip.op ⋙ cohomologyFunctor F n
  -- `G X` is the colimit of `X` over the system, and `η` maps it to the value at the vertex
  let G : ((Arrow (C ⥤ Type 1))ᵒᵖ ⥤ Ab.{2}) ⥤ Ab.{2} :=
    (whiskeringLeft J (Arrow (C ⥤ Type 1))ᵒᵖ Ab.{2}).obj A.rightOp ⋙ colim
  let η : G ⟶ (evaluation (Arrow (C ⥤ Type 1))ᵒᵖ Ab.{2}).obj ⟨a.pt⟩ :=
    { app X := desc _ (X.mapCocone (coconeRightOpOfCone a))
      naturality := by simp [G, colimit.hom_ext_iff] }
  -- filtered colimits of groups are exact
  have G_exact {X Y W : (Arrow (C ⥤ Type 1))ᵒᵖ ⥤ Ab.{2}} {f : X ⟶ Y} {g : Y ⟶ W}
      (hfg : ∀ t : (Arrow (C ⥤ Type 1))ᵒᵖ, Exact (f.app t) (g.app t)) :
      Exact (G.map f) (G.map g) := by
    obtain ⟨h_comp, h_exact⟩ := exact_of_app hfg
    exact exact_of_shortComplex_exact (h_exact.map G)
  -- the maps `φ N n` : colim_j Extⁿ(N(p_j), F) → Extⁿ(N(p), F) respect long exact sequences, so
  -- the four lemma gives the hypothesis of `cech_descent_step`
  let φ (N : Arrow (Type 1) ⥤ Ab.{1}) (n : ℕ) :
      G.obj ((k n).obj ⟨N⟩) → ((k n).obj ⟨N⟩).obj ⟨a.pt⟩ :=
    ⇑(η.app ((k n).obj ⟨N⟩))
  have step {S : ShortComplex (Arrow (Type 1) ⥤ Ab.{1})} {r : ℕ} (hS : S.ShortExact) :
      BijectiveUpTo (φ S.X₂) r → BijectiveUpTo (φ S.X₁) (r - 1) → BijectiveUpTo (φ S.X₃) r := by
    -- the long exact sequence of S read on the map t
    let L (t : Arrow (C ⥤ Type 1)) : LongExactSeq :=
      contravariant
        (hS.map_of_exact ((whiskeringLeft C (Arrow (Type 1)) Ab.{1}).obj (toArrowFunctor.obj t))) F
    -- Its connecting maps are natural in t: a map of arrows gives a morphism of long exact
    -- sequences (`pull_hom_contravariant`, for the identity comparison), which commutes with δ.
    -- The source and target of `ofHom` are given explicitly: inferred, they make the kernel check
    -- much heavier.
    let δ (n : ℕ) : (k n).obj ⟨S.X₁⟩ ⟶ (k (n + 1)).obj ⟨S.X₃⟩ :=
      { app t := ofHom (X := (L t.unop).C n) (Y := (L t.unop).A (n + 1)) ((L t.unop).δ n)
        naturality _ _ f := by
          have h_ladder :=
            pull_hom_contravariant (hS.map_of_exact _) (hS.map_of_exact _) (.id F)
              (S.mapNatTrans
                ((whiskeringLeft C (Arrow (Type 1)) Ab.{1}).map (toArrowFunctor.map f.unop)))
          ext x
          -- the square of the ladder at the connecting maps; `id_pull` reads `pull` for the
          -- identity comparison as `H.map`
          have h_square := h_ladder.comm_delta n x
          rw [id_pull, id_pull] at h_square
          exact h_square.symm }
    -- the colimit of the sequences `L (A.obj j)` is again a long exact sequence
    let colimL : LongExactSeq :=
      { A n := G.obj ((k n).obj ⟨S.X₃⟩)
        B n := G.obj ((k n).obj ⟨S.X₂⟩)
        C n := G.obj ((k n).obj ⟨S.X₁⟩)
        f n := (G.map ((k n).map S.g.op)).hom
        g n := (G.map ((k n).map S.f.op)).hom
        δ n := (G.map (δ n)).hom
        -- a filtered colimit of monomorphisms is a monomorphism
        injective_f := (AddCommGrpCat.mono_iff_injective _).mp <| (monomorphisms _).colimMap _
          fun j ↦ ConcreteCategory.mono_of_injective _ (L _).injective_f
        exact_f_g n := G_exact fun t ↦ (L t.unop).exact_f_g n
        exact_g_delta n := G_exact fun t ↦ (L t.unop).exact_g_delta n
        exact_delta_f n := G_exact fun t ↦ (L t.unop).exact_delta_f n }
    -- four lemma: `η` gives a morphism from it to the sequence at the vertex, by naturality
    apply Hom.four_lemma (L := colimL) (L' := L a.pt)
    exact
      { comm_f n x := η.naturality_apply ((k n).map S.g.op) x
        comm_g n x := η.naturality_apply ((k n).map S.f.op) x
        comm_delta n x := η.naturality_apply (δ n) x }
  -- Čech descent: `step`, level `r` for ℤ[E] and level `r - 1` for the fibre powers give level
  -- `r` for ℤ[image], that is, the claim for the images of the covers
  have h_image : BijectiveUpTo (φ ((Subfunctor.range leftToRight).toFunctor ⋙ free)) r :=
    cech_descent_step _ (f := φ) ⟨step⟩ h_src h_cech
  -- the inclusion of the image is bijective on cohomology, at each j (`hp`), hence in the
  -- colimit, and at the vertex (`hq`)
  let incl (n : ℕ) : (k n).obj ⟨rightFunc ⋙ free⟩ ⟶
      (k n).obj ⟨(Subfunctor.range leftToRight).toFunctor ⋙ free⟩ :=
    (k n).map (whiskerRight (Subfunctor.range leftToRight).ι free).op
  have h_colim (n : ℕ) : Bijective (G.map (incl n)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp <| (isomorphisms _).colimMap _
      fun j ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (hp _ n)
  exact (BijectiveUpTo.congr h_colim hq fun n x ↦ (η.naturality_apply (incl n) x).symm).mpr h_image

end FilteredColimits

/-!
## Acyclicity of test rings and filtered colimits of test rings

* `New.Variety.isFilteredColimit_locConstSpec`: locally constant functions on the spectrum commute
  with filtered colimits of rings.
* `New.Variety.IsAcyclicOver.of_bijective`: `q : T ⟶ testIncl ⋙ reprBy B` is acyclic over `B` if `B`
  is a test ring and `q` is bijective on points.
* `New.Variety.IsTest.filtered_colimit`: a filtered colimit of test rings is a test ring.
-/

section AcyclicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.colimit _root_.CategoryTheory.Limits.Concrete _root_.Function _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.LocallyConstant _root_.PrimeSpectrum _root_.GRHReadable.New.Variety.Comparison _root_.ULift _root_.CategoryTheory.ULift _root_.CategoryTheory.IsFiltered _root_.CategoryTheory.Limits.IsFiltered

variable {Λ : Ab} {J : Type _}
  {B B' : CommRingCat} {T T' : TestRing ⥤ Type 1} (q : T ⟶ testIncl ⋙ reprBy B)
  {q' : T' ⟶ testIncl ⋙ reprBy B'} [SmallCategory J] [IsFiltered J] {L : J ⥤ CommRingCat}

/-- For q: T → h_B on test rings, the map from locally constant functions Spec B → Λ to
Hⁿ(T, Λ): pull-back along q for n = 0, zero for n > 0. -/
noncomputable def locConstClass : ∀ n : ℕ, locConstSpec Λ B →+ H (freeAb T) (locConstCoeff Λ) n
  | 0 => (AddMonoidHom.mk' (mk₀ (X := freeAb T) (Y := locConstCoeff Λ)) mk₀_add).comp
      ((homOfValue ⟨testIncl, 𝟙 (testIncl ⋙ liftCoeff (locConstSpec Λ))⟩ q).comp
        (AddMonoidHom.mk' up (by tauto)))
  | _ => 0

/-- Property of q: T → h_B on tests: pull-back of locally constant functions Spec B → Λ is a
bijection onto H⁰(T, Λ), and Hⁿ(T, Λ) = 0 for n > 0 (there `locConstClass` is zero and onto). -/
def IsAcyclicOver (Λ : Ab) : Prop :=
  Function.Injective (locConstClass (Λ := Λ) q 0) ∧ ∀ n : ℕ, Surjective (locConstClass (Λ := Λ) q n)

variable {q}

/-- Naturality of `New.Variety.locConstClass`. Let `q : T ⟶ h_B`, `q' : T' ⟶ h_B'` and `e : T' ⟶ T`.
If `f` on `Spec B` and `f'` on `Spec B'` have the same pull-back at every point `x` of `T'` (along
`q (e x)` and `q' x`), then `e` pulls the class of `f` back to the class of `f'`. -/
lemma map_locConstClass {e : T' ⟶ T} {f : (locConstSpec Λ).obj B} {f' : (locConstSpec Λ).obj B'}
    (h_eq : ∀ (c : TestRing) (x : T'.obj c),
      (locConstSpec Λ).map (q c (e c x)).down f = (locConstSpec Λ).map (q' c x).down f') :
    ∀ n : ℕ,
      H.map (locConstCoeff Λ) (freeAb.map e) n (locConstClass q n f) = locConstClass q' n f' := by
  rintro (_ | n)
  · -- in degree `0` both sides are classes of morphisms; compare these on generators, by `h_eq`
    refine (mk₀_comp_mk₀ ..).trans (congrArg _ (freeAb.hom_ext fun c x ↦ ?_))
    -- `erw`: both sides are `ULift.up` of the sides of `h_eq c x` only after `homOfValue` and
    -- `freeAb.map` are unfolded on generators, which no rewriting lemma states
    erw [up_inj]
    tauto
  · exact map_zero _

/-- If B is a test ring and q : T → h_B is bijective on points in every test ring, then H⁰(T, Λ)
is, via q, the group of locally constant functions Spec B → Λ, and Hⁿ(T, Λ) = 0 for n > 0. -/
lemma IsAcyclicOver.of_bijective (hB : IsTest B) (hq : ∀ {C : TestRing}, Bijective (q C)) :
    IsAcyclicOver q Λ := by
  -- On test rings `h_B` is represented by `B` itself, so the comparison with `H(h_B)` is bijective.
  let cmp := of testIncl (𝟙 (testIncl ⋙ liftCoeff (locConstSpec Λ)))
  have h_repr : cmp.IsBijective (freeAbMap (𝟙 (testIncl ⋙ reprBy B))) :=
    isBijective_of_repr _ (pointMap_id_bijective_of_fullyFaithful testIncl ⟨B, hB⟩) bijective_id
  -- precompose with `q`, which is bijective on points
  have h_cmp : cmp.IsBijective (freeAbMap q) :=
    h_repr.precomp_of_bijective q (Category.comp_id _) fun C ↦ hq (C := C)
  -- For a representable functor this says: sections over `B` give `H⁰`, and higher groups vanish.
  obtain ⟨h_sec, h_van⟩ := isBijective_reprBy_iff.mp h_cmp
  have h_zero : Bijective (locConstClass (Λ := Λ) q 0) :=
    (mk₀_bijective ..).comp (h_sec.comp up_bijective)
  refine ⟨h_zero.injective, fun n ↦ ?_⟩
  cases n with
  | zero => exact h_zero.surjective
  | succ n => exact fun x ↦ ⟨0, (h_van n).elim _ x⟩ -- the target group is trivial

/-- Let `L` be a filtered diagram of test rings A_j, and A its colimit as a ring (a test ring by
`New.Variety.IsTest.filtered_colimit`). Then the Λ-cohomology Hⁿ(h_A) on test rings is the colimit
of the Hⁿ(h_{A_j}), for every n: `New.Variety.ContinuousUpTo` holds at every level `r` for the
cone of the functors h_{A_j} restricted to test rings. -/
lemma continuousUpTo_locConstCoeff (hL : ∀ j : J, IsTest (L j)) :
    ∀ r : ℕ, ContinuousUpTo (locConstCoeff Λ)
      ((reprFunctor ⋙ onTests).mapCone (colimit.cocone L).op) r := by
  -- All `L.obj j` and their colimit are test rings, so `locConstClass` identifies `H⁰` with the
  -- locally constant functions, naturally in the ring, and the higher groups vanish.
  have class_nat {A B : CommRingCat} (φ : A ⟶ B) (x : (locConstSpec Λ).obj A) :
      H.map (locConstCoeff Λ) (freeAb.map (mapOnTests (reprMap φ))) 0 (locConstClass (𝟙 _) 0 x) =
        locConstClass (𝟙 _) 0 ((locConstSpec Λ).map φ x) :=
    map_locConstClass (q := 𝟙 _) (q' := 𝟙 _) (by tauto) 0
  have h_acyclic {A : CommRingCat} (hA : IsTest A) : IsAcyclicOver (𝟙 (testIncl ⋙ reprBy A)) Λ :=
    .of_bijective hA bijective_id
  have h_acyclic_colim := h_acyclic (IsTest.filtered_colimit hL)
  refine allBijective_iff_forall_bijectiveUpTo.mp fun n ↦ isFilteredColimit_iff_bijective.mp ?_
  rcases n with _ | n
  · -- Transport the claim along `locConstClass` to the continuity of locally constant functions.
    have h_locConst : IsFilteredColimit ((locConstSpec Λ).mapCocone (colimit.cocone L)) :=
      isFilteredColimit_locConstSpec (colimit_exists_rep L) fun i x ↦ by
        simpa using ((isColimit L).eq_iff' x 0).mp
    -- `+instances` lets simp rewrite inside instance arguments.
    simpa +instances [IsFilteredColimit, ((h_acyclic (hL _)).right _).forall,
      ((h_acyclic (hL _)).right _).exists, (h_acyclic_colim.right _).forall,
      h_acyclic_colim.left.eq_iff, map_eq_zero_iff _ h_acyclic_colim.left,
      map_eq_zero_iff _ (h_acyclic (hL _)).left, class_nat] using h_locConst
  · -- In positive degree `locConstClass` is zero and onto, so every group vanishes.
    have h_later (j : J) : ∃ i : J, Nonempty (j ⟶ i) := ⟨j, ⟨𝟙 j⟩⟩
    simp +instances [IsFilteredColimit, ((h_acyclic (hL _)).right _).forall,
      ((h_acyclic (hL _)).right _).exists, (h_acyclic_colim.right _).forall, locConstClass.eq_2,
      nonempty, h_later]

end AcyclicTests

end New.Variety

/-!
## A functorial test-ring envelope

There are too many test rings to take the product of all of them, so the maps from a given ring to
test rings are cut down to a small family.

* `New.Variety.Envelope.IsSolution`, `New.Variety.Envelope.IsSolutionClosed`: a list of equations,
  and the injective ring maps whose image holds a solution of each solvable equation with
  coefficients in the image.
* `New.Variety.Envelope.exists_isSolutionClosed`: every map B → V factors through such a subring of
  V, which is a quotient of one polynomial ring over B (its variables
  `New.Variety.Envelope.SolutionName` name solutions).
* `New.Variety.Envelope.IsSolutionClosed.isTest`: such a subring of a test ring is a test ring.
-/

section TestEnvelope

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.MvPolynomial _root_.Ideal.Quotient

variable (B : Type _) {W V J : Type} [CommRing B] [CommRing W] [CommRing V] (g : W →+* V)

namespace New.Variety.Envelope

variable {B g}

/-- For any family of commutative rings R o there are an endofunctor E of commutative rings and a
natural map θ : A → E(A) such that (a) every E(A) is a test ring, and (b) every ring map φ from
some R o to a test ring factors through θ at R o (the source of φ is written as the identity functor
applied to R o, which is R o). -/
lemma exists_natTrans_isTest_and_factors (R : J → CommRingCat) :
    ∃ E : CommRingCat ⥤ CommRingCat, ∃ θ : 𝟭 CommRingCat ⟶ E,
      -- (a)
      (∀ A : CommRingCat, IsTest (E A)) ∧
      -- (b)
      ∀ (o : J) (A : TestRing) (φ : (𝟭 CommRingCat).obj (R o) ⟶ A.obj),
        ∃ ψ : E (R o) ⟶ A.obj, θ (R o) ≫ ψ = φ := by
  -- `E S` is the product, over all maps from `S` to the test rings of a fixed small family, of
  -- these rings. The family consists of the quotients of `MvPolynomial (SolutionName (R o)) (R o)`
  -- that are test rings; by `exists_isSolutionClosed` every map from `R o` to a test ring factors
  -- through one of them.
  let Fam : Type := {q : Σ o : J, Ideal (MvPolynomial (SolutionName (R o)) (R o)) //
    IsTest (MvPolynomial (SolutionName (R q.fst)) (R q.fst) ⧸ q.snd)}
  let Q (q : Fam) : Type := MvPolynomial (SolutionName (R q.val.fst)) (R q.val.fst) ⧸ q.val.snd
  -- the maps from `S` to the rings of the family, and the projection to the factor of one of them
  let Idx (S : CommRingCat) : Type := Σ q : Fam, S ⟶ of (Q q)
  let proj {S : CommRingCat} (x : Idx S) : ((y : Idx S) → Q y.fst) →+* Q x.fst :=
    Pi.evalRingHom (fun y : Idx S ↦ Q y.fst) x
  let E : CommRingCat ⥤ CommRingCat :=
    { obj S := of ((x : Idx S) → Q x.fst)
      map f := ofHom (.pi fun x ↦ proj ⟨x.fst, f ≫ x.snd⟩) }
  let θ : 𝟭 CommRingCat ⟶ E := { app S := ofHom (.pi fun x : Idx S ↦ x.snd.hom) }
  refine ⟨E, θ, fun S ↦ .pi fun x : Idx S ↦ x.fst.property, fun o A φ ↦ ?_⟩
  obtain ⟨g, hg_comp, hg_closed⟩ := exists_isSolutionClosed φ.hom
  -- the quotient by the kernel of `g` is a test ring of the family; project to it, embed in `A`
  let q : Fam := ⟨⟨o, RingHom.ker g⟩, hg_closed.isTest A.property⟩
  exact ⟨ofHom (g.kerLift.comp (proj ⟨q, ofHom (algebraMap (R o) (Q q))⟩)), hom_ext hg_comp⟩

end New.Variety.Envelope

end TestEnvelope

/-!
## Relatively affine maps, zero loci and unit loci

Relative representability for functors from rings to sets (`New.Variety.PointFunctor`):
`New.Variety.IsRelAffine p` says that the pull-back of `p` along each point `reprBy A ⟶ Y` is
representable. This is the analogue of an affine morphism.

* It is stable under pull-back and composition (`New.Variety.IsRelAffine.baseChange`,
  `New.Variety.IsRelAffine.comp`).
* `New.Variety.unitPoints_le_range_reprMap`: for a localisation `L` of `R` at `M`, the unit locus of
  `M` lies in the image of `reprBy L`.
* `New.Variety.isRelAffine_zeroPoints`: the inclusion of a zero locus is relatively representable.
-/

/-!
## Continuity of cohomology from an affine atlas

* `New.Variety.IsCohomContinuous.isFilteredColimit_antitoneFamily`,
  `New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`: the two forms used later, for a
  decreasing family of subfunctors and for base change to the finitely generated subalgebras of an
  algebra.
-/

section ContinuityAtlas

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.IsLimit _root_.CategoryTheory.Limits.colimit _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.essImage _root_.CategoryTheory.Over _root_.CategoryTheory.Comma _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Subalgebra _root_.Algebra _root_.CategoryTheory.Algebra _root_.CategoryTheory.CostructuredArrow.CreatesConnected _root_.Types _root_.CategoryTheory.Types _root_.CategoryTheory.Limits.Types _root_.CategoryTheory.Limits.Types.FilteredColimit _root_.Preorder

namespace New.Variety

variable {X Y W : PointFunctor} (s : X ⟶ Y)

/-- Pull-back on cohomology (`New.Variety.TestCohomology.map`) is contravariantly functorial:
pulling back along `u ≫ s` is pulling back along `s`, then along `u`. Here x lies in Hⁿ(Y,
Λ) = Extⁿ(ℤ[Y restricted along the inclusion `testIncl` of test rings], `locConstCoeff Λ`). -/
lemma TestCohomology.map_comp (u : W ⟶ X) (s : X ⟶ Y) {Λ : Ab} {n : ℕ}
    (x : H (freeAb.obj (testIncl ⋙ Y)) (locConstCoeff Λ) n) :
    map Λ (u ≫ s) n x = map Λ u n (map Λ s n x) := by
  simp [H.map]

set_option backward.isDefEq.respectTransparency false

/-! ### Continuity and its first consequences -/

/-- Continuity over X: for every filtered inverse system of functors relatively representable
(affine) over X, the cohomology on test rings with locally constant Λ-valued coefficients of the
limit is the colimit of the cohomologies. -/
def IsCohomContinuous (Λ : Ab) (X : PointFunctor) : Prop :=
  ∀ ⦃J : Type⦄ [SmallCategory J] [IsFiltered J] ⦃D : Jᵒᵖ ⥤ Over X⦄ ⦃c : Cone D⦄,
    IsLimit ((Over.forget X).mapCone c) →
    (∀ j : Jᵒᵖ, IsRelAffine (D j).hom) →
    ∀ r : ℕ, ContinuousUpTo (locConstCoeff Λ) ((Over.forget X ⋙ onTests).mapCone c) r

variable {Λ : Ab} {R : CommRingCat} {S : CommRingCat} (s : X ⟶ reprBy R) {T : CommRingCat}
  {α : Type*} [Preorder α] {V : α → Subfunctor Y} (hV : Antitone V)

/-- For a decreasing family V of subfunctors of Y, the direct system a ↦ H^n(V_a, Λ) with
restriction maps, computed on test rings with locally constant Λ-valued coefficients. -/
noncomputable abbrev TestCohomology.antitoneFamily (Λ : Ab) (n : ℕ) : α ⥤ AddCommGrpCat :=
  CategoryTheory.Functor.mk (fun a ↦ Opposite.op (V a).toFunctor)
    (fun g ↦ (homOfLe (hV g.le)).op) ⋙ onTests.op ⋙ cohomologyFunctor (locConstCoeff Λ) n ⟨freeAb⟩

/-- Let V be a decreasing family of subfunctors of Y, indexed by a preorder, whose inclusions are
relatively representable, and let cohomology be continuous over Y. If D is a filtered diagram of
indices with a cocone m such that V at the vertex of m contains the intersection of the V(D j),
then Hⁿ(V(m.pt), Λ) is the colimit of the Hⁿ(V(D j), Λ). -/
lemma IsCohomContinuous.isFilteredColimit_antitoneFamily (hV : Antitone V) {J : Type}
    [SmallCategory J] [IsFiltered J] {D : J ⥤ α} (h : IsCohomContinuous Λ Y)
    (h_rep : ∀ j : α, IsRelAffine (V j).ι) {m : Cocone D}
    (h_inter : ∀ {A : CommRingCat} {x : Y.obj A}, (∀ j : J, x ∈ V (D j) A) → x ∈ V m.pt A) {n : ℕ} :
    IsFilteredColimit ((TestCohomology.antitoneFamily hV Λ n).mapCocone m) := by
  -- `V m.pt` is the intersection of the `V (D.obj j)`, so it is the limit of this inverse system
  -- of relatively representable functors over `Y`; apply continuity over `Y`.
  let F : αᵒᵖ ⥤ Subfunctor Y := .mk (fun a ↦ V a.unop) fun g ↦ (hV (leOfHom g.unop)).hom
  let c : Cone (D.op ⋙ F) := F.mapCone m.op
  have h_glb : IsGLB (Set.range (D.op ⋙ F).obj) c.pt := ⟨conePt_mem_lowerBounds _ c,
    fun U hU A x hx ↦ h_inter fun j ↦ hU (Set.mem_range_self (Opposite.op j)) A hx⟩
  -- pass from subfunctors of `Y` to objects over `Y`, then forget the map to `Y`
  let G : Subfunctor Y ⥤ Over Y := (equivalenceMonoOver Y).functor ⋙ MonoOver.forget Y
  have h_lim : IsLimit ((Over.forget Y).mapCone (G.mapCone c)) :=
    isLimitOfPreserves _ (isLimitOfPreserves G (isLimitOfIsGLB _ c h_glb))
  exact isFilteredColimit_iff_bijective.mpr
    (allBijective_iff_forall_bijectiveUpTo.mpr (h h_lim fun j ↦ h_rep (D.obj j.unop)) n)

end New.Variety

end ContinuityAtlas

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Completion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-! ### Reduction modulo a scalar and the adic step -/

/-- If every `Φ A` is `m`-torsion-free and `q` is a reduction modulo `m` at every `A`, then
`0 → Φ → Φ → F → 0` is short exact (after the universe lift of `Ab`), the first map being
multiplication by `m`. -/
lemma modShortExact_of_isSMulRegular_of_isReductionMod {F : C ⥤ Ab}
    {q : Φ ⋙ forget₂ (ModuleCat S) Ab ⟶ F} {m : ℕ} (h_regular : ∀ A : C, IsSMulRegular (Φ.obj A) m)
    (h_reduction : ∀ A : C, IsReductionMod m (q.app A : Φ.obj A → F.obj A)) :
    ModShortExact (m : S) (whiskerRight q AddCommGrpCat.uliftFunctor) := by
  -- Read multiplication by the natural number `m` as the action of the scalar `(m : S)`.
  obtain ⟨h_inj, h_surj, h_exact⟩ : (∀ A : C, Injective fun x : Φ.obj A ↦ (m : S) • x) ∧
      (∀ A : C, Surjective (q.app A : Φ.obj A → F.obj A)) ∧
      ∀ A : C, Exact (fun x : Φ.obj A ↦ (m : S) • x) (q.app A : Φ.obj A → F.obj A) := by
    simpa [IsSMulRegular, IsReductionMod, forall_and, ← Nat.cast_smul_eq_nsmul S] using
      And.intro h_regular h_reduction
  -- Short exact objectwise, hence as functors to `Ab`; the universe lift is an exact functor.
  obtain ⟨w, h_short⟩ :=
    shortExact_of_app (α := whiskerRight ((m : S) • 𝟙 Φ) (forget₂ (ModuleCat S) Ab)) (g := q)
      h_inj h_exact h_surj
  exact ⟨_,
    h_short.map_of_exact ((whiskeringRight C Ab AddCommGrpCat).obj AddCommGrpCat.uliftFunctor)⟩

/-- `modShortExact_of_isSMulRegular_of_isReductionMod` with both conditions in one hypothesis. -/
lemma modShortExact_of_isReductionMod {F : C ⥤ Ab} {q : Φ ⋙ forget₂ (ModuleCat S) Ab ⟶ F} {m : ℕ}
    (h : ∀ A : C,
      IsSMulRegular (Φ.obj A) m ∧ IsReductionMod m (q.app A : Φ.obj A → F.obj A)) :
    ModShortExact (m : S) (whiskerRight q AddCommGrpCat.uliftFunctor) :=
  modShortExact_of_isSMulRegular_of_isReductionMod (fun A ↦ (h A).left) fun A ↦ (h A).right

/-! ### p-adic completion of algebras and modules -/

open _root_.AdicCompletion _root_.GRHReadable.New.Adic _root_.Submodule.Quotient _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHReadable.New.Variety.Comparison _root_.LinearEquiv

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.EllAdicCohomology
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.map_map_structureMap _root_.GRHReadable.New.Variety.structureMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.LocallyConstant _root_.WittVector _root_.Function _root_.AddCommGrpCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Pi _root_.CategoryTheory.Pi

variable {ℓ : ℕ} [ThePrime ℓ] {n : ℕ} (R : CommRingCat)
  (Ω : Type) [CommRing Ω] [Algebra R Ω]
  (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

/-! ### Definitions -/

/-- The coefficient `ℤ_ℓ`: a test ring `A` goes to the Witt vectors of the ring of locally constant
functions `Spec A → 𝔽_ℓ`. -/
abbrev ellAdicCoeff : AbFunctor TestRing :=
  moduleCoeff (asModules ((testIncl ⋙ locConstAlg) ⋙ wittFunctor ℤ_[ℓ]))

/-- Pull-back along `α : M ⟶ N` on `ℚ_ℓ ⊗ Ext^n(-, ℤ_ℓ)`, as an additive function of `α`. -/
def ellAdicPull (n : ℕ) {M N : AbFunctor TestRing} :
    (M ⟶ N) →+ ℚ_[ℓ] ⊗[ℤ_[ℓ]] H N ellAdicCoeff n →ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] H M ellAdicCoeff n :=
  AddMonoidHom.mk' (fun α : M ⟶ N ↦ (H.mapₗ ℤ_[ℓ] ellAdicCoeff α n).baseChange ℚ_[ℓ])
    (by aesop (add simp [H.mapₗ, H.map, Abelian.Ext.mk₀_add, tmul_add]))

/-- Pulling back along `β` and then along `α` is pulling back along `α ≫ β`. -/
lemma ellAdicPull.comp {M N K : AbFunctor TestRing} (α : M ⟶ N) (β : N ⟶ K)
    (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]] H K ellAdicCoeff n) :
    ellAdicPull (ℓ := ℓ) n α (ellAdicPull n β x) = ellAdicPull n (α ≫ β) x := by
  induction x with
  | tmul r y => simp [ellAdicPull, H.mapₗ, H.map_comp]
  | add x y hx hy => simp [hx, hy]

/-- Geometric `ℓ`-adic cohomology in degree `n`: `X ↦ ℚ_ℓ ⊗ H^n(X ×_R Ω, ℤ_ℓ)`. -/
def ellAdicCohom (n : ℕ) : (Over (Spec R))ᵒᵖ ⥤ ModuleCat ℚ_[ℓ] :=
  (geomPoints R Ω).op ⋙
    { obj X := ModuleCat.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H (freeAb.obj (testIncl ⋙ X.unop)) ellAdicCoeff n)
      map u := ModuleCat.ofHom (ellAdicPull n (freeAb.map (mapOnTests u.unop)))
      map_id := by aesop_cat (add simp [ellAdicPull, H.mapₗ])
      map_comp := by aesop_cat (add simp [ellAdicPull.comp]) }

/-! ### Comparison with finite coefficients -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.ProperFunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Variety.ResiduePlace end GRHReadable.New.Variety.ResiduePlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local-to-global principle, density criteria and proper functors for cohomology on test rings

This file studies the cohomology `Hⁿ(Y) = Extⁿ(ℤ[Y], F)` of set-valued functors `Y` on rings,
computed on test rings, with `F = New.Variety.locConstCoeff Λ` the locally constant `Λ`-valued
functions. Two criteria for density, for affine maps and for finitely many affine subfunctors, are
tested on points in valuation rings of algebraically closed fields.

## Main definitions and results

* `New.Variety.IsTestCohomEquiv.of_connected`: the local-to-global principle. A map
  `u : X ⟶ Y` that induces isomorphisms on cohomology (`New.Variety.IsTestCohomEquiv`) over every
  connected piece of `Y` induces them over `Y`. This needs `X` and `Y` cohomologically continuous
  (`New.Variety.IsCohomContinuous`). The pieces are loci `U a` of a zero-locus family `U` with
  `U (span {e}) ⊔ U (span {1 - e})` dense for every idempotent `e`.
* `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts`: an affine map that is onto on such points
  has dense image.
* `New.Variety.IsCohomDense.of_affine_cover`: `U` is dense if each such point lies in one of
  finitely many affine subfunctors whose points in test rings belong to `U`.
* `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`: a map of proper functors, onto on
  geometric points, has dense image (`New.Variety.IsCohomDense`) for locally constant coefficients
  `New.Variety.locConstCoeff Λ`.
* A density criterion for finitely many maps `P i : Y ⟶ Z` into a proper functor:
  `New.Variety.IsProperOver.isCohomDense_of_coincidences`. It is
  `New.Variety.IsCohomDense.of_affine_cover` for the closed loci on which prescribed pairs of the
  maps agree.
* `New.Variety.ellAdicCohom.transfer`: let `c : W ⟶ Y` be a Galois covering of proper schemes with
  finite group `Δ`. Then the `ℓ`-adic cohomology of `Y` embeds in that of `W` and reaches all
  `Δ`-invariant classes.

Notions from other files:
* `New.Variety.IsRelAffine`: The property of a map X → Y of set-valued functors on rings that its
  pull-back along every point h_A → Y is representable, of the form h_B → h_A.
* `New.Variety.IsCohomDense`: The subfunctor U of Y is dense for F: for every point h_A → Y, the
  inclusion of the preimage of U in h_A is an equivalence for F.
* `New.Variety.reprBy`: The functor h_A = Hom(A,−) represented by the object A.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.IsProperOver`: The functor Z on rings is proper over D: its diagonal is closed, and
  it satisfies a valuative criterion for valuation rings of algebraically closed fields.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.Cohomology.ProperBaseChange.Theorem` for
sources.
-/

/-!
## Zorn's lemma, Mayer–Vietoris and reduction to connected pieces

The local-to-global principle is proved by Zorn's lemma over the ideals of a ring `R` and by
Mayer–Vietoris for subfunctors `U, V ≤ W` of a set-valued functor `Y` with `U ⊔ V` dense in `W`.
Here `U.whisker testIncl` is `U` restricted to test rings, `homOfLe h` is the inclusion map given
by `h : U ≤ W`, and `TestCohomology.map Λ f n` is the pull-back `Hⁿ(W) → Hⁿ(U)` along `f`.
-/

/-!
## Density criteria tested on points in valuation rings

Each local ring of a test ring is a valuation ring of an algebraically closed field
(`New.Variety.IsTest.exists_valuationSubring_atPrime`). This is why it suffices to test the
criteria on points in such valuation rings.
-/

/-!
## Proper functors on rings: base change, dense images, continuity

Formal properties of proper functors on rings. `New.Variety.IsProperOver s`, for `s : Z ⟶ reprBy D`,
says that equality of two points is cut out by an ideal (`diagonal_closed`), and that one point of
`Z` specialises to every geometric point whose structure map lands in a valuation ring, through that
ring (`valuative_cover`).
-/

namespace New.Variety.IsProperOver

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CommRingCat _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Variety.ResiduePlace _root_.Pi _root_.CategoryTheory.Pi _root_.CategoryTheory.Limits _root_.CommRingCat.Limits

variable {Y Z : PointFunctor} {D T : CommRingCat.{0}} {s : Z ⟶ reprBy D} {Λ : Ab.{0}} {c : Y ⟶ Z}

/-- Let `Z` be proper over `D` and `y ∈ Z(T)` a point. The map `reprBy T ⟶ Z` given by `y` is
relatively representable (`IsRelAffine`): its pull-back along every point `reprBy A ⟶ Z` is
representable. -/
lemma isRelAffine_pointMap (h : IsProperOver s) (y : Z.obj T) :
    IsRelAffine (pointMap y : reprBy T ⟶ Z) := by
  -- It suffices that the diagonal of `Z` is relatively representable. It is isomorphic to the
  -- inclusion of its image, which `h.diagonal_closed` cuts out by the vanishing of an ideal.
  have h_image : IsRelAffine (Subfunctor.range (lift (𝟙 Z) (𝟙 Z))).ι := by
    refine isRelAffine_ι_of_forall_map_mem_iff fun x ↦ ?_
    obtain ⟨I, hI⟩ := h.diagonal_closed _ x.1 x.2
    refine ⟨I, ∅, fun C f ↦ (Set.ext_iff.1 Set.range_diag _).trans ?_⟩
    -- membership in the diagonal says that the two components agree
    change Z.map f x.1 = Z.map f x.2 ↔ _
    simpa [SetLike.le_def] using hI C f
  refine .of_diag (F := uliftCoyoneda) (h_image.baseChange
    (v := Subfunctor.toRange (lift (𝟙 Z) (𝟙 Z))) (u := (tensorLeftIsoProd Z).inv.app Z) ?_) _
  exact .of_horiz_isIso ⟨hom_ext _ _ (prod.lift_fst ..).symm (prod.lift_snd ..).symm⟩

/-- Let `V` be the fibre product of `u : Z ⟶ W` and `p : Y ⟶ W`, with projections `q : V ⟶ Z` and
`v : V ⟶ Y`. Let `Z` be proper over `D` (through `s`), `W` proper over `T` (through `b`) and `Y`
proper over `T` (through `p ≫ b`). If `u` is compatible with the structure maps along a ring map
`ψ : T ⟶ D`, then `V` is proper over `D` (through `q ≫ s`). -/
lemma of_isPullback (h : IsProperOver s) {V W : PointFunctor} {b : W ⟶ reprBy T} {v : V ⟶ Y}
    {q : V ⟶ Z} {p : Y ⟶ W} {u : Z ⟶ W} (hW : IsProperOver b) (h_pb : IsPullback q v u p)
    (hY : IsProperOver (p ≫ b)) (ψ : T ⟶ D) (hψ : u ≫ b = s ≫ reprMap ψ) :
    IsProperOver (q ≫ s) := by
  obtain ⟨h_comm, h_glue⟩ := isPullback_iff.mp h_pb
  have h_ext (C : CommRingCat) (x y : V.obj C) :
      x = y ↔ v.app C x = v.app C y ∧ q.app C x = q.app C y :=
    ⟨fun hxy ↦ by simp [hxy], fun hxy ↦ (h_glue C _ _ (h_comm C y)).unique hxy ⟨rfl, rfl⟩⟩
  refine ⟨fun C x y ↦ ?_, ?_⟩
  · -- two points of `V` agree iff their images in `Z` and in `Y` agree: add the two ideals
    obtain ⟨I, hI⟩ := h.diagonal_closed C (q.app C x) (q.app C y)
    obtain ⟨I', hI'⟩ := hY.diagonal_closed C (v.app C x) (v.app C y)
    refine ⟨I' ⊔ I, fun C' f ↦ ?_⟩
    simp only [h_ext, NatTrans.naturality_apply, hI, hI', sup_le_iff]
  -- Let `a ∈ Z(P)`, `c ∈ Y(Q)` be the points through which valuative points factor. The fibre
  -- product of `reprBy P` and `reprBy Q` over `W` is some `reprBy R`, and `a`, `c` glue to a point
  -- `x ∈ V(R)`.
  obtain ⟨P, a, ha⟩ := h.valuative_cover
  obtain ⟨Q, c, hc⟩ := hY.valuative_cover
  obtain ⟨⟨R⟩, ⟨g⟩, hR⟩ := hW.isRelAffine_pointMap (u.app P a) (pointMap (p.app Q c))
  obtain ⟨⟨φ⟩, hR⟩ := uliftCoyoneda.map_surjective.exists.mp hR
  obtain ⟨hR_comm, hR_glue⟩ := isPullback_iff.mp hR
  have h_agree : u.app R (Z.map φ a) = p.app R (Y.map g c) := by
    -- the square `hR` commutes at the identity of `R`; then use naturality of `u` and `p`
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact hR_comm R ⟨𝟙 R⟩
  obtain ⟨x, ⟨hx_snd, hx_fst⟩, -⟩ := h_glue R (Y.map g c) (Z.map φ a) h_agree
  refine ⟨R, x, fun {K} _ _ O z hz ↦ ?_⟩
  -- the images of `z` in `Z` and `Y` have integral structure maps, so they lift to `O`
  obtain ⟨f, hf⟩ := ha O (q.app (of K) z) hz
  have h_base : baseRingMap (p ≫ b) (v.app (of K) z) = ψ ≫ baseRingMap (q ≫ s) z :=
    calc baseRingMap (p ≫ b) (v.app (of K) z)
      _ = baseRingMap (u ≫ b) (q.app (of K) z) := congr(baseRingMap b $(h_comm _ z)).symm
      _ = ψ ≫ baseRingMap (q ≫ s) z := by rw [hψ]; rfl
  obtain ⟨l, hl⟩ := hc O (v.app (of K) z) fun d ↦ by simpa [h_base] using hz (ψ d)
  -- the lifts agree in `W` over the field, hence over `O`, so they come from one map `R ⟶ O`
  have h_generic : W.map (ofHom O.subtype) (W.map f (u.app P a)) =
      W.map (ofHom O.subtype) (W.map l (p.app Q c)) := by
    simpa only [← map_comp_apply, ← NatTrans.naturality_apply, hf, hl] using h_comm _ z
  obtain ⟨⟨k⟩, ⟨⟨⟩, ⟨⟩⟩, -⟩ :=
    hR_glue (of O) ⟨l⟩ ⟨f⟩ (hW.injective_map_valuationSubring O h_generic)
  exact ⟨k, (h_ext _ _ _).2 ⟨by simpa [hx_snd] using hl, by simpa [hx_fst] using hf⟩⟩

/-- The base change of a proper functor along a ring map `φ : D ⟶ T` is proper over `T`. -/
lemma baseChange (h : IsProperOver s) (φ : D ⟶ T) : IsProperOver (fibreProd.snd s (reprMap φ)) := by
  -- `reprBy T` is proper over itself; apply `of_isPullback` to the fibre product.
  exact isProperOver_id_reprBy.of_isPullback isProperOver_id_reprBy isPullback_fibreProd h φ rfl

end New.Variety.IsProperOver

/-! ## Density of subfunctors holding the points that keep the coincidences at a geometric point -/

/-! ## Transfer for Galois coverings -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.SubringSplitting
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable [IsAlgClosed K] in
/-- An absolutely integrally closed subring of `K` is integrally closed in `K`. -/
local instance instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed [a : IsAbsIntegrallyClosed S] : IsIntegrallyClosedIn S K :=
  isIntegrallyClosedIn_iff.mpr ⟨S.subtype_injective, a.mem_range_of_isIntegralElem⟩

end New.Variety

end SubringSplitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.GramCoordinates
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coordinates for the Gram map

Let `J` be a hermitian matrix. The Gram map sends a tuple of vectors, the columns of a complex
matrix `Y`, to the hermitian matrix `T = Yᴴ J Y`. Tuples carry Lebesgue measure `dY`, and hermitian
matrices the product `dT` of the Lebesgue measures of the entries on and above the diagonal.

* `New.joinCols`, `New.joinCol`: joining two groups of columns into one matrix; this preserves
  volume (`New.measurePreserving_joinCols`, `New.measurePreserving_joinCol`).
* `New.hermOfReal`, `New.gramCoords`: real coordinates on hermitian matrices, and the Gram map in
  these coordinates.
* `New.lintegral_eq_skewOfReal_add_hermOfReal`: Lebesgue measure on matrices `Z = S + T / 2` of size
  `n`, with `S` skew-hermitian and `T` hermitian, is `2 ^ (-n) dS dT`.
* `New.exists_measurePreserving_hermBlocks`, `New.exists_measurePreserving_hermCorner`: cutting a
  hermitian matrix into the corresponding blocks preserves volume.

Notions from other files:
* `New.skewOfReal`: the skew-hermitian matrix with given real coordinates, normalised so that
  Lebesgue measure in the coordinates is that of the entries on and above the diagonal.
* `New.skewCoords`: the real-linear left inverse of `New.skewOfReal`, inverse to it on
  skew-hermitian matrices.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.Fintype _root_.ENNReal _root_.Matrix.Norms.L2Operator _root_.Filter _root_.Topology

variable {ι n n₁ n₂ : Type}

/-! ### Columns and transposes -/

theorem toCorner_apply {κ : Type} (v : κ → ℂ) (r : ℝ) :
    toCorner κ (v, r) = (toCol κ ℂ v, toCol Unit ℝ fun _ : Unit ↦ r) := rfl

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schur matrices, the standard basis of ∇, its weights and the highest vector

Polynomials are taken in the entries of an array y with rows (τ, a). Here κ_τ(h) is the number of
columns of height h at the place τ; `New.rankAt n τ` = |n_τ|, and
λ = `New.diagramWeight (rankAt n) κ` has λ(τ, k) = Σ_{k<h<|n_τ|} κ_τ(h). The products
b_i = `New.nablaBasis` of minors of y along standard fillings form a basis of the module
∇ = `New.nablaFamily` of Borel semi-invariants. The Schur matrix S_κ(z) = `New.schur κ z` of a
family of matrices z_τ records the expansion of b'_i(zy); for square z this gives a polynomial
representation of ∏_τ GL(n_τ), which `New.weylRep` twists by integer powers of determinants. For one
place and a one-row shape, S_κ over ℂ is a symmetric power, and, over a topological ring, S_κ(z) is
continuous in z for square z.

## Main definitions and results

* `New.linearIndependent_nablaBasis`, `New.range_nablaCombination`: the b_i form a basis of ∇ over
  every commutative ring.
* `New.sum_schur_smul_nablaBasis`, `New.GL.schur_eq_of_expansion`: row i of S_κ(z) is characterised
  by the expansion of b'_i(zy) in the products b_j(y) ∏_τ det(y_τ)^{d_τ}, with
  d = `New.schurDetExp`.
* `New.schur_map`, `New.schur_mul_left`, `New.schur_mul_right`, `New.schur_apply_eq_prod`: base
  change, multiplicativity, and the product over the places τ.
* `New.schur_diagonal`, `New.weyl_character`: diagonal matrices and Weyl's character formula.
* `New.weylRep κ e` is the matrix representation of `∏ τ, GL (n τ) R` of weight `(κ, e)`: the Schur
  matrix `New.schur κ g` twisted by the powers `det (g τ) ^ e τ`, with integer exponents `e τ`.
* `New.map_nablaBasis_eq_map_weylKernel_mul_weylEval`: fix enumerations e_τ of the rows. Let φ be a
  linear form with φ(b_i) ≠ 0 only if λ(τ, e_τ(a)) ≤ `New.tableauWeight` i τ a for every row (τ, a).
  Then φ(b_i) = φ(k)·b_i(y). Here y is the permutation array of e (`New.permArray`), and k is the
  kernel `New.weylKernel` at y, a substitution (`New.rowSubst`) of the product `New.highestPoly` of
  leading minors, with value k(y) = 1. So on the span of the b_i, φ is determined by its value on k.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.rowSubst`: For matrices z_τ of size n'_τ×n_τ, the algebra homomorphism f ↦ f(zy) sending
  variable y_{(τ,b),i} to Σ_a z_τ(b,a) y_{(τ,a),i}.
* `New.WeylIndexFamily`: The type of families choosing, for each place τ, a filling in the chosen
  standard set with rows n_τ, heights below |n_τ| and multiplicities κ_τ.
* `New.schurDetExp`: The natural number κ_τ(|n_τ|) if |n_τ| < |n'_τ|, and 0 otherwise, as a function
  of the place τ.
* `New.FitsRanks`: For row families n and n', the condition, at every place τ, that |n_τ| ≤ |n'_τ|
  and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|.
* `New.detPow`: The product over places τ of the determinant of the variables in all rows of block τ
  (fixed enumeration) and first |n_τ| columns, raised to e_τ.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.MinorBasis` for sources.
-/

/-!
## The standard basis of ∇ and Schur matrices

Rectangular z_τ, of size n'_τ × n_τ, are allowed under the condition `New.FitsRanks`.
-/

/-! ## Schur representations twisted by determinants -/

/-!
## Weights of the basis, evaluation vectors, the highest basis vector, one-row shapes

Weights of the standard basis b_i = `New.nablaBasis` of the module ∇ = `New.nablaFamily`.

* `New.sum_tableauWeight_le`: the weight of each b_i is dominated by the partition
  λ = `New.diagramWeight`.
* `New.schur_mulVec_weylEval`: the Schur matrix of z carries the vector of values b_j(y)
  (`New.weylEval`) to the vector of values at zy, up to a power of determinants of y.
* `New.map_nablaBasis_eq_map_weylKernel_mul_weylEval`: a linear form that sees only basis vectors of
  highest weight is determined by its value on the kernel `New.weylKernel`.
-/

namespace New

variable {Φ : Type}
  {R : Type} [CommRing R] [Fintype Φ]
  {n : Φ → Type} {n' : Φ → Type _}
  {κ : Φ → ℕ → ℕ} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)]

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.«GL» _root_.Equiv _root_.Fintype

/-- Suppose the sizes fit κ (`New.FitsRanks`) and the determinant exponents `New.schurDetExp` are
all zero. Then the Schur matrix S_κ(z) carries the evaluation vector `New.weylEval` at y to the
evaluation vector at the product array zy. -/
lemma schur_mulVec_weylEval_of_schurDetExp_eq_zero [DecidableEq Φ] (h_fits : FitsRanks n n' κ)
    (h_detExp : schurDetExp n n' κ = 0) (z : (τ : Φ) → Matrix (n' τ) (n τ) R)
    (y : ((τ : Φ) × n τ) × ℕ → R) :
    schur κ z *ᵥ weylEval n κ y =
      weylEval n' κ fun x : ((τ : Φ) × n' τ) × ℕ ↦
        ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2) := by
  simp [← schur_mulVec_weylEval h_fits, h_detExp]

end New

/-! ## Continuity of Schur matrices -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.MeanValueAndTaylor
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Circle means, Taylor series at zero, a power bound, and smooth matrix operations

This file proves mean value facts for circle averages and a halving criterion for upper bounds. It
develops the algebra of Taylor series at 0 of analytic functions and proves an elementary bound of
x^l by a factorial and exponentials. It also gives smoothness rules for matrix operations and
extends analytic germs to globally smooth maps.

The imported notion `New.taylorAtZero f` is the formal power series whose `n`-th coefficient is
`iteratedDeriv n f 0 / n !`, the Taylor series of `f : ℂ → ℂ` at 0.

## Main definitions and results

* `New.taylorAtZero_mul`, `New.taylorAtZero_comp_mul`, `New.eq_of_taylorAtZero_eq`: Taylor series
  at 0 of products and of `z ↦ f (a * z)`; such a series determines an entire function.
* `New.integral_eq_of_circle_mean`: an integral is unchanged when the integrand is replaced by its
  mean over a family of measure preserving maps indexed by the circle `ℝ / ℤ`.
* `New.integral_comp_toCircle_eq_apply_zero`: the mean value property over the unit circle of a
  function holomorphic on the closed unit disc, for the Haar probability measure of `ℝ / ℤ`.
* `New.le_of_halving`: let `c ≥ 0`. A function bounded above is at most `c` if each of its bounds
  can be halved at the points where it exceeds `c`.
* `New.exists_contDiff_eventuallyEq`: a map on a finite-dimensional space that is of class `C^ω`
  at a point agrees near it with a globally smooth map.

## Relation to the literature

The results of this file include the mean value property of holomorphic functions and the fact that
an entire function is determined by its Taylor series at 0.
-/

/-! ## Circle averages, the mean value property and a halving criterion for upper bounds -/

section CircleMean

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Real _root_.AddCircle

/-- Halving criterion: let `f` be a real function bounded above and `c ≥ 0`. If for every upper
bound `M ≥ 0` of `f` each value is at most `M / 2` or at most `c`, then `f ≤ c`. -/
lemma New.le_of_halving {X : Sort*} {f : X → ℝ} {c B : ℝ} (hB : ∀ x : X, f x ≤ B) (hc : 0 ≤ c)
    (h_halve : ∀ M ≥ (0 : ℝ), (∀ x : X, f x ≤ M) → ∀ x : X, f x ≤ M / 2 ∨ f x ≤ c) (x : X) :
    f x ≤ c := by
  -- Let `s` be the supremum of `f`. Halving the bound `|s|` gives `s ≤ max (|s| / 2) c`, which
  -- forces `s ≤ c`: if `s ≤ |s| / 2`, then `s ≤ 0 ≤ c`.
  have h_le_sup : ∀ y : X, f y ≤ iSup f := le_ciSup ⟨B, Set.forall_mem_range.2 hB⟩
  have h_sup : iSup f ≤ max (|iSup f| / 2) c :=
    Real.iSup_le (fun y ↦ le_max_iff.2 <| h_halve |iSup f| (abs_nonneg _)
      (fun z ↦ (h_le_sup z).trans (le_abs_self _)) y) (le_max_of_le_right hc)
  have h_sup_le : iSup f ≤ c := by grind
  exact (h_le_sup x).trans h_sup_le

end CircleMean

/-!
## Algebra of one-variable Taylor series at 0

For functions analytic at 0 the Taylor series `New.taylorAtZero` respects sums, products, powers and
polynomial expressions (`New.taylorAtZero_add`, `New.taylorAtZero_mul`, `New.taylorAtZero_pow`,
`New.taylorAtZero_eval`); by `New.taylorAtZero_comp_mul` the series of z ↦ f (a z) is the series of
f rescaled by a, and `New.eq_of_taylorAtZero_eq` says that the Taylor series at 0 determines an
entire function.
-/

section TaylorSeries

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.AnalyticAt _root_.Complex

attribute [fun_prop] Differentiable.analyticAt

end TaylorSeries

/-! ## A bound of x^l by a factorial and an exponential -/

/-!
## Smoothness of matrix operations and extension of analytic germs

Matrices carry the elementwise sup norm. The exponent `N` is any order of smoothness, finite, `∞`
or analytic (`ω`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IdempotentRadical
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The unipotent radical attached to an idempotent matrix

For an idempotent matrix `ε`, the matrices `1 + ε Y (1 - ε)` form the unipotent radical of the
parabolic subgroup that keeps the image of `ε`. If a polynomial in `g` is a projection onto the
image of `ε`, then every translate of `g` by the radical is conjugate to `g` under the radical
(`semiconjBy_radicalHom_aeval_sub`).
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.Multiplicative

namespace New

variable {n k : Type*} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k}

/-- Let `ε g ε = g ε` and let `x - g` be an upper right block (a matrix `Z` with `ε Z = Z` and
`Z ε = 0`). Then `p(x) - p(g)` is an upper right block for every polynomial `p`. -/
lemma aeval_sub_aeval_mem_upperBlocks {g x : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hx : x - g ∈ upperBlocks ε) (p : k[X]) : aeval x p - aeval g p ∈ upperBlocks ε := by
  -- `x` and `g` induce the same map on the image of `ε`, and the same map on the quotient by it.
  obtain ⟨hx_range, hx_ker⟩ := mem_upperBlocks_iff.mp hx
  -- By `aeval_semiconj`, `a b = c a` gives `a p(b) = p(c) a`; here `a` is `ε` or `1 - ε`.
  have hx_image : ε * (g * ε) = x * ε := by
    linear_combination (norm := noncomm_ring) hg - hx_ker
  have hg_quot : (1 - ε) * g = (1 - ε) * g * (1 - ε) := by
    linear_combination (norm := noncomm_ring) -hg
  have hx_quot : (1 - ε) * x = (1 - ε) * g * (1 - ε) := by
    linear_combination (norm := noncomm_ring) hg_quot - hx_range
  have h_image : aeval x p * ε = aeval g p * ε :=
    (aeval_semiconj hx_image p).symm.trans (aeval_semiconj hg p)
  have h_quot : (1 - ε) * aeval x p = (1 - ε) * aeval g p :=
    (aeval_semiconj hx_quot p).trans (aeval_semiconj hg_quot p).symm
  refine mem_upperBlocks_iff.mpr ⟨?_, by rw [sub_mul, h_image, sub_self]⟩
  linear_combination (norm := noncomm_ring) -h_quot

/-- If `ε p(g) = p(g)` and `p(g) ε = ε` (that is, `ε` is idempotent and `p(g)` is a projection onto
the image of `ε`), then `ε g ε = g ε` (`g` keeps the image of `ε`). -/
lemma mul_mul_eq_mul_of_aeval {g : Matrix n n k} {p : k[X]} (h_range : ε * aeval g p = aeval g p)
    (h_fix : aeval g p * ε = ε) : ε * (g * ε) = g * ε := by
  have h_comm : g * aeval g p = aeval g p * g := aeval_semiconj rfl p
  have h_eq : g * ε = aeval g p * (g * ε) := by
    rw [← mul_assoc, ← h_comm, mul_assoc, h_fix]
  rw [h_eq, ← mul_assoc, h_range]

/-- Let `p(g)` be a projection onto the image of `ε` (`ε p(g) = p(g)` and `p(g) ε = ε`), and let
`x - g` be an upper right block (a matrix `Z` with `ε Z = Z` and `Z ε = 0`). Then
`D = p(x) - p(g)` satisfies `(1 + D) x = g (1 + D)`. -/
lemma semiconjBy_one_add_aeval_sub {g x : Matrix n n k} {p : k[X]}
    (h_range : ε * aeval g p = aeval g p) (h_fix : aeval g p * ε = ε)
    (hx : x - g ∈ upperBlocks ε) : SemiconjBy (1 + (aeval x p - aeval g p)) x g := by
  obtain ⟨hεD, -⟩ := mem_upperBlocks_iff.mp
    (aeval_sub_aeval_mem_upperBlocks (mul_mul_eq_mul_of_aeval h_range h_fix) hx p)
  obtain ⟨hεZ, -⟩ := mem_upperBlocks_iff.mp hx
  have hg_comm : g * aeval g p = aeval g p * g := aeval_semiconj rfl p
  have hx_comm : x * aeval x p = aeval x p * x := aeval_semiconj rfl p
  -- Write `Z = x - g`, `D = p(x) - p(g)` and `e = p(g)`. The claim is `Z = g D - D x`, and
  -- `g D - D x = e Z - Z (e + D)`, where `Z e = 0`, `Z D = 0` and `e Z = Z`.
  have hZe : (x - g) * aeval g p = 0 := mul_eq_zero_of_mem_upperBlocks hx h_range
  have hZD : (x - g) * (aeval x p - aeval g p) = 0 := mul_eq_zero_of_mem_upperBlocks hx hεD
  have heZ : aeval g p * (x - g) = x - g := by rw [← hεZ, ← mul_assoc, h_fix]
  rw [SemiconjBy]
  linear_combination (norm := noncomm_ring) hg_comm - hx_comm + hZe + hZD - heZ

/-- Let `ε` be idempotent, let `p(g)` be a projection onto its image (`ε p(g) = p(g)` and
`p(g) ε = ε`), and let `x = u g u'` with `u, u'` in the image of `radicalHom`, the group of the
matrices `1 + ε Y (1 - ε)`. Then the element of that group with parameter `D = p(x) - p(g)`
conjugates `x` to `g`. -/
lemma semiconjBy_radicalHom_aeval_sub (hε : IsIdempotentElem ε) {g x : GL n k} {p : k[X]}
    (h_range : ε * aeval (g : Matrix n n k) p = aeval (g : Matrix n n k) p)
    (h_fix : aeval (g : Matrix n n k) p * ε = ε)
    (Y Z : Multiplicative (Matrix n n k)) (hx : x = radicalHom hε Y * g * radicalHom hε Z) :
    SemiconjBy (radicalHom hε (ofAdd (aeval (x : Matrix n n k) p - aeval (g : Matrix n n k) p)))
      x g := by
  have hg : ε * ((g : Matrix n n k) * ε) = g * ε := mul_mul_eq_mul_of_aeval h_range h_fix
  have h_mem : (x : Matrix n n k) - g ∈ upperBlocks ε := by
    rw [hx, Units.val_mul, Units.val_mul]
    exact radicalHom_mul_mul_sub_mem_upperBlocks hε hg Y Z
  rw [← SemiconjBy.units_val_iff,
    coe_radicalHom_of_mem hε (aeval_sub_aeval_mem_upperBlocks hg h_mem p)]
  exact semiconjBy_one_add_aeval_sub h_range h_fix h_mem

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CMFields
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Criteria for CM fields

This file gives two ways to show that a number field is CM. The first asks that the field contain a
totally complex field, and that complex conjugation be induced, in all embeddings at once, by a map
of the field to itself. The second shows that adjoining to a CM field a root of a suitable
polynomial gives a CM field, whose finite adeles it also describes.

We write `𝔸f K` for the ring of finite adeles of a number field `K`. For an extension `L / K` of
number fields, `𝔸f L` is an algebra over `𝔸f K`, and complex conjugation `star` of a CM field
extends to its finite adeles.

## Main definitions and results

* `New.isCMField_of_forall_exists_conj`: a number field is CM if it contains a totally complex field
  and complex conjugation is induced, in all embeddings at once, by a map of the field to itself.
* `New.isCMField_adjoinRoot_of_forall_root_mul_star_eq`: let `E` be a CM field and `P` an
  irreducible polynomial over `E`. If all complex roots of `P` have the same rational square
  absolute value `ν`, then `L = E[X]/(P)` is again CM.
* `New.aeval_root_finAdele_surjective`, `New.aeval_root_finAdele_eq_zero_iff`: for monic `P`, the
  finite adeles `𝔸f L` are obtained from `𝔸f E` by adjoining a root of `P`.
* `New.IsFinAdelePresentation`: a map from polynomials over `𝔸f E` presents `𝔸f L` as the quotient
  by `P`, compatibly with `E[X] → L` and with complex conjugation.
* `New.adjoinRoot_cm_presentation`: these facts about `L` and `𝔸f L` in one statement.
-/

/-! ## A CM criterion via a conjugation on the field -/

section CMCriterion

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.Module _root_.Fintype

/-- Let L be a number field extending a totally complex field E. If every x ∈ L has a y ∈ L with
φ(y) equal to the complex conjugate of φ(x) for all embeddings φ : L → ℂ, then L is a CM
field. -/
lemma New.isCMField_of_forall_exists_conj (E : Type*) {L : Type*} [Field E] [IsTotallyComplex E]
    [Field L] [Algebra E L] [NumberField L]
    (h_conj : ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) :
    IsCMField L := by
  have : IsTotallyComplex L := isTotallyComplex_of_algebra E L
  let K : Subfield L := maximalRealSubfield L
  -- A place `v` of `L` is known by its restriction to `K`: `v x ^ 2 = v (x * y)`, where `y` is the
  -- conjugate of `x` and `x * y` lies in `K`.
  have h_inj : Function.Injective fun v : InfinitePlace L ↦ v.comap K.subtype := by
    refine fun v w hvw ↦ ext v w fun x ↦ ?_
    obtain ⟨y, hy⟩ := h_conj x
    have h_real : x * y ∈ K := fun φ ↦ by simp [hy φ, mul_comm]
    have h_sq (u : InfinitePlace L) : u (x * y) = u x ^ 2 := by
      rw [map_mul, ← norm_embedding_eq u y, hy, norm_star, norm_embedding_eq, sq]
    simpa [h_sq] using (DFunLike.congr_fun hvw (⟨x * y, h_real⟩ : K) : v (x * y) = w (x * y))
  have h_card : card (InfinitePlace L) = card (InfinitePlace K) :=
    card_of_bijective ⟨h_inj, comap_surjective⟩
  -- The places of `K` are real and those of `L` complex, so with equally many places
  -- `[L : ℚ] = 2 [K : ℚ]`.
  have hK : finrank ℚ K = card (InfinitePlace K) := by simp [← sum_mult_eq]
  have hL : finrank ℚ L = card (InfinitePlace L) * 2 := by simp [← sum_mult_eq]
  refine { is_quadratic := ⟨?_⟩ }
  simpa [hK, hL, h_card] using finrank_mul_finrank ℚ K L

end CMCriterion

/-! ## CM fields obtained by adjoining a root, and their finite adeles -/

section CMAdjoinRoot

open _root_.NumberField _root_.Polynomial _root_.AdjoinRoot _root_.Algebra _root_.ComplexConjugate

namespace New

variable {E : Type*} [Field E] [NumberField E] {P : E[X]} [Fact (Irreducible P)]

/-- Adjoining a root of an irreducible polynomial to a number field `E` gives a number field. -/
instance instNumberFieldAdjoinRoot_solutions : NumberField (AdjoinRoot P) :=
  have : Module.Finite E (AdjoinRoot P) := (powerBasis (Fact.out : Irreducible P).ne_zero).finite
  of_module_finite E (AdjoinRoot P)

omit [NumberField E] in
/-- If all complex roots of the irreducible polynomial `P`, under all embeddings of `E`, satisfy
`r * star r = ν`, then so does the image of the root of `P` under every embedding of
`E[X]/(P)`. -/
lemma adjoinRoot_embedding_root_mul_star {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ))
    (φ : AdjoinRoot P →+* ℂ) : φ (root P) * star (φ (root P)) = ν :=
  hν (φ.comp (of P)) (φ (root P))
    (by simp [← map_map, (Fact.out : Irreducible P).ne_zero, eval_map])

/-- If all complex roots of the irreducible polynomial `P` over the CM field `E` have the same
rational square absolute value `ν`, then `E[X]/(P)` is a CM field. -/
lemma isCMField_adjoinRoot_of_forall_root_mul_star_eq [IsCMField E] {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    IsCMField (AdjoinRoot P) := by
  -- The conjugate of `q (root P)` under every embedding is the image of `q̄ (ν / root P)`.
  refine isCMField_of_forall_exists_conj E fun x ↦ ?_
  induction x using AdjoinRoot.induction_on with | ih q => ?_
  refine ⟨(q.map conj).aeval (ν / root P), fun φ ↦ ?_⟩
  have h_coeff (a : E) : φ (of P (conj a)) = conj (φ (of P a)) :=
    map_star_complex (φ.comp (of P)) a
  have h_mul : φ (root P) * conj (φ (root P)) = ν := adjoinRoot_embedding_root_mul_star hν φ
  have h_root : ν / φ (root P) = conj (φ (root P)) := by
    rcases eq_or_ne (φ (root P)) 0 with h_zero | h_ne
    · simp [h_zero]
    · rw [← h_mul, mul_div_cancel_left₀ _ h_ne]
  -- Both sides are sums over the coefficients of `q` times powers of the root.
  simp [← aeval_eq, aeval_eq_sum_range, smul_def, h_coeff, h_root]

/-- If all complex roots of the irreducible polynomial `P` have the rational square absolute value
`ν`, then the root of `P` in the CM field `E[X]/(P)` times its conjugate is `ν`. -/
lemma adjoinRoot_root_mul_star [IsCMField (AdjoinRoot P)] {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    root P * star (root P) = ν := by
  refine canonicalEmbedding_injective (AdjoinRoot P) (funext fun φ ↦ ?_)
  simpa [map_star_complex] using adjoinRoot_embedding_root_mul_star hν φ

/-- At the root of `P`, a polynomial over `E` takes the same value whether it is evaluated in
`E[X]/(P)` or in the finite adeles of this field. -/
lemma aeval_root_finAdele_map (q : E[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) (q.map (algebraMap E (𝔸f E))) =
      (AdjoinRoot.mk P q : 𝔸f (AdjoinRoot P)) := by
  simp [← aeval_eq, aeval_eq_sum_range, smul_def, algebraMap_eq_finAdeleIncl]

/-- For a monic irreducible `P`, the powers of its root below the degree of `P` are a basis of the
finite adeles of `E[X]/(P)` over those of `E`. -/
noncomputable def adjoinRootAdelePowerBasis (hP : P.Monic) :
    PowerBasis (𝔸f E) (𝔸f (AdjoinRoot P)) where
  gen := (root P : 𝔸f (AdjoinRoot P))
  dim := (powerBasis' hP).dim
  basis := adeleBasis (powerBasis' hP).basis
  basis_eq_pow := by simp [adeleBasis]

/-- For a monic irreducible `P`, every finite adele of `E[X]/(P)` is the value at the root of `P` of
a polynomial over the finite adeles of `E`. -/
lemma aeval_root_finAdele_surjective (hP : P.Monic) :
    Function.Surjective (aeval (R := 𝔸f E) (root P : 𝔸f (AdjoinRoot P))) := by
  rw [← AlgHom.range_eq_top, ← adjoin_singleton_eq_range_aeval]
  exact (adjoinRootAdelePowerBasis hP).adjoin_gen_eq_top

/-- A polynomial over the finite adeles of `E` vanishes at the root of a monic irreducible `P` in
the finite adeles of `E[X]/(P)` exactly when `P` divides it. -/
lemma aeval_root_finAdele_eq_zero_iff (hP : P.Monic) (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q := by
  -- Both the minimal polynomial of the root and the image of `P` are monic of the same degree, and
  -- the first divides the second.
  let B : PowerBasis (𝔸f E) (𝔸f (AdjoinRoot P)) := adjoinRootAdelePowerBasis hP
  let A : IsAdjoinRootMonic (𝔸f (AdjoinRoot P)) (minpoly (𝔸f E) B.gen) :=
    IsAdjoinRootMonic.mkOfAdjoinEqTop' B.adjoin_gen_eq_top
  have h_aeval : aeval B.gen (P.map (algebraMap E (𝔸f E))) = 0 := by
    simp [B, adjoinRootAdelePowerBasis, aeval_root_finAdele_map]
  have minpoly_eq : P.map (algebraMap E (𝔸f E)) = minpoly (𝔸f E) B.gen := by
    refine eq_of_monic_of_dvd_of_natDegree_le A.monic (hP.map _) (A.mem_ker_map.1 h_aeval) ?_
    rw [hP.natDegree_map, B.natDegree_minpoly]
    exact (powerBasis'_dim hP).ge
  rw [minpoly_eq]
  -- The evaluation map of `A` is `aeval B.gen` by definition.
  exact (A.mem_ker_map : A.map q = 0 ↔ minpoly (𝔸f E) B.gen ∣ q)

variable [IsCMField E]

/-- Let `star` and `conj` be complex conjugation, extended to finite adeles. If `c` represents the
conjugate of the root of `P` in the CM field `E[X]/(P)`, then conjugating the coefficients of a
polynomial over `𝔸f E` and substituting `c` for `X` conjugates its value at the root, seen as a
finite adele of `E[X]/(P)`. -/
lemma aeval_root_finAdele_map_conj_comp [IsCMField (AdjoinRoot P)] {c : E[X]}
    (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) =
      star (aeval (root P : 𝔸f (AdjoinRoot P)) q) := by
  have h_star : aeval (root P : 𝔸f (AdjoinRoot P)) (c.map (algebraMap E (𝔸f E))) =
      star (root P : 𝔸f (AdjoinRoot P)) := by
    rw [aeval_root_finAdele_map, hc, star_algebraMap_finAdele]
  have h_incl : algebraMap (𝔸f E) (𝔸f (AdjoinRoot P)) = adeleMap (of P) :=
    algebraMap_eq_finAdeleIncl
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial n a => simp [h_star, h_incl, ← adeleMap_star, starRingEnd_apply]

/-- Let `L = E[X]/(P)` be a CM field. An algebra map `ε` from the polynomials over the finite adeles
`𝔸f E` to `𝔸f L` presents `𝔸f L` as `(𝔸f E)[X]/(P)`, compatibly with `E[X] → L` and with complex
conjugation. -/
structure IsFinAdelePresentation (P : E[X]) [Fact (Irreducible P)] [IsCMField (AdjoinRoot P)]
    (ε : (𝔸f E)[X] →ₐ[𝔸f E] 𝔸f (AdjoinRoot P)) : Prop where
  /-- Every finite adele of `L` is a value of `ε`. -/
  surjective : Function.Surjective ε
  /-- The kernel of `ε` consists of the multiples of `P`. -/
  eq_zero_iff (q : (𝔸f E)[X]) : ε q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q
  /-- On polynomials over `E`, the map `ε` agrees with `E[X] → L`. -/
  apply_map (q : E[X]) : ε (q.map (algebraMap E (𝔸f E))) = AdjoinRoot.mk P q
  /-- If `c` represents the conjugate of the root of `P`, then conjugating the coefficients of `q`
  and substituting `c` for `X` conjugates `ε q`. -/
  apply_map_conj_comp {c : E[X]} (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    ε ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) = star (ε q)

/-- Let `P` be a monic irreducible polynomial over the CM field `E` such that every complex root `r`
of `P`, under every embedding of `E`, satisfies `r * star r = ν` for a fixed rational `ν`. Then
`L = E[X]/(P)` is a CM field, the root of `P` in `L` times its conjugate is `ν`, and evaluation at
the root presents the finite adeles of `L` as the polynomials over `𝔸f E` modulo `P`, compatibly
with `E[X] → L` and with complex conjugation. -/
lemma adjoinRoot_cm_presentation (hP : P.Monic) {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    ∃ _ : IsCMField (AdjoinRoot P),
      root P * star (root P) = ν ∧
      IsFinAdelePresentation P (aeval (root P : 𝔸f (AdjoinRoot P))) := by
  have cm : IsCMField (AdjoinRoot P) := isCMField_adjoinRoot_of_forall_root_mul_star_eq hν
  exact ⟨cm, adjoinRoot_root_mul_star hν,
    { surjective := aeval_root_finAdele_surjective hP
      eq_zero_iff := aeval_root_finAdele_eq_zero_iff hP
      apply_map := aeval_root_finAdele_map
      apply_map_conj_comp := aeval_root_finAdele_map_conj_comp }⟩

end New

end CMAdjoinRoot
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.CuspidalFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.New.StableSubspace end GRHReadable.New.StableSubspace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidal class functions on GL_n over a finite field: μ, supports, values, inner products

Let `k` be a finite field. `New.Hall k` is the ring of functions on the similarity classes
`New.SimClass k` of endomorphisms over `k`, with the parabolic induction product. In it,
𝟙 = `New.Hall.constOne` is the constant function 1, μ = `New.Hall.moebius` is its inverse, and
C_η = `New.Hall.greenCuspidal k η`. The file proves that C_η is cuspidal and that cuspidal functions
vanish off classes whose characteristic polynomial is a power of an irreducible polynomial. It
computes μ and C_η at multiplication by a field generator, and writes the inner product of C_η with
B·μ as a mean over the units of a field extension.

## Main definitions and results

* `New.Hall.crapo_complementation`, `New.Hall.isSemisimple_of_moebius_ne_zero`: μ is a Möbius
  function on the lattice of stable subspaces, so it vanishes off semisimple classes.
* `New.Hall.greenCuspidal_mul_constOne`, `New.Hall.isCuspidal_greenCuspidal`: C_η ∗ 𝟙 = −β_η, and
  C_η is cuspidal.
* `New.Hall.IsCuspidal.exists_charpoly_eq_pow`: a cuspidal function vanishes at the class of `g`
  unless the characteristic polynomial of `g` is a power of an irreducible one.
* `New.greenCuspidal_simClassOf_eq_mul`: the value of `New.Hall.greenCuspidal k η` at the class of
  `g` depends on `η` only at the elements whose Frobenius orbit gives all eigenvalues of `g`.
* `New.rankInner_greenCuspidal_mulMoebius`: the inner product on GL_{[L:k]}(k) of C_η
  (`New.Hall.greenCuspidal`) with B·μ (`New.Hall.mulMoebius`) is the mean over z ∈ L^× of conj η(φz)
  times B at multiplication by z.

Notions from other files:
* `New.Hall.IsCuspidal`: F is cuspidal when its average over block triangular endomorphisms with
  diagonal blocks a, b vanishes whenever both a and b have nonzero dimension.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ of 𝟙, multiplied in the induction product by the constant
  function 𝟙.

## Relation to the literature

Known result: Brauer lift is a virtual character; cuspidal times Steinberg is induced from a torus.
Brauer induction is not used here. The character induced from the Coxeter torus is instead divided
by the Steinberg character, read as a Möbius function on semisimple classes compatibly with the
Galois action, and only the vanishing half of Crapo's theorem is used. Source: Green 1955, Thm 1; T.
A. Springer, Sém. Bourbaki 441 (1973/74), 1.1-1.7; R. Carter, Finite groups of Lie type (1985), for
Steinberg times a torus character; P. Hall's lemma, D. Krasula, arXiv 2403.05656, Lemma 23, and H.
Crapo's complementation theorem, for the vanishing of the Möbius number off semisimple modules.

See also `Lib.LocalGL.Green.TauFunctions`.
-/

/-! ## Crapo's lemma, the inverse μ of 𝟙, and cuspidality of C_η -/

namespace New

/-!
## Supports of cuspidal class functions

Idea: the Fitting decomposition for an irreducible factor of the characteristic polynomial makes all
block triangular maps with the two given diagonal blocks similar.
-/

/-!
## Values of μ and C_η at multiplication by a field generator

Let z generate a finite extension F = k[z] of k; class functions are evaluated at multiplication by
z.
-/

section CuspidalAtScalars

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.Polynomial _root_.Fintype _root_.Algebra _root_.minpoly _root_.Lagrange _root_.Submodule _root_.GRHReadable.New.StableSubspace _root_.Matrix.GeneralLinearGroup

attribute [local instance low] Fintype.ofFinite

variable {k K F V : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [Field F] [Finite F]
  [Algebra k F]
  (z : PowerBasis k F) [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]
  [Module.Finite k V] [Module.Finite F V]

/-- The order of GL_n(k), for a finite field k with q elements, is the product of q^i (q^{i+1} − 1)
over 0 ≤ i < n, as an identity in any field. -/
lemma card_GL_eq_prod {n R : Type*} [Fintype n] [DecidableEq n] [Field R] :
    Nat.card (GL n k) =
      ∏ i ∈ range (Fintype.card n), (Nat.card k ^ i * (Nat.card k ^ (i + 1) - 1) : R) := by
  -- Mathlib gives `∏ i, (q ^ n - q ^ i)`; regroup the factors by induction on `d`.
  suffices h_prod : ∀ d : ℕ,
      ∏ i : Fin d, ((Fintype.card k : R) ^ d - (Fintype.card k : R) ^ (i : ℕ)) =
      (∏ i ∈ range d, (Fintype.card k : R) ^ i) *
        ∏ i ∈ range d, ((Fintype.card k : R) ^ (i + 1) - 1) by
    have h_card : Nat.card (GL n k) = Nat.card (GL (Fin (card n)) k) :=
      Nat.card_congr (Units.mapEquiv (reindexRingEquiv k (equivFin n)).toMulEquiv).toEquiv
    rw [h_card, card_GL_field]
    simpa [Nat.pow_le_pow_right card_pos, prod_mul_distrib] using h_prod (card n)
  intro d
  induction d with
  | zero => rw [Fin.prod_univ_zero, prod_range_zero, prod_range_zero, one_mul]
  | succ m ih =>
    simp_all [Fin.prod_univ_succ, prod_range_succ, pow_succ, ← sub_mul, prod_mul_distrib]
    ring

end CuspidalAtScalars

/-!
## The inner product of C_η with B·μ

Let L be a finite extension of the finite field k, and let φ be a k-embedding of L into a field K.
Let η be a function K → ℂ.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.TauFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

This file studies Green's characters of `GL n k` over a finite field `k` that are attached to
squarefree polynomials. These characters live in `New.Hall k`, the complex-valued functions on
similarity classes of square matrices of all sizes, with parabolic induction as product. A faithful
character `T` of the algebraic closure `K` gives characters `θ_x = New.thetaChar T Q x`. For a label
`c`, they also give the product `Ξ_c = New.labelChar T c` of the `τ_P` over the irreducible factors
`P` of `c`. The file proves the symmetries of `θ_x`. It shows that the `τ_P` are cuspidal and
orthonormal and do not depend on the chosen root.

## Main definitions and results

* `New.faithfulChar`, `New.thetaChar`: a faithful character `T` of the algebraic closure, and the
  power `θ_x` of `T` attached to an element `x` of the subfield with `Q` elements.
* `New.greenTau`, `New.labelChar`: the function `τ_P` of an irreducible `P`, and the product `Ξ_c`
  of the `τ_P` over the irreducible factors of `c`.
* `New.IsLabel`: labels of degree `r`, which are monic squarefree polynomials with nonzero constant
  term.
* `New.charName`: for `T` faithful, the isomorphism χ ↦ x_χ from the multiplicative characters of
  the finite field k onto k^×; its inverse sends a unit a to the restriction of θ_a to k.
* `New.rankInner_greenTau`: the `τ_P` are orthonormal.
* `New.labelChar_degree_bounds`: let `q = |k|`. Let `c` be a label of degree `r`
  (`New.IsLabel r c`), with `r = card n`. Let `Ξ = New.labelChar T c` on `GL n k`. Then the real
  part of `Ξ(1)` is non-negative. Also `Ξ(1) conj Ξ(1) / |GL n k|` is at least
  `(1 - r / q) / q ^ r`.

Notions from other files:
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ (`moebius`) of 𝟙 (for any F, `F.mulMoebius` is the pointwise
  product F·μ), multiplied in the induction product by the constant function 𝟙.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.evalGL`: For a complex function F on similarity classes and an invertible matrix g in
  `GL n k`, indexed by a finite type n, the value of F at the class of the endomorphism of `n → k`
  given by g.
* `New.Hall.rankInner`: For n and complex functions F, H on similarity classes, the average over
  GL_n(k) of the conjugate of F times H.

## Relation to the literature

Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Only cuspidal
characters and their products over squarefree polynomials are treated, named through a fixed
character of the algebraic closure, with cuspidality, orthonormality, independence of the chosen
root and a degree bound. Hall polynomials are not covered. Source: J. A. Green, The characters of
the finite general linear groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all
matrices, Z. Chen, arXiv 2408.06191, Prop. 3.2.
-/

noncomputable section

namespace New

/-!
## Green's characters of squarefree polynomials and their idempotents

Choices are made with `Classical.epsilon`.
-/

section LabelDefs

open _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.GRHReadable.New.Hall _root_.Real _root_.Function

attribute [local instance low] Fintype.ofFinite

section

variable (k : Type*) [Field k] [Finite k]
  {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)
  {n : Type _} [Fintype n] [DecidableEq n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

/-- The finite set of monic polynomials of degree r over the finite field k. -/
def monicsOfDegree : Finset k[X] :=
  @Set.toFinset k[X] {c : k[X] | c.Monic ∧ c.natDegree = r}
    (Fintype.ofEquiv (Fin r → k) ((monicEquivDegreeLT r).trans (degreeLTEquiv k r).toEquiv).symm)

/-- A chosen injective multiplicative character from the algebraic closure of `k` to `ℂ`
(arbitrary if there is none). For finite `k` one exists (`New.exists_injective_mulChar`), so the
chosen character is injective (the instance `New.faithfulChar_injective`). -/
def faithfulChar : MulChar (AlgebraicClosure k) ℂ :=
  Classical.epsilon fun T : MulChar (AlgebraicClosure k) ℂ ↦ Injective T

variable {k}

/-- The class function χ∘det on endomorphisms of every dimension, written through the constant
term of the characteristic polynomial. -/
def detChar : Hall k := fun c : SimClass k ↦ χ ((-1) ^ c.dim * c.charpoly.coeff 0)

open scoped _root_.Classical in
/-- For a vector `l : n → k`, the element ∑ χ(det h)⁻¹ h of ℂ[GL_n(k)], summed over the invertible
h of the form 1 + u lᵀ with u a column vector. -/
def hyperplaneSum (l : n → k) : MonoidAlgebra ℂ (GL n k) :=
  groupAlgElem fun h : GL n k ↦
    if ∃ u : n → k, h.val = 1 + Matrix.vecMulVec u l then χ⁻¹ h.val.det else 0

end

end LabelDefs

/-!
## The characters θ_x and the name x_χ of a character of k^×

Fix a multiplicative character `T : K → ℂ`. For x with x^(Q−1) = 1, `thetaChar T Q x` is the
character θ_x = T^e, where T(x) = exp(2πi/(Q−1))^e.

* `New.thetaChar_apply_pow`: the key symmetry, θ_x(z^m) = (T^a)(x) when T(z) = exp(2πi/N)^a and
  N = (Q − 1)m ≠ 0. It gives `New.thetaChar_mul` (θ_{xy} = θ_x θ_y on (Q−1)-th roots of unity) and
  `New.thetaChar_eq_apply_norm_pow` (the change from Q to Q^r is composition with a norm).
-/

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Charts
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.OC end GRHReadable.New.OC
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.OC end GRHReadable.New.Period.OC
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
namespace GRHReadable.Set end GRHReadable.Set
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

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Ainf _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.Fact _root_.NeZero _root_.IsLocalRing _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.WittVector _root_.WithIdeal

variable {p : ℕ} [ThePrime p] (f : ℕ+)

/-! ### The ring of constants -/

/-! ### Charts and their existence -/

variable (c : Chart) {Γ : Type} [Group Γ]

namespace Chart

/-! ### The ring of a chart: a complete local Noetherian ring -/

lemma theta_E : theta c.E = 0 := theta_eq_zero_iff_xi_dvd.mpr c.associated_E_xi.dvd'

attribute [local simp] _root_.GRHReadable.New.Lift.Chart.E
/-- `Ainf` is separated for the ideal `(p, z)` of the ring `S` of a chart. -/
instance instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal : IsHausdorff c.maxIdeal Ainf where
  haus' x hx := by
    -- The ideal `(p, z)` of `Ainf` is a pair of non-units, for which `Ainf` is complete.
    have h_haus_Ainf : IsHausdorff (span {(p : Ainf), c.seriesMap X}) Ainf :=
      (isAdicComplete_span_pair prime_p.not_isUnit c.not_isUnit_z).toIsHausdorff
    refine h_haus_Ainf.haus' x fun n ↦ ?_
    simpa [SModEq.zero, c.maxIdeal_pow_smul_top_eq_restrictScalars] using hx n

/-! ### Coordinates of `Ainf` over the ring of a chart -/

/-! ### Frobenius, the Galois action and Weierstrass division -/

/-- The element φ^n E is congruent to p modulo z. -/
lemma z_dvd_frobE_sub_p (n : ℕ) : c.z ∣ c.frobE n - p := by
  -- Apply `φ^n` to `z ∣ E - p`; it sends `z` to `z ^ p ^ n`.
  have h_map : (c.φ ^ n) c.z ∣ (c.φ ^ n) (c.E - p) := map_dvd (c.φ ^ n) c.z_dvd_E_sub_p
  rw [phi_pow_z, map_sub, map_natCast] at h_map
  exact (dvd_pow_self c.z (NeZero.ne (p ^ n))).trans h_map

open _root_.Polynomial hiding C X

end Chart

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

section ChartFixedPoints

open _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.RingEquiv _root_.PreTilt _root_.GRHReadable.Set _root_.Set _root_.NeZero _root_.GRHReadable.New.OC _root_.GRHReadable.New.Period.OC _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.Algebra _root_.Ideal.Algebra _root_.RingHom _root_.Algebra.RingHom _root_.nonZeroDivisors

variable {p : ℕ} [ThePrime p] (c : Chart) (n : ℕ)

namespace Chart

/-- Let f: A_inf → S be S-linear, α in S, r in A_inf, and θ_n = θ∘φ^{−n}. If θ_n(α) divides θ_n(r)
in O_C, then φ^n E divides f(r) − αx for some x in S. -/
lemma exists_frobE_dvd_sub_of_dvd (f : Ainf →ₗ[c.S] c.S) (α : c.S) (r : Ainf)
    (h : thetaPhiInv n α.val ∣ thetaPhiInv n r) :
    ∃ x : c.S, c.frobE n ∣ f r - α * x := by
  -- Lift the quotient to `a` in `Ainf`; then `r - α * a` lies in the kernel of `thetaPhiInv n`,
  -- which is generated by `c.frobE n ∈ S`. Apply `f` and take `x = f a`.
  obtain ⟨a, ha⟩ : ∃ a : Ainf, thetaPhiInv n r = thetaPhiInv n α.val * thetaPhiInv n a :=
    (theta_surjective.comp (Equiv.surjective _)).exists.mp h
  have h_ker : thetaPhiInv n (r - α • a) = 0 := by simp [smul_def, ha]
  obtain ⟨b, hb⟩ : ∃ b : Ainf, r - α • a = c.frobE n • b := frobE_dvd_iff.mpr h_ker
  have h_f : f r - α * f a = c.frobE n * f b := by simpa [map_smul] using congrArg f hb
  exact ⟨f a, f b, h_f⟩

end Chart

end ChartFixedPoints

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Bicommutant
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring S_B of a chart and extension of S-linear maps of A_inf to B^+

This file works in B^+ = `BPlus` = A_max[1/p], where A_max = `Amax` has image `amaxImage` in B^+.
It defines the ring S_B of a chart, the elements of B^+ whose multiplication commutes with all
`S`-linear maps of B^+ that keep `amaxImage`. It shows that S_B is the closure of `S[E/p]` with `p`
inverted, and that every `S`-linear map of A_inf extends to an S_B-linear map of B^+ that keeps
`amaxImage`. Most identities for the extensions are checked on A_inf by a density principle: an
additive map of B^+ that keeps `amaxImage` and kills A_inf is zero
(`New.Lift.Chart.eq_zero_of_map_ainfToBPlus_eq_zero`). The file ends with results on divisibility
by `z` in B^+.

## Main definitions and results

* `New.Lift.Chart.bicommutant`: the ring S_B of the elements of B^+ whose multiplication commutes
  with all S-linear maps B^+ → B^+ that keep the image of A_max.
* `New.Lift.Chart.extendToBPlus`: an S-linear map of A_inf extends to an S_B-linear map of B^+
  keeping the image of A_max.

Notions from other files:
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Period.FrobGal`: The monoid ℕ × G_p; the pair (n, g) acts on A_inf as φ^n g.
* `New.Lift.Chart.S`: the ring `S`, the image in A_inf of the chart's map Λ[[X]] → A_inf.
* `New.Lift.Chart.E`: the image `E` in `S` of the series X^e A + p; it equals ξ times a unit.
* `New.Lift.Chart.adicBasis`: a chosen (p, z)-adic topological basis of A_inf over `S`, whose
  coordinate at `New.Lift.Chart.oneIndex` is the identity on `S`.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift

section ChartScalars

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.GRHReadable.New.Period.Amax _root_.GRHReadable.Ideal _root_.Ideal _root_.IsScalarTower _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.GRHReadable.New.Variety _root_.Filter _root_.NeZero

variable {p : ℕ} [ThePrime p] (c : Chart)

/-! ### Preliminaries on B^+ -/

namespace Chart

/-- θ(z) divides p in O_C. -/
lemma theta_z_dvd_p : theta c.z ∣ p := by
  -- `z` divides `E - p`, and `θ E = 0`.
  grw [c.dvd_iff_coe_dvd.mp c.z_dvd_E_sub_p]
  simp [theta_E]

/-- θ(z) is not zero, as it divides `p`. -/
lemma theta_z_ne_zero : theta c.z ≠ 0 :=
  ne_zero_of_dvd_ne_zero (out : (p : OC) ≠ 0) c.theta_z_dvd_p

/-! ### The density principle and membership in S_B -/

/-! ### Coordinates, Frobenius and decompositions on S_B -/

/-! ### Divisibility by z -/

/-- A_inf ∩ y B^+[1/E] = y A_inf, where `E = c.E` is ξ times a unit. Let `y` in A_inf not be
divisible by `p`, let ξ lie in the ideal `(p, y)`, and let `θ y ≠ 0`. If `a` is in A_inf and `y`
divides `E ^ k * a` in B^+, then `y` divides `a` in A_inf. -/
lemma dvd_of_dvd_E_pow_mul {y a : Ainf} {k : ℕ} (hy_p : ¬(p : Ainf) ∣ y)
    (hy_xi : ∃ b : Ainf, y ∣ xi - p * b) (hy_theta : theta y ≠ 0)
    (h_dvd : ainfToBPlus y ∣ ainfToBPlus (c.E ^ k * a)) : y ∣ a := by
  have h_bplus : ainfToBPlus y ∣ ainfToBPlus (xi ^ k * a) := by
    grw [c.associated_E_xi.dvd] at h_dvd
    exact h_dvd
  have h_ainf : y ∣ xi ^ k * a := dvd_of_algebraMap_BPlus_dvd hy_p hy_xi h_bplus
  -- The prime ξ does not divide `y`, since `θ y ≠ 0`.
  have hxi_y : ¬xi ∣ y := mt theta_eq_zero_iff_xi_dvd.mpr hy_theta
  exact dvd_of_dvd_prime_pow_mul Ainf.prime_xi hxi_y h_ainf

/-- Let `c` be a chart, `z = c.z` the image of `X` in A_inf and `E = c.E` the image of
`X ^ e * A + p`, which is ξ times a unit, and let `a` be in A_inf. If the image of `z` divides the
image of `E ^ k * a` in B^+, then `z` divides `a` in A_inf. -/
lemma z_dvd_of_dvd_E_pow_mul {k : ℕ} {a : Ainf}
    (h : ainfToBPlus c.z ∣ ainfToBPlus (c.E ^ k * a)) :
    c.z.val ∣ a :=
  c.dvd_of_dvd_E_pow_mul c.not_p_dvd_z c.exists_z_dvd_xi_sub_p_mul c.theta_z_ne_zero h

end Chart

end ChartScalars

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.TateSen
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tate's vanishing theorem, Hodge–Tate elimination and the filtration of B_dR

Let `χ` be the cyclotomic character `New.cyclotomicGp` of `New.Gp p = Gal(ℚ̄_p/ℚ_p)`, where the
class `[ThePrime p]` says that `p` is prime. The file also defines the filtration tⁿ B_dR⁺ of the de
Rham period field B_dR = `New.Period.BdR`.

## Main definitions and results

* `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: the only `x` in `ℂ_p` with
  `χ(g) ^ u g x = χ(g) ^ v x` for all `g` near `1` is `0` when `u ≠ v`.
* `New.Period.le_of_hodgeTate_stable`: for a subspace of `ℂ_p ^ ι` stable under the Galois action
  twisted by `χ ^ u i` in the coordinate `i`, the vectors of minimal support can be taken algebraic,
  fixed and supported on one weight, by the theorems of Tate and Ax.
* `New.Period.hodgeFil`: the step tⁿ B_dR⁺, with t = `New.Period.tPeriod` a uniformiser of the
  discrete valuation ring B_dR⁺ = `New.Period.BdRPlus`, on which g acts by g t = χ(g) t
  (`New.Period.smul_tUnit_zpow`).
* `New.Period.forall_smul_eq_iff_mem_localFieldOf`: an open subgroup fixes in ℂ_p exactly its fixed
  field K in Q̄_p.
* `New.Period.BdR.exists_sub_mem_of_smul_sub_mem`: an element of B_dR that is invariant modulo a
  B_dR⁺-submodule S is congruent modulo S to an element of K; S = 0 gives the invariants of B_dR.

Notions from other files:
* `New.Period.OverGp`, `New.Period.localFieldOf Γ`: a homomorphism j = `toGp` from a group `Γ` to
  `New.Gp p` with open image, and the subfield of Q̄_p fixed by that image.

## Relation to the literature

Known result: The Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i). Ax's theorem
is not proved in this file; it comes from an imported file, as `ax_mem_closure_fixedField` and
`exists_algebraic_of_fixed_near_one`, without the constant. Tate's theorem is stated for H⁰ only, on
any open subgroup, and is proved from the boundedness of the normalised trace to Q_p. A consequence
is that invariants of B_dR modulo a submodule come from the base field. Source: J. Ax, Zeros of
polynomials over local fields: the Galois action, J. Algebra 15 (1970); J. Tate, p-divisible groups
(1967), §3; proofs in Fontaine–Ouyang 3.3-3.5 and Brinon–Conrad §14.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.PeriodRings.DeRhamPeriods`.
-/

/-! ## Tate's vanishing theorem for cyclotomic twists of ℂ_p -/

/-!
## Elimination by vectors of minimal support

Elimination: a submodule `W` of a free module is contained in `W'` as soon as `W'` contains enough
vectors of `W` of minimal support.

* `New.Period.le_of_echelon`: the linear algebra, by induction on the support.
-/

/-!
## The filtration of B_dR and its Galois invariants

The relevant subgroup of `Gal(ℚ̄_p/ℚ_p)` is the image of `j = toGp : Γ → Gp p`, and K is
`New.Period.localFieldOf Γ`.
-/

namespace New.Period

variable {p : ℕ} [ThePrime p] (Γ : Type*) [Group Γ] [𝒥 : OverGp Γ p] {m n : ℤ} {x : BdR}
  {y : BdRPlus}

open _root_.GRHReadable.New.Period.BdRPlus _root_.Algebra _root_.IsDiscreteValuationRing _root_.IsFractionRing _root_.Submodule _root_.algebraMap

lemma mem_hodgeFil : x ∈ hodgeFil n ↔ ∃ y : BdRPlus, y * (tUnit ^ n).val = x := by
  simp [hodgeFil, mem_span_singleton, smul_def']

/-- The filtration decreases: `tⁿ B_dR⁺ ≤ tᵐ B_dR⁺` for `m ≤ n`. -/
lemma hodgeFil_anti : Antitone hodgeFil := by
  refine antitone_int_of_succ_le fun k ↦ ?_
  -- `tᵏ⁺¹ = tᵏ · t` with `t` in B_dR⁺
  simp [← mul_self_zpow, hodgeFil, tUnit, mem_span_singleton, smul_def']

/-- The filtration is multiplicative: `tᵐ B_dR⁺ · tⁿ B_dR⁺ ⊆ tᵐ⁺ⁿ B_dR⁺`. -/
lemma mul_mem_hodgeFil {y : BdR} : x ∈ hodgeFil m → y ∈ hodgeFil n → x * y ∈ hodgeFil (m + n) := by
  intro hx hy
  simpa [span_mul_span, zpow_add, hodgeFil] using mul_mem_mul hx hy

/-- An element `y` of B_dR⁺ lies in `tᴹ B_dR⁺` if and only if `ξ ^ M` divides `y`, where `ξ = xi` is
the prime of B_dR⁺ dividing exactly the kernel of `thetaBdR`. -/
lemma algebraMap_mem_hodgeFil_iff_xi_pow_dvd {M : ℕ} :
    ↑y ∈ hodgeFil M ↔ (xi : BdRPlus) ^ M ∣ y := by
  -- `t = tPeriod` and `ξ` are associated, so their powers divide the same elements; an identity
  -- `y = c tᴹ` holds in B_dR⁺ if and only if it holds in B_dR.
  have h_cast (c : BdRPlus) :
      (y : BdR) = algebraMap BdRPlus BdR c * (tPeriod : BdR) ^ M ↔ y = c * tPeriod ^ M := by
    norm_cast
  simp [associated_xi_tPeriod.pow_pow.dvd_iff_dvd_left, dvd_def, eq_comm, mul_comm, hodgeFil, tUnit,
    mem_span_singleton, smul_def', h_cast]

set_option synthInstance.maxHeartbeats 200000 in
/-- An element `y` of B_dR⁺ lies in `t B_dR⁺` if and only if its residue `θ(y)` vanishes. -/
lemma algebraMap_mem_hodgeFil_one_iff : ↑y ∈ hodgeFil 1 ↔ thetaBdR y = 0 := by
  simpa [thetaBdR_eq_zero_iff] using algebraMap_mem_hodgeFil_iff_xi_pow_dvd (y := y) (M := 1)

/-! ### Galois action and invariants -/

end New.Period
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.FlatClosure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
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

open _root_.AddSemigroupIdeal _root_.Finsupp _root_.GRHReadable.Set _root_.Set

variable {ι κ J A k K : Type} [CommRing A] [Field k] (φ : A →+* k) {d : ℕ}
  (T : Ideal (MvPolynomial J A)) [IsLocalHom φ]

/-! ### A degree bound for monomial ideals -/

/-- Every large enough `d` is a degree bound (`IsCutDegree`) for monomial ideals in finitely many
variables `J` with counts `σ`. -/
lemma eventually_isCutDegree (J : Type) [Finite J] (r : ℕ) (σ : ℕ → ℕ) :
    ∀ᶠ d : ℕ in Filter.atTop, IsCutDegree J d r σ := by
  -- Noetherian induction on a subideal `N` of `M`: either `N` already leaves few monomials in
  -- every degree `r ^ i`, or it leaves too many in one such degree, and then `M` contains one of
  -- these finitely many monomials, so a larger subideal.
  let Few (M : AddSemigroupIdeal (J →₀ ℕ)) (i : ℕ) : Prop :=
    (degree ⁻¹' {r ^ i} \ M.carrier).ncard ≤ σ i
  suffices h_above : ∀ N : AddSemigroupIdeal (J →₀ ℕ), ∀ᶠ d : ℕ in Filter.atTop,
      ∀ M ≥ N, (∀ i ≤ d, Few M i) → ∀ i : ℕ, Few M i from
    (h_above ⊥).mono fun d h_bot M ↦ h_bot M bot_le
  intro N
  induction N using WellFoundedGT.induction with | ind N ih => ?_
  by_cases h_few : ∀ i : ℕ, Few N i
  · exact .of_forall fun d M hNM _ i ↦ (ncard_le_ncard (sdiff_le_sdiff_left hNM)).trans (h_few i)
  obtain ⟨i, h_many⟩ := not_forall.mp h_few
  -- Adding a monomial of degree `r ^ i` outside `N` gives a larger ideal.
  have h_lt (m : J →₀ ℕ) (hm : m ∈ degree ⁻¹' {r ^ i} \ N.carrier) : N < N ⊔ closure {m} :=
    left_lt_sup.mpr fun h_le ↦ hm.2 (closure_le.mp h_le (mem_singleton m))
  -- One `d` serves for all the finitely many ideals `N ⊔ closure {m}`.
  have h_larger : ∀ᶠ d : ℕ in Filter.atTop, ∀ m ∈ degree ⁻¹' {r ^ i} \ N.carrier,
      ∀ M ≥ N ⊔ closure {m}, (∀ i ≤ d, Few M i) → ∀ i : ℕ, Few M i :=
    (finite_of_degree_eq _).sdiff.eventually_all.mpr fun m hm ↦ ih _ (h_lt m hm)
  filter_upwards [h_larger, Filter.mem_atTop i] with d h_cut hd M hNM hM
  -- `M` leaves out fewer monomials of degree `r ^ i` than `N`, so contains one outside `N`.
  obtain ⟨m, hm, hmM⟩ :
      ∃ m ∈ degree ⁻¹' {r ^ i} \ N.carrier, m ∉ degree ⁻¹' {r ^ i} \ M.carrier :=
    not_subset.mp fun h_sub ↦ h_many ((ncard_le_ncard h_sub).trans (hM i hd))
  have hm_mem : m ∈ M := not_not.mp fun hm_not ↦ hmM ⟨hm.1, hm_not⟩
  exact h_cut m hm M (sup_le hNM (closure_le.mpr (singleton_subset_iff.mpr hm_mem))) hM

open _root_.MvPolynomial _root_.Module _root_.Submodule _root_.Ideal.Quotient _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap _root_.GRHReadable.Finite _root_.Finite _root_.Set.Finite _root_.Module.Finite

/-! ### Flatness -/

end CutOutIdeals

/-!
## The flat projective closure of a dense family of theta points

A map to projective space is a line bundle `New.LineBundle` with `New.LineBundle.IsLinearSystem`.
Its transition functions `transition i j` are the ratios of coordinates `s j / s i` on the chart
`opens i`. `New.LineBundle.IsHomogeneousCoords` gives the homogeneous coordinates of a point.
`New.IsSeparatingFamily ξ` adds to `New.IsDenseFamily ξ` that the scheme is reduced.
-/

end New.Variety.ThetaNull

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AdelicFrames
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

end New

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n]
  {β : Matrix n n E} (x : GL n (𝔸f E)) (z : GL n E) (J : Matrix n n ℂ)

/-! ### Reflections and the signature condition -/

/-- Changing the form `β` to `zᴴ β z`, for `z` in `GL_n(E)`, corresponds to multiplying the frame by
`z` on the left. -/
lemma IsFrameFor.conj_iff : IsFrameFor (zᴴ * β * z.val) x ↔ IsFrameFor β (toFinGL z * x) := by
  -- `↓`: the rule must fire before `simp` pushes `map` through `ᴴ`.
  simp [IsFrameFor, ↓map_conjTranspose_mul_mul, mul_assoc]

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

/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`New.Variety.RealVectors E n` onto a complex vector space.

* `New.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

/-! ## Linear maps to the adelic torsion module -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### The Fock space and its operators -/

/-! ### Differentiating the Heisenberg action -/

/-! ### The polynomial vectors -/

attribute [local semireducible] _root_.GRHReadable.New.Fock.polyVector in
/-- For v in ℂ^ι and a polynomial P with Fock vector v_P = `New.Fock.polyVector` ε P, the curve
t ↦ `New.Fock.realHeisenbergOp`(tv)v_P (t real) has derivative at t = 0 equal to the Fock vector of
the polynomial `New.Fock.heisenbergDeriv` ε v P = Σᵢ (conj(ζᵢ(v))·XᵢP − ζᵢ(v)·∂P/∂Xᵢ), where
ζ = `holomorphicCoord ε`. Here `realHeisenbergOp x` is the Heisenberg operator on the Fock space
sending c to z ↦ β(x,z)c(z − x), with β the bicharacter of `realHeisenberg ε`. -/
lemma hasDerivAt_realHeisenbergOp (v : ι → ℂ) (P : MvPolynomial ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ realHeisenbergOp (t • v) (polyVector ε P)) (heisenbergDeriv ε v P) 0 :=
  (exists_hasDerivAt_realHeisenbergOp (P := P) v (Subtype.prop (polyVector ε P))).choose_spec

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

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.Function _root_.Fintype

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε}
  {ι₁ ι₂ T : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype T]
  [DecidableEq T] {ε₁ ε₂} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (u : T → USign ε)
  (v : T → fockSpace ε)

attribute [local simp] _root_.GRHReadable.New.Fock.pi_normalizedVolume
/-- The product of the Fock vectors of the `P τ` is the Fock vector of their product, `P τ` being
written in the variables of the block `τ`. -/
lemma piTensor_polyVector (P : T → MvPolynomial ι ℂ) :
    piTensor (fun τ : T ↦ polyVector ε (P τ)) = ∏ τ : T, rename (τ, ·) (P τ) := by
  ext x
  simp [holomorphicCoord_eq, realVac, dotProduct, prod_mul_distrib, eval_rename, sum_prod_type,
    ← exp_sum, ← sum_div, comp_def]

end FockTensor

end New.Fock

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.WeightedNorms
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moments on Fock space, approximation by polynomial vectors, bounds for functionals

The Fock space `New.Fock.fockSpace` consists of functions on ℂ^ι reproduced by the Gaussian. This
file defines weighted L¹ norms ∫ (1 + ‖y‖)^N |v y| dy on it, with values in [0, ∞], and proves
growth estimates that justify integrals and limits at the real places. Vectors whose moments are all
finite are approximated in all these norms by polynomial vectors. A functional controlled by its
differences under short Heisenberg translations is then bounded by moments.

## Main definitions and results

* `New.Fock.fockMoment`: the weighted L¹ norm ∫ (1 + ‖y‖)^N |v y| dy, with values in [0, ∞];
  `New.Exchange.IsSchwartzVector`: all these norms are finite (a Schwartz vector).
* `New.Fock.fockMoment_realHeisenbergOp_le`, `New.Fock.fockMoment_realWeil_le`,
  `New.Fock.fockMoment_integral_le`: bounds under the Heisenberg translations
  `New.Fock.realHeisenbergOp`, the Weil representation `New.Fock.realWeil`, and integrals of
  vectors.
* `New.Fock.fockMoment_polyVector_ne_top`, `New.Fock.exists_tendsto_fockMoment`: the vectors
  polynomial times Gaussian (`New.Fock.polyVector`) have finite norms, and approximate in all norms
  at once every vector whose norms are finite.
* `New.Fock.exists_norm_realHeisenbergOp_polyVector_le`: for a functional ℓ controlled by its
  differences under translations of size at most t ≤ 1, the value at the translate by z of a
  polynomial vector is at most C ‖ℓ‖ tᴺ (1 + ‖z‖)ᴺ.
* `New.Fock.exists_enorm_le_mul_fockMoment_of_norm_sub_le`: the bound ‖ℓ v‖ ≤ C ‖ℓ‖ tᴺ times the
  N-th moment of v, for every vector v.

Notions from other files:
* `New.Fock.fockSpace`: the Fock space of integrable functions c on ℂ^ι with c(x) = ∫ c(y) β(y,x)
  e(x−y) dy, where e is the Gaussian exp(−|x|²/2), under the L¹ norm.
* `New.Fock.realHeisenberg`: For signs ε, the Heisenberg datum on ℂ^ι given by the continuous
  unit-modulus bicharacter β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx).
* `New.Fock.realHeisenbergOp` y: the Heisenberg translation c ↦ (z ↦ β(y,z) c(z − y)) on the Fock
  space.
* `New.Fock.vacVector`: the Gaussian `New.Fock.realVac` as a vector of the Fock space.
* `New.Fock.holomorphicCoord` ε x: the holomorphic coordinates of x, x̄ᵢ where εᵢ = 1 and xᵢ
  otherwise.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

/-!
## Moments, Schwartz vectors and polynomial approximation

The common device: a vector v is the integral of the translates of the vacuum weighted by v.
-/

namespace New.Fock

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Matrix.Norms.Operator _root_.Complex _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Real

variable {ι : Type _} [Fintype ι] [DecidableEq ι]
  {ε : ι → ℤˣ} (N : ℕ) (c : ℂ) (v : fockSpace ε)
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {F : Y → fockSpace ε}

/-! ### The weighted norms -/

variable {v}

/-! ### Functionals, polynomial vectors and integrals -/

/-! ### Approximation by polynomial vectors -/

/-! ### The Weil representation -/

omit [DecidableEq ι] in
/-- For the sup norms on vectors and the induced operator norm on matrices,
`1 + ‖A y‖ ≤ (1 + ‖A‖) (1 + ‖y‖)`. -/
lemma one_add_enorm_mulVec_le {p : Type*} [Fintype p] (A : Matrix ι p ℂ) (y : p → ℂ) :
    1 + ‖A *ᵥ y‖ₑ ≤ (1 + ‖A‖ₑ) * (1 + ‖y‖ₑ) := by
  grw [enorm_eq_nnnorm, linfty_opNNNorm_mulVec, mul_one_add, ENNReal.coe_mul]
  bound

end New.Fock

/-!
## Bounds for functionals controlled by short differences

The hypothesis: ℓ is a bounded functional whose values are controlled by its differences under
Heisenberg translations `New.Fock.realHeisenbergOp` of size at most t.
-/

section MomentDifference

open _root_.Complex _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Matrix _root_.Matrix

/-- The derivative of a translate of a polynomial vector along a line. Let `ρ` be the Heisenberg
translation `realHeisenbergOp` and `v_P = polyVector ε P` the product of a polynomial and the
Gaussian. For `y`, `z` in `ℂ^ι`, the curve `s ↦ ρ(s y) ρ(z) v_P` has the derivative
`ρ(s y) ρ(z) v_Q` with `Q = κ P + heisenbergDeriv ε y P`. Here `heisenbergDeriv ε y` is the
derivative of `ρ(s y)` at `0` on polynomials, and `κ = z* ε y - y* ε z`, with `ε` the diagonal
matrix of signs, comes from commuting `ρ(s y)` with `ρ(z)`. -/
lemma New.Fock.hasDerivAt_realHeisenbergOp_realHeisenbergOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (y z : ι → ℂ) (P : MvPolynomial ι ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ realHeisenbergOp (r • y) (realHeisenbergOp z (polyVector ε P)))
      (realHeisenbergOp (s • y) (realHeisenbergOp z (polyVector ε
        ((star z ⬝ᵥ signMatrix ε *ᵥ y - star y ⬝ᵥ signMatrix ε *ᵥ z) • P + heisenbergDeriv ε y P))))
      s := by
  -- Along a line `ρ` is a homomorphism, so it is enough to differentiate at `0`, where
  -- `ρ(r y) ρ(z) = exp (r κ) ρ(z) ρ(r y)`.
  set κ : ℂ := star z ⬝ᵥ signMatrix ε *ᵥ y - star y ⬝ᵥ signMatrix ε *ᵥ z with hκ
  have h_comm (r : ℝ) (v : fockSpace ε) :
      realHeisenbergOp (r • y) (realHeisenbergOp z v) = exp (r * κ) • realHeisenbergOp z
        (realHeisenbergOp (r • y) v) := by
    have h_phase : (realHeisenberg ε).β (r • y) z = exp (r * κ) * (realHeisenberg ε).β z
      (r • y) := by
      simp only [realHeisenberg, ← exp_add, hκ, star_smul, star_trivial, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, real_smul]
      congr 1
      ring
    rw [Heisenberg.Rep.mul, Heisenberg.Rep.mul, h_phase, mul_smul, add_comm]
  have h_line (r : ℝ) (v : fockSpace ε) :
      realHeisenbergOp (r • y) v = realHeisenbergOp (s • y) (realHeisenbergOp ((r - s) • y) v) := by
    have h_phase : (realHeisenberg ε).β (s • y) ((r - s) • y) = 1 := by
      simp only [realHeisenberg, star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_comm s, sub_self, zero_div, exp_zero]
    rw [Heisenberg.Rep.mul, h_phase, one_smul, ← add_smul, add_sub_cancel]
  have h_exp : HasDerivAt (fun r : ℝ ↦ exp (r * κ)) κ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const κ).cexp
  have h_zero : HasDerivAt (fun r : ℝ ↦ realHeisenbergOp (r • y)
    (realHeisenbergOp z (polyVector ε P)))
      (realHeisenbergOp z (polyVector ε (κ • P + heisenbergDeriv ε y P))) 0 := by
    simp only [h_comm]
    simpa [add_comm] using
      h_exp.fun_smul ((hasDerivAt_realHeisenbergOp y P).map_clm (realHeisenbergOp z))
  rw [funext fun r : ℝ ↦ h_line r (realHeisenbergOp z (polyVector ε P))]
  exact (HasDerivAt.comp_sub_const s s (by rwa [sub_self])).map_clm (realHeisenbergOp (s • y))

/-- Each derivative gains a factor `t` and costs a factor `1 + ‖z‖`. For each `N` and polynomial `P`
there is `C` as follows. Let `0 ≤ t ≤ 1`, and let `ℓ` be a bounded functional on the Fock space such
that, for every `f`, a bound for all `‖ℓ f - ℓ (ρ(y) f)‖` with `‖y‖ ≤ t` bounds `‖ℓ f‖`; here `ρ` is
the Heisenberg translation `realHeisenbergOp`. Then `‖ℓ (ρ(z) v_P)‖ ≤ C ‖ℓ‖ t ^ N (1 + ‖z‖) ^ N` for
all `z`, where `v_P = polyVector ε P` is the product of `P` and the Gaussian. -/
lemma New.Fock.exists_norm_realHeisenbergOp_polyVector_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (N : ℕ) (P : MvPolynomial ι ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ℓ : fockSpace ε →L[ℂ] ℂ), 0 ≤ t → t ≤ 1 →
      (∀ (f : fockSpace ε) (B : ℝ),
        (∀ y : ι → ℂ, ‖y‖ ≤ t → ‖ℓ f - ℓ (realHeisenbergOp y f)‖ ≤ B) → ‖ℓ f‖ ≤ B) →
      ∀ z : ι → ℂ, ‖ℓ (realHeisenbergOp z (polyVector ε P))‖ ≤ C * ‖ℓ‖ * t ^ N * (1 + ‖z‖) ^ N := by
  -- A difference is at most the supremum of the derivative along the segment from `0` to `y`. The
  -- derivative is `ℓ` at translates of polynomial vectors, with coefficients `O(t (1 + ‖z‖))`.
  induction N generalizing P with
  | zero =>
    refine ⟨‖polyVector ε P‖, norm_nonneg _, fun t ℓ _ _ _ z ↦ ?_⟩
    simpa [mul_comm, Heisenberg.Rep.norm_map] using
      ℓ.le_opNorm (realHeisenbergOp z (polyVector ε P))
  | succ N ih =>
    choose C hC h_bound using ih
    let D : ℝ := ∑ i : ι, (2 * C P + C (raiseOp ε i P) + C (lowerOp ε i P))
    have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ by
      linarith [hC P, hC (raiseOp ε i P), hC (lowerOp ε i P)]
    refine ⟨D * 2 ^ N, by positivity, fun t ℓ ht ht_le hℓ z ↦ hℓ _ _ fun y hy ↦ ?_⟩
    -- On the segment, `ρ(s y) ρ(z)` is a phase times a translation of size at most `1 + ‖z‖`.
    let m : ℝ := ‖ℓ‖ * t ^ N * (2 * (1 + ‖z‖)) ^ N
    have h_shift (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) (Q : MvPolynomial ι ℂ) :
        ‖ℓ (realHeisenbergOp (s • y) (realHeisenbergOp z (polyVector ε Q)))‖ ≤ C Q * m := by
      have h_norm : 1 + ‖s • y + z‖ ≤ 2 * (1 + ‖z‖) := by
        grw [norm_add_le, norm_smul, Real.norm_of_nonneg hs.1, hs.2, hy, ht_le]
        linarith [norm_nonneg z]
      rw [Heisenberg.Rep.mul, map_smul, norm_smul, Heisenberg.norm_eq_one, one_mul]
      grw [h_bound Q t ℓ ht ht_le hℓ, h_norm]
      · exact le_of_eq (by ring)
      · positivity [hC Q]
    -- The polynomial in the derivative, coordinate by coordinate.
    let κ : ℂ := star z ⬝ᵥ signMatrix ε *ᵥ y - star y ⬝ᵥ signMatrix ε *ᵥ z
    let c (i : ι) : ℂ := star (z i) * (ε i * y i) - star (y i) * (ε i * z i)
    have h_sum : κ • P + heisenbergDeriv ε y P = ∑ i : ι,
        (c i • P + y i • raiseOp ε i P - star (y i * ε i) • lowerOp ε i P) := by
      simp [κ, c, heisenbergDeriv, dotProduct, signMatrix, Matrix.mulVec_diagonal,
        ← Finset.sum_sub_distrib, Finset.sum_smul, ← Finset.sum_add_distrib, add_sub_assoc]
    have hy_i (i : ι) : ‖y i‖ ≤ t * (1 + ‖z‖) :=
      ((norm_le_pi_norm y i).trans hy).trans (le_mul_of_one_le_right ht (by simp))
    have h_sign (i : ι) : ‖(ε i : ℂ)‖ = 1 := by simp [abs_unit_intCast]
    have hc (i : ι) : ‖c i‖ ≤ 2 * (t * (1 + ‖z‖)) := by
      have h_term : ‖y i‖ * ‖z i‖ ≤ t * (1 + ‖z‖) := by
        grw [norm_le_pi_norm y, hy, norm_le_pi_norm z, ← le_add_of_nonneg_left zero_le_one]
      grw [norm_sub_le]
      simp only [norm_mul, norm_star, h_sign, one_mul]
      linarith
    have h_deriv (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
        ‖ℓ (realHeisenbergOp (s • y) (realHeisenbergOp z
          (polyVector ε (κ • P + heisenbergDeriv ε y P))))‖ ≤
          D * m * (t * (1 + ‖z‖)) := by
      simp only [h_sum, map_sum, map_sub, map_add, map_smul, D, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ ↦ ?_
      have h_star : ‖star (y i * ε i)‖ = ‖y i‖ := by rw [norm_star, norm_mul, h_sign, mul_one]
      -- Each of the three terms is a coefficient times a value bounded by `h_shift`.
      grw [norm_sub_le, norm_add_le]
      simp only [norm_smul, h_star]
      grw [hc, hy_i, h_shift s hs, h_shift s hs, h_shift s hs]
      exact le_of_eq (by ring)
    have h_mean_value := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s _ ↦ ((hasDerivAt_realHeisenbergOp_realHeisenbergOp y z P s).map_clm
        ℓ).hasDerivWithinAt) h_deriv
    calc ‖ℓ (realHeisenbergOp z (polyVector ε P)) -
           ℓ (realHeisenbergOp y (realHeisenbergOp z (polyVector ε P)))‖
      _ ≤ D * m * (t * (1 + ‖z‖)) := by simpa [norm_sub_rev] using h_mean_value
      _ = D * 2 ^ N * ‖ℓ‖ * t ^ (N + 1) * (1 + ‖z‖) ^ (N + 1) := by
        simp only [m, mul_pow]
        ring

end MomentDifference
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Divisibility.NullFrames
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The change of directions

This file gives matrices over the integers of `ℂ_p`, one for each place and height, that change
given directions. For a divisor `π` of `p`, the pairings `∑ β_a ^ p ^ e * β'_a` of new directions at
a place and at its partner become divisible by `π`, apart from the exempt pairs of heights, which
involve a marked place. The valuations of the determinants, one for each column, add up to at most
the deduction: `v(π)` times the sum of the numbers `New.deductionTerm`.

## Main definitions and results

* `New.deductionTerm`: the term of the deduction for a place, a partner and an exponent `e`.
* `New.CongruenceChoice`, `New.exists_congruenceChoice_cost_eq_and_covers`: which congruences are
  imposed for a place and a partner; a choice of cost `New.deductionTerm` covers the pairs of
  heights that are not exempt (`New.IsExemptPair`).
* `New.newDirection`, `New.exists_newDirection_dvd`: integral changes of direction at each place
  and height that make the pairings that are not exempt divisible by `π`, and whose determinants
  cost at most the deduction.

Notions from other files:
* `New.valRingCp p`: the integers of `ℂ_p`.
-/

/-!
## Changing the directions

Finitely many congruences on the rows of one matrix are met by elimination, at the price of the
product of the moduli.
-/

section NullFrames

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix

/-- **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let
`y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. There are square matrices `g τ h`,
one for each place and height, such that the new directions `newDirection g y τ h k a = ∑ k' : Fin
h, g τ h k k' * y τ a k'` have two properties. First, for `e ∈ S`, the pairing
`∑ a, β a ^ p ^ e * β' a` of a new direction `β` of height `h` at `τ` with a new direction `β'` of
height `h'` at the partner `pr e τ` is divisible by `π`, unless the pair of heights is exempt.
Second, the determinants of the `g τ h`, one for each of the `κ τ h` columns of height `h < N`, have
total valuation at most `v(π)` times the sum of `deductionTerm` over `e ∈ S` and places `τ`. -/
lemma New.exists_newDirection_dvd {p : ℕ} [Fact p.Prime] {Φ n : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype n] {π : valRingCp p} (hπ : π ∣ p) (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  -- A pairing from `σ` to `pr e σ` is made divisible by congruences on the rows of `g`, either at
  -- `σ` modulo a `p ^ e`-th root of `π` or at `pr e σ` modulo `π`. The forms depend on `y` only,
  -- so all congruences on one matrix are collected and imposed together.
  have exists_root (e : ℕ) (x : valRingCp p) : ∃ r : valRingCp p, r ^ p ^ e = x :=
    (Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).exists_pow_eq (p ^ e) x
  choose root h_root using exists_root
  have exists_choice (e : ℕ) (σ : Φ) : ∃ c : CongruenceChoice,
      c.cost p e N (κ σ) (κ (pr e σ)) = deductionTerm p κ N marked σ (pr e σ) e ∧
      ∀ h h' : ℕ, ¬IsExemptPair marked σ (pr e σ) h h' → c.Covers h h' :=
    exists_congruenceChoice_cost_eq_and_covers p κ N marked σ (pr e σ) e
  choose c cost_eq cover using exists_choice
  let α (τ : Φ) (h : ℕ) : S × Φ × PairingSide × Option (Fin h) → valRingCp p :=
    congruenceModulus pr S (fun e : ℕ ↦ root e π) c τ h
  -- The forms on these rows: the pairing with direction `0` at the other place, or a single entry.
  let A (τ : Φ) (h : ℕ) : S × Φ × PairingSide × Option (Fin h) → Fin h → valRingCp p
    | (e, σ, .source, none) => fun k ↦ ∑ a : n, root e (y (pr e σ) a 0) * y τ a k
    | (e, σ, .partner, none) => fun k ↦ ∑ a : n, y σ a 0 ^ p ^ (e : ℕ) * y τ a k
    | (_, _, _, some l) => Pi.single l 1
  have exists_matrix (τ : Φ) (h : ℕ) : ∃ g : Matrix (Fin h) (Fin h) (valRingCp p),
      g.det ∣ ∏ i, α τ h i ∧ ∀ i ∈ univ, ∀ k : Fin h, α τ h i ∣ (g *ᵥ A τ h i) k :=
    exists_det_dvd_prod_and_dvd_mulVec univ (A τ h) (α τ h)
  choose g det_dvd row_dvd using exists_matrix
  refine ⟨g, fun e he τ h k h' k' not_exempt ↦ ?_, ?_⟩
  · let β : n → valRingCp p := newDirection g y τ h k
    let β' : n → valRingCp p := newDirection g y (pr e τ) h' k'
    change π ∣ ∑ a : n, β a ^ p ^ e * β' a
    have source_dvd (form : Option (Fin h)) (h_imposed : (c e τ).imposes h .source form) :
        root e π ∣ g τ h k ⬝ᵥ A τ h (⟨e, he⟩, τ, .source, form) := by
      simpa [α, congruenceModulus, PairingSide.place, PairingSide.rootExponent, h_imposed,
        mulVec] using row_dvd τ h (⟨e, he⟩, τ, .source, form) (mem_univ _) k
    have partner_dvd (form : Option (Fin h')) (h_imposed : (c e τ).imposes h' .partner form) :
        π ∣ g (pr e τ) h' k' ⬝ᵥ A (pr e τ) h' (⟨e, he⟩, τ, .partner, form) := by
      have h_root_zero : root 0 π = π := by simpa using h_root 0 π
      simpa [α, congruenceModulus, PairingSide.place, PairingSide.rootExponent, h_imposed,
        h_root_zero, mulVec] using row_dvd (pr e τ) h' (⟨e, he⟩, τ, .partner, form) (mem_univ _) k'
    obtain ⟨h_imposed, rfl⟩ | h_imposed | ⟨h_imposed, rfl⟩ | h_imposed :=
      cover e τ h h' not_exempt
    · -- `β` is a multiple of the first direction at `τ`, and `π` divides its pairing with `β'`.
      have h_pair : π ∣ ∑ a, y τ a 0 ^ p ^ e * β' a := by
        simpa only [A, β', newDirection, dotProduct_sum_mul] using partner_dvd none h_imposed
      have h_factor : ∑ a, β a ^ p ^ e * β' a =
          g τ 1 k 0 ^ p ^ e * ∑ a, y τ a 0 ^ p ^ e * β' a := by
        simp [β, newDirection, dotProduct, mul_pow, mul_sum, mul_assoc]
      simpa only [h_factor] using h_pair.mul_left _
    · -- All entries of the row at the partner are divisible by `π`, hence so is `β'`.
      have h_entry (j : Fin h') : π ∣ g (pr e τ) h' k' j := by
        simpa [A] using partner_dvd (some j) h_imposed
      have h_direction (a : n) : π ∣ β' a := by
        simpa only [β', newDirection, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _
      exact dvd_sum fun a _ ↦ (h_direction a).mul_left _
    · -- `β'` is a multiple of the first direction at the partner, and its pairing with `β` is
      -- divisible by `π` through one congruence modulo the root of `π`.
      have h_form : root e π ∣ ∑ a, root e (y (pr e τ) a 0) * β a := by
        simpa only [A, β, newDirection, dotProduct_sum_mul] using source_dvd none h_imposed
      have h_pair : π ∣ ∑ a, β a ^ p ^ e * y (pr e τ) a 0 :=
        dvd_sum_pow_mul_of_root_dvd hπ (h_root e) h_form
      have h_factor : ∑ a, β a ^ p ^ e * β' a =
          g (pr e τ) 1 k' 0 * ∑ a, β a ^ p ^ e * y (pr e τ) a 0 := by
        simp [β', newDirection, dotProduct, mul_sum, mul_left_comm]
      simpa only [h_factor] using h_pair.mul_left _
    · -- All entries of the row at `τ` are divisible by the root of `π`, hence so is `β`.
      have h_entry (j : Fin h) : root e π ∣ g τ h k j := by
        simpa [A] using source_dvd (some j) h_imposed
      have h_direction (a : n) : root e π ∣ β a := by
        simpa only [β, newDirection, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _
      have h_pow (a : n) : π ∣ β a ^ p ^ e := by
        simpa only [h_root] using pow_dvd_pow_of_dvd (h_direction a) (p ^ e)
      exact dvd_sum fun a _ ↦ (h_pow a).mul_right _
  · -- The cost: `det (g τ h)` divides the product of the moduli, whose norm is known.
    calc ‖π‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e
        = ∏ τ : Φ, ∏ h : Fin N, ‖∏ i, α τ h i‖ ^ κ τ h := by
          simp only [← cost_eq]
          exact norm_rpow_sum_cost_eq_prod_congruenceModulus pr S N κ (fun e : ℕ ↦ h_root e π) c
      _ ≤ ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
        gcongr with τ _ h
        exact dvd_iff_norm_le.1 (det_dvd τ h)

end NullFrames
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.FieldsAndPlaces
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The parameters q₀ and d, the field E = K(ζ), its infinite places and its roots of unity

Fix a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. Let `K = ℚ(√-d)`, and let
`E = K(ζ)` with `ζ` of order `q₁ = q₀ * towerDeg s`. The file counts the places, describes how they
act on `ζ`, shows that every root of unity of `E` is a power of `ζ`, and writes norms from `E` to
`K` as products over the embeddings `Φ v`. In the comments `c = ⌊log₃ s⌋ + 5`, so that
`towerDeg s = 3^c 2^s`, `φ` is Euler's totient function, and `P.Φ s` is the type of infinite places
of `E`.

## Main definitions and results

* `New.Parameters`: a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. Then `d ≡ 7 mod 8`
  and `(p / d) = 1` for each prime `p ∣ q₁` (`New.Parameters.chiK_eq_one_of_dvd`).
* `New.Parameters.irreducible_cyclotomic`: the cyclotomic polynomial of order `q₁` is irreducible
  over `K`, so `Gal(E/K) = (ℤ/q₁)ˣ`. `E` embeds in `ℚ(ζ_{q₁ d})`, hence is abelian over `ℚ`.
* `New.Parameters.galOfPlace`, `New.Parameters.placeMulEquiv`: the infinite places of `E` form a
  group, identified with `Gal(E/K)` and `(ℤ/q₁)ˣ`. Composing a fixed embedding of `E` in `ℂ` over
  `K` with these automorphisms gives one embedding for each infinite place, the CM type of `E`.
* `New.Parameters.numInfPlaces_E`, `New.Parameters.card_placeClass_eq_one_eq_towerDeg`: there are
  `towerDeg s * φ(q₀)` places, `towerDeg s` of them of class `1` modulo `q₀`; this rests on
  `cyclotomic q₁ = (cyclotomic q₀)(X ^ towerDeg s)` (`New.Parameters.expand_towerDeg_cyclotomic`).
* `New.Parameters.exists_zeta_pow_eq`: every root of unity of `E` is a power of `ζ`.
* `New.Parameters.prod_phi_eq_norm`: the product of the images of `y` under the `K`-embeddings `Φ v`
  of `E` in `ℂ` is the norm of `y` from `E` to `K`.

The basic facts on the field `E` are proved in `Lib` or in
`New.Derivatives.Field.PrimeDecomposition`:
* the ring of integers: `New.Parameters.adjoin_betaKInE_zetaInt_eq_top`, in the latter file;
* the different of `E` over its real subfield and the places fixed by conjugation:
  `New.differentIdeal_eq_top_of_add_star_eq_one`, `New.two_notMem_of_star_eq` and
  `New.exists_sq_eq_q_of_star_eq` in `Lib`, `New.Parameters.natCast_eq_neg_one_of_star_eq` in the
  latter file.

Notions from other files:
* `New.chiK d` is the Legendre symbol `(· / d)`, the character of `ℚ(√-d)` for `d ≡ 3 mod 4`.
* `New.CMType E` is a choice, for each infinite place of the CM field `E`, of an embedding in `ℂ`
  that induces it; `Φ v` is the embedding chosen at `v`.
-/

noncomputable section

/-!
## The parameters q₀, d, the field E and its group Φ of infinite places

* `New.Parameters.q₂` and `New.Parameters.bigOmega`: the number `(q₀ d) ^ (s + 6)`, and a real
  constant built from `L'/L(1, χ_K)` and the root discriminant of `E`.
-/

section Parameters

open _root_.NumberField _root_.Polynomial _root_.IsCyclotomicExtension _root_.jacobiSym _root_.NumberField.InfinitePlace _root_.IsAlgClosed _root_.Polynomial.cyclotomic _root_.NeZero _root_.IsMulCommutative

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

/-! ### The fields `K` and `E` -/

/-- The real number exp(γ − Re L′/L(1, χ_K))·2π/rd_E, with γ Euler's constant and rd_E the
root discriminant of E. -/
def bigOmega : ℝ := Real.exp (chowlaSelbergConst P.d) * (2 * Real.pi / rootDiscr (P.E s))

/-! ### The infinite places of `E` as a group -/

end New.Parameters

end Parameters

/-!
## The order of Φ, classes of places and the action on roots of unity

`New.Parameters.placeClass` is the class of a place modulo a divisor of `q₁`, and
`New.Parameters.placeOfInt` is the place named by an integer prime to `q₁` (the identity for other
integers).

* `New.Parameters.galOfPlace_zeta`, `New.Parameters.galOfPlace_placeOfInt_zeta`: a place acts on `ζ`
  by raising it to the power that names it.
-/

/-! ## Roots of unity of E and norms to K -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.DefectCount
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The dimension of the forms of bounded defect

Let `T` be a Frobenius cycle (`New.FrobeniusCycle`) over a field `K` of characteristic `p`, with
`P = T.P` and `q = T.q = P ^ N`. Exponents are indexed by `(b, s) ∈ Fin k × ZMod N`, and `s` is
called the letter. The defect of an exponent `β` at the letter `i` along the root `(a, a')` is the
linear form `∑ x, T.defectWeight i a a' x * β x`. Pieri's inequalities say that the defects along
the simple roots `(b, b + 1)` are at most `0`.

The forms whose translates by a Levi subgroup with two blocks have bounded defect along the root
between the blocks are counted by flags and lattice points. One substitutes `x ^ m` for the
variables, `m` a power of `q`, and multiplies by one monomial for each class of exponents modulo
`m`. Give the variable `(b, s)` the height `b` for even `s` and `-b` for odd `s`. Among the terms of
all translates of the resulting polynomial by the Levi subgroup, one of least height has defect at
most `0` along the other simple roots, and it occurs in the translate by a representative of a flag,
that is, of a coset of the lower Iwahori subgroup. A shift by an integral vector moves its exponent,
divided by `m`, into the cone of Pieri's inequalities. As `m` grows, the count of these exponents
becomes the volume of the cone cut by a slab, and the share of the cone in a slab is the inverse of
the number of all flags.

## Main definitions and results

* `New.FrobeniusCycle.defectCone`: the real vectors of bounded defect along the simple roots.
* `New.powerPacking`: a family of forms in the `m`-th powers of the variables, packed into one
  polynomial.
* `New.FrobeniusCycle.exists_finrank_defectConditions_le_volume`: the dimension of the forms of
  bounded defect is at most a number of flags times the volume of the part of a slab in which
  Pieri's inequalities hold.
* `New.FrobeniusCycle.index_mul_finrank_defectConditions_le`: in large degree, the parahoric index
  times the dimension of the forms of bounded defect is at most `1 + θ` times the number of
  exponents.

Notions from other files:
* `New.parahoric`: The parahoric subgroup of a labelling τ: matrices in GL_k(W), W local, whose
  (i,j) entry lies in the maximal ideal whenever τ(i) < τ(j).
* `New.FrobeniusCycle.defectConditions`: The forms F such that, for every g block diagonal with
  blocks of sizes a', k − a' and every β of defect above h along (a, a') at some letter, the
  coefficient of g·F at β lies in a given ideal I. In this file I = ⊥.
* `levi W (twoBlock k r)`: The block diagonal matrices with blocks r and k − r.
* `degreeSlab k D`: The real vectors β ≥ 0 whose degree ∑_b β(b,s) in each letter s lies in [D
  s − 1, D s].

## Notation

In the count, `m = q ^ j` is a power of `q`. As matrices act transposed, the lower Iwahori subgroup
is used.

## Relation to the literature

Volumes of interlacing regions, Frobenius amplification and counting by leading terms along flags
are known in the literature. Related work: Forrester–Zhang, Corank-1 projections and the randomised
Horn problem, 2021 (after Dixon, 1905; Anderson, 1991); Bombieri, Counting points on curves over
finite fields, Sém. Bourbaki 430, 1973; Okounkov, Brunn–Minkowski inequality for multiplicities,
1996.
-/

/-!
## Forms of bounded defect: flags times the volume of a cone

The lower Iwahori subgroup is `parahoric W Fin.val`.
-/

section FlagsAndVolume

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype _root_.Finsupp _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.Filter

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

/-- Over a local ring `W` with finite residue field, the parahoric subgroup of `GL_k(W)` of every
labelling `τ` has finite index. -/
instance instFiniteIndexGeneralLinearGroupFinParahoricOfFiniteResidueField [Finite (IsLocalRing.ResidueField W)] (τ : Fin k → ℕ) :
    (parahoric (k := k) W τ).FiniteIndex :=
  finiteIndex_of_le (ker_le_comap (GeneralLinearGroup.map (IsLocalRing.residue W)) _)

/-- Bound for the number of full flags over a finite field `K` with `q` elements: the index of the
subgroup of lower triangular matrices in `GL_k(K)` is at most `∏ (q ^ (l + 1) - 1) / (q - 1)` over
`l < k`. -/
lemma index_borel_le [Finite K] :
    (parabolic (R := K) (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))).index ≤
      ∏ l : Fin k, ((Nat.card K : ℝ) ^ (l.val + 1) - 1) / (Nat.card K - 1) := by
  -- A unit on the diagonal and `i` free entries left of it, in each row `i`, give
  -- `∏ (q - 1) q ^ i` elements of `B`. Divide `#GL = ∏ q ^ i (q ^ (i + 1) - 1)` by this number.
  set B : Subgroup (GL (Fin k) K) := parabolic (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))
  set q : ℝ := (Nat.card K : ℝ)
  let Rows : Type := ∀ i : Fin k, Kˣ × (Set.Iio i → K)
  let low (x : Rows) : Matrix (Fin k) (Fin k) K :=
    of fun i j ↦ if i < j then 0 else if h : j < i then (x i).2 ⟨j, h⟩ else (x i).1
  have det_low (x : Rows) : (low x).det ≠ 0 := by
    simp +contextual [low, BlockTriangular, det_of_isLowerTriangular, univ.prod_eq_zero_iff]
  let f (x : Rows) : B := ⟨.mkOfDetNeZero _ (det_low x), fun _ _ hij ↦ ite_eq_left hij⟩
  have f_inj : f.Injective := by
    intro x y hxy
    have h_low : low x = low y :=
      congrArg (fun g : B ↦ ((g : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)) hxy
    ext i j
    · simpa [low] using congrFun₂ h_low i i
    · simpa [low, Set.mem_Iio.1 j.2, (Set.mem_Iio.1 j.2).not_gt] using congrFun₂ h_low i j
  have h_card : (B.index : ℝ) * Nat.card Rows ≤ Nat.card (GL (Fin k) K) :=
    mod_cast (mul_le_mul_right (card_le_card_of_injective f f_inj) _).trans B.index_mul_card.le
  have hq : 1 < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have h_rows : (Nat.card Rows : ℝ) = ∏ i : Fin k, (q - 1) * q ^ i.val := by
    simp [Rows, q, Nat.card_pi, Nat.card_units]
  have h_GL : (Nat.card (GL (Fin k) K) : ℝ) = ∏ i : Fin k, q ^ i.val * (q ^ (i.val + 1) - 1) := by
    simp [q, card_GL_eq_prod, prod_range]
  have h_pos : 0 < ∏ i : Fin k, (q - 1) * q ^ i.val :=
    prod_pos fun i _ ↦ mul_pos (sub_pos.2 hq) (pow_pos (one_pos.trans hq) _)
  refine le_of_mul_le_mul_right ?_ h_pos
  calc (B.index : ℝ) * ∏ i : Fin k, (q - 1) * q ^ i.val
      ≤ ∏ i : Fin k, q ^ i.val * (q ^ (i.val + 1) - 1) := by rwa [h_rows, h_GL] at h_card
    _ = (∏ l : Fin k, (q ^ (l.val + 1) - 1) / (q - 1)) * ∏ i : Fin k, (q - 1) * q ^ i.val := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by field [(sub_pos.2 hq).ne']

/-! ### Powers -/

/-! ### Least height -/

/-! ### The shift -/

/-! ### The count -/

end New

end FlagsAndVolume

/-! ## The volume of a slab and the dimension of the forms of bounded defect -/

section BoundedDefect

open _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

/-- The slab of nonnegative vectors in `ℝ ^ (n + 1)` with sum in `[d - 1, d]`, where `d ≤ D`, has
volume at most `|Dⁿ / n!|`. -/
lemma volume_sum_mem_Icc_le {n : ℕ} {d D : ℝ} (hd : d ≤ D) :
    volume {y : Fin n.succ → ℝ | (∀ b : Fin n.succ, 0 ≤ y b) ∧ univ.sum y ∈ Set.Icc (d - 1) d} ≤
      ‖D ^ n / n !‖ₑ := by
  -- Slice along the first coordinate `x`. A nonempty slice has `0 ≤ x ≤ D` and lies in the slab
  -- for `d - x ≤ D - x`; integrating `(D - x) ^ n / n !` gives `D ^ (n + 1) / (n + 1)!`.
  induction n generalizing d D with
  | zero =>
    refine (measure_mono (t := Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (d - 1) d) fun y hy ↦ by
      simpa [Set.pi] using hy.right).trans ?_
    simp [volume_pi_pi, -Set.pi_univ_Icc]
  | succ n ih =>
    set S : Set (Fin (n + 1).succ → ℝ) :=
      {y | (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (d - 1) d}
    let slice (x : ℝ) : Set (Fin n.succ → ℝ) := {y : Fin n.succ → ℝ | Fin.cons x y ∈ S}
    have mem_slice (x : ℝ) (y : Fin n.succ → ℝ) :
        y ∈ slice x ↔ 0 ≤ x ∧ (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (d - x - 1) (d - x) := by
      simp [slice, S, Fin.sum_cons, Fin.forall_fin_succ (n := n.succ)]
      grind
    have h_support : (fun x ↦ volume (slice x)).support ⊆ .uIcc D 0 := fun x hx ↦ by
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hx
      obtain ⟨hx_nonneg, hy_nonneg, -, h_sum_le⟩ := (mem_slice x y).1 hy
      exact Set.mem_uIcc.2 (.inr ⟨hx_nonneg, by linarith [univ.sum_nonneg fun b _ ↦ hy_nonneg b]⟩)
    calc
      volume S = ∫⁻ x, volume (slice x) := by
        rw [← (volume_preserving_piFinSuccAbove _ 0).symm.measure_preimage_equiv, volume_eq_prod,
          volume.prod_apply (by measurability)]
        simp [slice, Set.preimage, Fin.consEquiv]
      _ = ∫⁻ x in .uIoc D 0, volume (slice x) := by
        rw [setLIntegral_congr uIoc_ae_eq_interval, setLIntegral_eq_of_support_subset h_support]
      _ ≤ ∫⁻ x in .uIoc D 0, ‖(D - x) ^ n / n !‖ₑ := lintegral_mono fun x ↦
        (measure_mono fun y hy ↦ ((mem_slice x y).1 hy).right).trans (ih (sub_le_sub_right hd x))
      _ = ‖D ^ (n + 1) / (n + 1)!‖ₑ := by
        rw [← ofReal_integral_norm_eq_lintegral_enorm (Continuous.integrableOn_uIoc (by fun_prop))]
        simp [← ofReal_norm, integral_div, abs_sub_comm D, integral_pow_abs_sub_uIoc, factorial,
          abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity), div_div]

/-- If `D s ≤ B` for all `N` letters `s`, then the slab of nonnegative vectors with `k + 1` entries
in each letter and degree in `[D s - 1, D s]` has volume at most `|B ^ k / k !| ^ N`. -/
lemma volume_degreeSlab_le {k : ℕ} {D : ZMod N → ℝ} {B : ℝ} (h_deg : ∀ s : ZMod N, D s ≤ B) :
    volume (degreeSlab (k + 1) D) ≤ ‖B ^ k / k !‖ₑ ^ N := by
  let block (s : ZMod N) : Set (Fin k.succ → ℝ) :=
    {y | (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (D s - 1) (D s)}
  calc
    volume (degreeSlab (k + 1) D) ≤ volume (Set.univ.pi block) := by
      have h_subset : degreeSlab (k + 1) D ⊆ (fun β s b ↦ β (b, s)) ⁻¹' Set.univ.pi block :=
        fun β ⟨hβ_nonneg, hβ_deg⟩ s _ ↦ ⟨fun b ↦ hβ_nonneg (b, s), hβ_deg s⟩
      exact (measure_mono h_subset).trans
        ((measurePreserving_flip.comp measurePreserving_curry).measure_preimage_le _)
    _ = ∏ s : ZMod N, volume (block s) := volume_pi_pi block
    _ ≤ ∏ _s : ZMod N, ‖B ^ k / k !‖ₑ :=
        prod_le_prod (fun _ _ ↦ bot_le) fun s _ ↦ volume_sum_mem_Icc_le (h_deg s)
    _ = ‖B ^ k / k !‖ₑ ^ N := by simp

/-- There are at least `n ^ k / k !` monomials of degree `n` in `k + 1` variables. -/
lemma pow_div_factorial_le_card_monomials (k n : ℕ) :
    (n ^ k / k ! : ℝ) ≤ Fintype.card (Monomials (Fin (k + 1)) n) := by
  calc (n ^ k / k ! : ℝ) ≤ ((n + k + 1 - k : ℕ) : ℝ) ^ k / k ! := by gcongr; lia
    _ ≤ ((n + k).choose k : ℝ) := pow_le_choose k (n + k)
    _ = Fintype.card (Monomials (Fin (k + 1)) n) := by
        simp [card_finsuppAntidiag_nat_eq_choose, ← choose_symm_add, add_comm]

omit [NeZero N] in
/-- Let `q = T.P ^ N` be the number of elements of the residue field of the local ring `W`; the
Frobenius cycle `T` enters only through this number. The index in `GL_k(W)` of the parahoric
subgroup with blocks `r` and `k - r`, times the number of flags of its Levi subgroup `L`, is at most
`∏ (q ^ (l + 1) - 1) / (q - 1)` over `l < k`. -/
lemma FrobeniusCycle.index_mul_relIndex_le (T : FrobeniusCycle N W K) (r : ℕ) :
    ((parahoric W (twoBlock k r)).index *
        (parahoric W Fin.val).relIndex (levi W (twoBlock k r)) : ℝ) ≤
      ∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1) := by
  have : Finite (IsLocalRing.ResidueField W) := T.finite_residueField
  have h_iff {τ : Fin k → ℕ} {g : GL (Fin k) W} :
      g ∈ parahoric W τ ↔ ∀ ⦃i j : Fin k⦄, τ i < τ j → ¬IsUnit (g i j) := by
    simp [parahoric, parabolic, BlockTriangular]
  -- The entries of the Levi subgroup between the blocks vanish, and
  -- `twoBlock k r i < twoBlock k r j` implies `i < j`.
  have h_levi : levi W (twoBlock k r) ≤ parahoric W (twoBlock k r) :=
    fun g hg ↦ h_iff.2 fun i j h_lt ↦ by simp [show g i j = 0 from hg i j h_lt.ne]
  have h_iwahori_le : parahoric W Fin.val ≤ parahoric W (twoBlock k r) := fun g hg ↦
    h_iff.2 fun i j h_lt ↦ h_iff.1 hg (by grind [twoBlock] : i.val < j.val)
  calc ((parahoric W (twoBlock k r)).index *
          (parahoric W Fin.val).relIndex (levi W (twoBlock k r)) : ℝ)
      ≤ (parahoric W (twoBlock k r)).index *
          (parahoric W Fin.val).relIndex (parahoric W (twoBlock k r)) := by
        gcongr
        exact relIndex_le_of_le_right h_levi index_ne_zero_of_finite
    _ = (parahoric (k := k) W Fin.val).index := by
        rw [mul_comm, ← cast_mul, relIndex_mul_index h_iwahori_le]
    _ ≤ (parabolic (R := IsLocalRing.ResidueField W)
          (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))).index := by
        grw [parahoric, index_comap, relIndex_le_of_le_right le_top index_ne_zero_of_finite,
          relIndex_top_right]
    _ ≤ ∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1) := by
        grw [index_borel_le, T.card_residueField, cast_pow]

end New

end BoundedDefect
end GRHReadable
end


