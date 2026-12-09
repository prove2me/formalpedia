-- Prove2me | Definitions.hex_20.hex_3e.Def_GRHReadableT023
-- name    : GRHReadableT023
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:29:53.86612+00:00
-- url     : https://prove2.me/theorems/203e24e4-5ae8-5739-a38b-af9fc512b770
-- title:
--   Definitions bundle GRHReadableT023 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 118 declarations of that development: 18 definitions, 3 inductive types or structures, 8 instances and 89 theorems. The definitions and types are `GRHReadable.New.DVR`, `GRHReadable.New.Exchange.IsSchwartzVector`, `GRHReadable.New.Fock.fockInner`, `GRHReadable.New.Fock.fockMoment`, `GRHReadable.New.Fock.partialKernelOp`, `GRHReadable.New.Fock.prodX`, `GRHReadable.New.HasGramDensity`, `GRHReadable.New.HasLeftInv`, `GRHReadable.New.IsCompletionEmb`, `GRHReadable.New.IsLocalArtin`, `GRHReadable.New.IsPadicAt`, `GRHReadable.New.Variety.tensorCoeffMap`, `GRHReadable.New.Variety.tensorPush`, `GRHReadable.New.ZetaIntegral.adelicTent`, `GRHReadable.New.ZetaIntegral.ideleModule`, `GRHReadable.New.ZetaIntegral.principalIdeles`, `GRHReadable.New.localArtin`, `GRHReadable.New.outerCoords`, `GRHReadable.New.quasiReflection`, `GRHReadable.New.relEval`, `GRHReadable.New.relLength`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Unitary.ComponentsAndBlockSums`, `Lib.Adelic.Witt.WittTheorem`, `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.Global.ArtinMap`, `Lib.ClassField.HeckeL.IdelicThetaSum`, `Lib.ClassField.LocalDuality.KummerFiniteness`, `Lib.ClassField.Places.DecompositionCompletion`, `Lib.ClassField.Places.LocalFields`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.DiscreteSeries.Haar.CayleyChart`, `Lib.DiscreteSeries.Haar.GramPolar`, `Lib.DiscreteSeries.Haar.TotalMass`, `Lib.General.Algebra.FittingIdealsAndLengths`, `Lib.General.Analysis.MeanValueAndTaylor`, `Lib.General.LinearAlgebra.HermitianMatrices`, `Lib.PadicComparison.Descent.AlmostDescent`, `Lib.PadicComparison.Descent.TestCovers`, `Lib.Weil.Construction.HeisenbergModel`, `Lib.Weil.Construction.WeilOperators`, `Lib.Weil.Fock.Basic`, `Lib.Weil.Fock.WeightedNorms`.
--
--   **Imports.** It imports the bundles `GRHReadableT013`, `GRHReadableT014`, `GRHReadableT015` and `GRHReadableT016` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT032`, `GRHReadableT033`, `GRHReadableT034`, `GRHReadableT035`, `GRHReadableT036`, `GRHReadableT037`, `GRHReadableT038`, `GRHReadableT039`, `GRHReadableT040`, `GRHReadableT041` and `GRHReadableT043`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fd.hex_3b.Def_GRHReadableT013
import Definitions.hex_2b.hex_b9.Def_GRHReadableT014
import Definitions.hex_31.hex_93.Def_GRHReadableT015
import Definitions.hex_60.hex_ea.Def_GRHReadableT016

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGfForall𝔸f _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The additive character, Haar measures and the rational lattice in the adeles

The adeles `New.𝔸` of a number field `E` are one copy of `ℂ` for each infinite place, times the
finite adeles `New.𝔸f`; this is the adele ring when `E` is totally complex. `New.Ô` is the ring of
integral finite adeles. The file defines the standard additive character and the Haar measures
used in Fourier analysis on `New.𝔸`. For a totally complex field `E`, it proves that `E`, embedded
diagonally by `New.toAdele`, is a cocompact lattice of covolume one, and so are vectors and matrices
over `E`. The proof uses a fundamental domain built from a fractional ideal.

## Main definitions and results

* `New.ψf`: the character of the finite adeles that is trivial on `New.Ô` (`New.ψf_eq_one_of_mem`)
  and is `𝐞 (tr a)` on `a ∈ E` (`New.ψf_coe`), where `𝐞 t = exp (2πi t)`. These two properties
  define it, since every finite adele is an element of `E` plus an integral one.
* `New.stdAddChar`: its product with `𝐞 (-∑_w 2 re x_w)`. Here `x_w` is the component of the adele
  at the infinite place `w`.
* `New.volume_Ô`: `volume` on the finite adeles gives `New.Ô` the mass `New.volÔ`. On a completion
  `New.LocField w`, `volume` gives the local integers mass one (`New.volume_LocInt`). On the adeles
  it is the product with Lebesgue measure on each `ℂ`.
* `New.ratAdeles`, `New.ratVectors`, `New.ratMatrices`: the rational points, vectors and matrices.
* `New.HasFundDomain`: a compact set contains a fundamental domain of volume one.
* `New.IsCovolOneLattice`: a discrete cocompact subgroup whose quotient measure has mass one.

Notions from other files:
* `New.LocField`, `New.LocInt`: The completion E_w of E at the finite place w and its ring of
  integers.
* `New.PlaceEmbedding E`: a choice, for each infinite place `w`, of a complex embedding `Φ w` of
  `E` that induces `w`. The map `New.toAdele` uses these embeddings at the infinite places.

## Relation to the literature

For totally complex `E` the file proves a known result: a number field is a discrete subgroup of its
adeles with compact quotient, here with a measure for which the covolume is one.
-/

noncomputable section

/-!
## A fundamental domain for a fractional ideal and its volume

`New.exists_fundDomain_prod` builds a fundamental domain `F ×ˢ O` for a number field `I` acting by
translations on `V × W` (in the applications: infinite part times finite part of adeles), with `F` a
fundamental parallelotope of a fractional ideal, and gives the volume of `F`.
-/

/-!
## The standard additive character and the Haar measures on adeles

Instances give the topological and measurable structure of the adeles, the finite adeles, the
completions `New.LocField w` and the unitary groups `New.U J` of complex matrices.
-/

/-! ## Rational points as a cocompact lattice of covolume one -/

section RationalLattice

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField.InfinitePlace _root_.NumberField.IsTotallyComplex _root_.Metric _root_.GRHReadable.Matrix _root_.Matrix _root_.QuotientAddGroup
open scoped _root_.Pointwise

namespace New

variable (E : Type*) [Field E] [PlaceEmbedding E] [NumberField E] (m n : Type*)
  {B I : Type*} [AddCommGroup B] [AddCommGroup I] [TopologicalSpace B]
  (f : I →+ B) (C : Set B) [MeasureSpace B]

/-! ### Rational points, fundamental domains and lattices -/

variable {E m n f C}

variable [IsTotallyComplex E] [Fintype n] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [LocallyCompactSpace B]
  [(volume (α := B)).IsAddHaarMeasure]

/-! ### From a fundamental domain to a lattice -/

/-! ### The rational points of the adeles and finiteness in compact sets -/

/-- For totally complex `E` and finite `n` the rational vectors `New.ratVectors E n` form a lattice
of covolume one in the adelic vectors indexed by `n`. -/
instance isCovolOneLattice_ratVectors : IsCovolOneLattice (ratVectors E n) := by
  obtain ⟨R, -, h_dom⟩ := exists_hasFundDomain_toAdele (E := E)
  exact h_dom.pi.isCovolOneLattice

/-- For totally complex `E` and finite `n`, a compact set of adelic vectors indexed by `n` contains
the coordinatewise diagonal images of only finitely many vectors over `E`. -/
lemma isCovolOneLattice_ratVectors.finite_preimage {K : Set (n → 𝔸 E)} (hK : IsCompact K) :
    {ξ : n → E | toAdele ∘ ξ ∈ K}.Finite :=
  IsCovolOneLattice.finite_preimage (isCovolOneLattice_ratVectors (E := E) (n := n))
    (toAdele (E := E)).injective.comp_left hK

end New

end RationalLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.finiteDimensional_fixedFieldOf _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFiniteAddMonoidHomQZ _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsGaloisGroupRingOfIntegers_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProGaloisAlgEquivOfIsGalois _root_.GRHReadable.New.instIsProGaloisSubtypeMemSubgroupIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isClosed_decompGroup _root_.GRHReadable.New.isClosed_inertiaGroup _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

section

variable [IsTopologicalGroup Γ]

/-! ### The order, the class of an invariant and the local Artin map -/

/-- The property that the homomorphism `f` from `Lˣ` to the topological abelianisation of `Γ`
satisfies `classOfInvariant (χ (f x)) = -cyclicClass unitsRep χ x` for every continuous character
`χ : Γ → ℚ/ℤ` and every `x` in `Lˣ`, where `x` is viewed as an invariant of `Ωˣ`, and `χ (f x)` is
the value at `f x` of `QZChar.abelianLift χ`, the map induced by `χ` on the topological
abelianisation. -/
def IsLocalArtin {L : Type*} [Field L] [Algebra L Ω] [SMulCommClass Γ L Ω]
    (f : Lˣ →* TopologicalAbelianization Γ) : Prop :=
  ∀ (χ : QZChar Γ) (x : Lˣ),
    Cohomology.classOfInvariant Γ K A (QZChar.abelianLift χ (f x)).toAdd =
      -cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))

end

variable {K} [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-! ### The local Artin map at a prime of a number field -/

/-- The local Artin map at `v`: a chosen homomorphism from the units of the completion
`v.adicCompletion K` of `K` at `v` to the abelianised decomposition group of `A`, whose
restriction to `Kˣ` satisfies `New.IsLocalArtin` over the fixed field of the decomposition group;
unspecified if there is none (see `New.isLocalArtin_localArtin_comp_of_exists` and
`New.IsPlaceOver.isLocalArtin_localArtin`). -/
def localArtin : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A) :=
  Classical.epsilon fun f : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A) ↦
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom))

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
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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

/-- The n × k matrix X over R has a left inverse over R. -/
abbrev HasLeftInv : Prop := ∃ L : Matrix k n R, L * X = 1

omit [DecidableEq n] in
/-- The form h(u, v) = uᴴ J v of a hermitian matrix `J` is hermitian: the conjugate of h(u, v) is
h(v, u). -/
lemma star_dotProduct_mulVec_comm (hJ : Jᴴ = J) (u v : n → R) :
    star (star u ⬝ᵥ J *ᵥ v) = star v ⬝ᵥ J *ᵥ u := by
  grind [star_dotProduct, star_mulVec_dotProduct]

/-- The quasi-reflection x ↦ x − v σ⁻¹ h(v, x) in U(J), where h(v, x) = vᴴJx, J is hermitian and
invertible, and σ is a unit with σ + σ̄ = h(v, v). -/
noncomputable def quasiReflection (hJ : Jᴴ = J) (hJ' : IsUnit J) (v : n → R) (σ : Rˣ)
    (h : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) : U J :=
  U.of hJ' (1 - (↑σ⁻¹ : R) • vecMulVec v (star v ᵥ* J)) <| by
    set τ : R := ↑σ⁻¹
    have h_coeff : τ * star τ * (star v ᵥ* J ⬝ᵥ v) = star τ + τ := by
      have hτ : τ * σ = 1 := σ.inv_mul
      have hτ_star : star τ * star (σ : R) = 1 := by rw [← star_mul', hτ, star_one]
      rw [← dotProduct_mulVec, ← h]
      linear_combination star τ * hτ + τ * hτ_star
    ext i j
    simp [sub_mul, mul_sub, vecMulVec_mul, mul_vecMulVec, star_vecMul, vecMulVec_mulVec,
      vecMulVec_apply, hJ]
    linear_combination (J *ᵥ v) i * (star v ᵥ* J) j * h_coeff

/-- The quasi-reflection along `v` with parameter `σ` sends `x` to `x − σ⁻¹ h(v, x) v`. -/
lemma quasiReflection_mulVec (hJ : Jᴴ = J) (hJ' : IsUnit J) (v : n → R) (σ : Rˣ)
    (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) (x : n → R) :
    quasiReflection hJ hJ' v σ hσ *ᵥ x = x - ((↑σ⁻¹ : R) * star v ⬝ᵥ J *ᵥ x) • v := by
  simp [quasiReflection, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_mulVec, smul_smul]

end New

end QuasiReflection

namespace New

/-!
## Witt's theorem over a field with involution

Witt's extension theorem for an invertible hermitian matrix `J` over a field with an involution that
is not the identity (some `z - star z` is a unit).

The columns are matched one at a time, each by at most two quasi-reflections that fix the columns
already matched.
-/

section Witt

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset

variable {R n k : Type _} [Field R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {X Y : Matrix n k R}

/-- A nonzero vector over a field, read as a matrix with one column, has a left inverse. -/
lemma HasLeftInv.of_ne_zero {x : n → R} (h_ne : x ≠ 0) : HasLeftInv (replicateCol Unit x) := by
  obtain ⟨i, hi⟩ : ∃ i : n, x i ≠ 0 := Function.ne_iff.1 h_ne
  exact ⟨single () i (x i)⁻¹, by aesop⟩

omit [Fintype k] in
/-- If `A` is invertible and `X` has a left inverse, then for each column index `j` some linear form
`x ↦ a ⬝ᵥ A *ᵥ x` is `1` on column `j` of `X` and `0` on the other columns. -/
lemma HasLeftInv.exists_dotProduct_mulVec_col_eq_ite (hX : HasLeftInv X) {A : Matrix n n R}
    (hA : IsUnit A) (j : k) :
    ∃ a : n → R, ∀ i : k, a ⬝ᵥ A *ᵥ X.col i = if j = i then 1 else 0 := by
  obtain ⟨L, hL : L * X = 1⟩ := hX
  obtain ⟨a, ha : a ᵥ* A = L j⟩ := vecMul_surjective_iff_isUnit.2 hA (L j)
  refine ⟨a, fun i ↦ ?_⟩
  calc a ⬝ᵥ A *ᵥ X.col i = L j ⬝ᵥ X.col i := by rw [dotProduct_mulVec, ha]
    _ = (L * X) j i := rfl
    _ = if j = i then 1 else 0 := by rw [hL, one_apply]

variable [StarRing R] {J : Matrix n n R}

/-- In a field with an involution that is not the identity, every `c` fixed by the involution is
the trace `σ + star σ` of a unit `σ`. -/
lemma exists_units_add_star_eq (hz : ∃ z : R, IsUnit (z - star z)) {c : R} (hc : star c = c) :
    ∃ σ : Rˣ, (σ : R) + star (σ : R) = c := by
  -- Take `σ = z (c - star z) / (z - star z)`. Both factors of the numerator are nonzero because
  -- `z ≠ star z`, while `0` and `c` are fixed by the involution.
  obtain ⟨z, hz⟩ := hz
  have h_skew : z - star z ≠ 0 := hz.ne_zero
  have hz_ne : z ≠ 0 := by grind [star_eq_zero]
  have hc_ne : c - star z ≠ 0 := by grind [star_star]
  refine ⟨.mk0 (z * (c - star z) / (z - star z)) (div_ne_zero (mul_ne_zero hz_ne hc_ne) h_skew), ?_⟩
  have h_trace : z * (c - star z) / (z - star z) + star z * (c - z) / (star z - z) = c := by grind
  simpa [hc] using h_trace

/-- Let `J` be hermitian and invertible, with form h(u, v) = uᴴ J v. If h(x, x) = h(y, y) and
h(y, y − x) ≠ 0, then a quasi-reflection along `x − y` sends `x` to `y`. -/
lemma exists_quasiReflection_mulVec_eq {J : Matrix n n R} (hJ : Jᴴ = J) (hJ' : IsUnit J)
    {x y : n → R} (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y)
    (h_ne : star y ⬝ᵥ J *ᵥ (y - x) ≠ 0) :
    ∃ (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star (x - y) ⬝ᵥ J *ᵥ (x - y)),
      quasiReflection hJ hJ' (x - y) σ hσ *ᵥ x = y := by
  -- Take `σ = h(y, y - x)`, which is also `h(x - y, x)`.
  obtain ⟨σ, hσ : (σ : R) = star y ⬝ᵥ J *ᵥ (y - x)⟩ := h_ne.isUnit
  have h_form : star (x - y) ⬝ᵥ J *ᵥ x = σ := by simp [hσ, mulVec_sub, hxy]
  have h_trace : (σ : R) + star (σ : R) = star (x - y) ⬝ᵥ J *ᵥ (x - y) := by
    simp only [hσ, star_dotProduct_mulVec_comm hJ, star_sub, sub_dotProduct, mulVec_sub,
      dotProduct_sub, hxy]
    ring
  exact ⟨σ, h_trace, by rw [quasiReflection_mulVec, h_form, σ.inv_mul, one_smul, sub_sub_cancel]⟩

/-- Witt's theorem by quasi-reflections: over a field with involution having some z ≠ z̄, for
invertible hermitian J and a subgroup H of the unitary group U(J) containing all quasi-reflections
x ↦ x − v σ⁻¹ vᴴJx, left invertible X, Y with XᴴJX = YᴴJY satisfy gX = Y for some g in H.

A variant of Witt's extension theorem for nondegenerate hermitian forms. -/
lemma witt_of_quasiReflection_mem (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R}
    (hJ : Jᴴ = J) (hJ' : IsUnit J) (hX : HasLeftInv X) (hY : HasLeftInv Y)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (H : Subgroup (U J))
    (hH : ∀ (v : n → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v),
      quasiReflection hJ hJ' v σ hσ ∈ H) :
    ∃ g ∈ H, (g : Matrix n n R) * X = Y := by
  -- Match the columns one at a time. Write `h(u, v) = star u ⬝ᵥ J *ᵥ v`; the columns in `s` are
  -- matched by `g`, and `g *ᵥ X.col j` is to be sent to `Y.col j` by quasi-reflections fixing them.
  have h_col (i j : k) : star (X.col i) ⬝ᵥ J *ᵥ X.col j = star (Y.col i) ⬝ᵥ J *ᵥ Y.col j := by
    rw [dotProduct_mulVec, dotProduct_mulVec]
    exact congrFun₂ h_gram i j
  have mul_act (g₁ g₂ : U J) (x : n → R) :
      (g₁ * g₂ : U J) *ᵥ x = (g₁ : Matrix n n R) *ᵥ (g₂ : Matrix n n R) *ᵥ x := by simp
  suffices h_cols : ∀ s : Finset k, ∃ g ∈ H, ∀ i ∈ s, g *ᵥ X.col i = Y.col i by
    obtain ⟨g, hg, h_all⟩ := h_cols univ
    exact ⟨g, hg, ext_col fun i ↦ h_all i (mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => ?_
  -- If `h(Y j, Y j - g X j) ≠ 0`, a quasi-reflection along `g X j - Y j` does it.
  have reflect (g : U J) (hg : g ∈ H) (hs : ∀ i ∈ s, g *ᵥ X.col i = Y.col i)
      (h_ne : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0) :
      ∃ g' ∈ H, ∀ i ∈ insert j s, g' *ᵥ X.col i = Y.col i := by
    obtain ⟨σ, hσ, h_map⟩ :=
      exists_quasiReflection_mulVec_eq hJ hJ' (by rw [U.form_mulVec_mulVec, h_col]) h_ne
    refine ⟨quasiReflection hJ hJ' _ σ hσ * g, mul_mem (hH _ σ hσ) hg,
      (forall_mem_insert ..).2 ⟨by rw [mul_act, h_map], fun i hi ↦ ?_⟩⟩
    have h_orth : star (g *ᵥ X.col j - Y.col j) ⬝ᵥ J *ᵥ g *ᵥ X.col i = 0 := by
      rw [star_sub, sub_dotProduct, U.form_mulVec_mulVec, h_col, hs i hi, sub_self]
    rw [mul_act, quasiReflection_mulVec, h_orth, mul_zero, zero_smul, sub_zero, hs i hi]
  obtain ⟨g, hg, hs⟩ := ih
  by_cases! h_zero : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0
  · exact reflect g hg hs h_zero
  -- Otherwise first apply a quasi-reflection along `star u`, where `h(star u, x) = u ⬝ᵥ J *ᵥ x`
  -- kills the matched columns but neither `Y j` nor `g X j`. Left inverses give `a`, `b` with forms
  -- dual to column `j` of `g X` and of `Y`, and one of `a`, `b`, `a + b` serves as `u`.
  obtain ⟨a, ha⟩ : ∃ a : n → R, ∀ i : k, a ⬝ᵥ J *ᵥ g *ᵥ X.col i = if j = i then 1 else 0 := by
    simpa using hX.exists_dotProduct_mulVec_col_eq_ite (hJ'.mul (g : GL n R).isUnit) j
  obtain ⟨b, hb⟩ := hY.exists_dotProduct_mulVec_col_eq_ite hJ' j
  obtain ⟨u, hu_s, hu_Y, hu_X⟩ : ∃ u : n → R, (∀ i ∈ s, u ⬝ᵥ J *ᵥ Y.col i = 0) ∧
      u ⬝ᵥ J *ᵥ Y.col j ≠ 0 ∧ u ⬝ᵥ J *ᵥ g *ᵥ X.col j ≠ 0 := by
    have ⟨ha_s, hb_s⟩ : (∀ i ∈ s, a ⬝ᵥ J *ᵥ Y.col i = 0) ∧ ∀ i ∈ s, b ⬝ᵥ J *ᵥ Y.col i = 0 := by
      grind
    by_cases! ha_j : a ⬝ᵥ J *ᵥ Y.col j ≠ 0
    · exact ⟨a, ha_s, ha_j, by grind⟩
    by_cases! hb_j : b ⬝ᵥ J *ᵥ g *ᵥ X.col j ≠ 0
    · exact ⟨b, hb_s, by simp [hb], hb_j⟩
    exact ⟨a + b, by grind [add_dotProduct]⟩
  obtain ⟨σ, hσ⟩ := exists_units_add_star_eq hz (star_dotProduct_mulVec_comm hJ (star u) (star u))
  have hρ (x : n → R) : quasiReflection hJ hJ' (star u) σ hσ *ᵥ x =
      x - ((↑σ⁻¹ : R) * u ⬝ᵥ J *ᵥ x) • star u := by rw [quasiReflection_mulVec, star_star]
  set ρ : U J := quasiReflection hJ hJ' (star u) σ hσ
  refine reflect (ρ * g) (mul_mem (hH (star u) σ hσ) hg) (fun i hi ↦ ?_) ?_
  · rw [mul_act, hs i hi, hρ, hu_s i hi, mul_zero, zero_smul, sub_zero]
  · -- by `h_zero` only the term along `star u` is left
    have h_value : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - (ρ * g : U J) *ᵥ X.col j) =
        ↑σ⁻¹ * u ⬝ᵥ J *ᵥ g *ᵥ X.col j * star (u ⬝ᵥ J *ᵥ Y.col j) := by
      rw [mul_act, hρ, ← sub_add, mulVec_add, dotProduct_add, h_zero, zero_add, mulVec_smul,
        dotProduct_smul, ← star_dotProduct_mulVec_comm hJ (star u), star_star, smul_eq_mul]
    rw [h_value]
    exact mul_ne_zero (mul_ne_zero σ⁻¹.ne_zero hu_X) (star_ne_zero.2 hu_Y)

/-- **Witt's theorem.** Let `R` be a field with an involution that is not the identity and let `J`
be an invertible hermitian matrix. Left invertible `X`, `Y` with `Xᴴ * J * X = Yᴴ * J * Y` satisfy
`g * X = Y` for some `g` in the unitary group `U J` of the `g` with `gᴴ * J * g = J`.

Known result: Witt's extension theorem for hermitian forms. -/
lemma witt (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R} (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (hX : HasLeftInv X) (hY : HasLeftInv Y) (h_gram : Xᴴ * J * X = Yᴴ * J * Y) :
    ∃ g : U J, (g : Matrix n n R) * X = Y :=
  let ⟨g, _, hg⟩ := witt_of_quasiReflection_mem hz hJ hJ' hX hY h_gram ⊤ (by simp)
  ⟨g, hg⟩

end Witt

end New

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
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.ComponentsAndBlockSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHermitianInvolutionSignMatrix _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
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

/-!
## Constructions on hermitian spaces with a point

Negation of spaces and the standard spaces need an element of norm `-1` in the integral finite
adeles (`New.Weil.normNegOne`), which exists under the hypothesis `New.HasPrimitiveRoot5040`: the
field contains a primitive root of unity of order `5040`.
-/

section SpaceOperations

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {E : Type*} [Field E] [CMType E] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {t : m → ℤˣ} (V : Space E n s) (e : n ≃ m) (h : s ∘ e.symm = t)
  (g : G E s)

/-- If `a w` carries `J`, embedded in `ℂ` by the CM type, to the diagonal matrix of signs `s` at
each infinite place `w` and `b` carries `J` to `1` over the finite adeles, then the adelic matrix
with components `a` and `b` (`New.mkAdelicGL`) carries `J` to the standard form. Here `Φ w` is
the embedding of `E` chosen at `w` and `toAdele` is the diagonal embedding of `E`. -/
lemma gram_mkAdelicGL {J : Matrix n n E} {a : InfinitePlace E → GL n ℂ} {b : GL n (𝔸f E)}
    (ha : ∀ w : InfinitePlace E, (a w).valᴴ * map J (Φ w) * (a w).val = signMatrix s)
    (hb : b.valᴴ * J.map (algebraMap E (𝔸f E)) * b.val = 1) :
    (mkAdelicGL (a, b)).valᴴ * J.map toAdele * (mkAdelicGL (a, b)).val = stdForm E s := by
  apply matrix_ext_𝔸
  -- on the infinite components the identity is `ha`, on the finite one `hb`; `↓` maps the
  -- product factor by factor first
  · simpa [↓Matrix.map_mul, stdForm]
  · simpa [↓Matrix.map_mul, stdForm]

/-! ### A unit of norm `-1` and the standard spaces -/

open _root_.GRHReadable.New.Weil

end New

end SpaceOperations

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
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

namespace IsPlaceOver

/-! ### Properties of a valuation subring over a prime -/

/-- A valuation subring lies over at most one prime of `K`. -/
lemma unique (h : IsPlaceOver A v) (h' : IsPlaceOver A v') : v = v' :=
  -- Both primes are the centre of `A` in `𝓞 Ω`, pulled back to `𝓞 K`.
  v.ext (h.centrePrime_liesOver.over.trans h'.centrePrime_liesOver.over.symm)

end IsPlaceOver

/-! ### The action of the Galois group on places -/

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
-- module Solutions.GRHReadable.Lib.ClassField.Places.LocalFields
attribute [-instance] _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.DiscreteUnits.val_ofBase _root_.GRHReadable.New.DiscreteUnits.val_unitsRep _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local fields: Frobenius, uniformisers, normalised valuation, extensions, unramified characters

A local field is a field `k` whose absolute Galois group `Γ` acts on an algebraic closure `Ω` and
stabilises a valuation subring `A` of `Ω` (`New.IsLocalGalois`). The trace `O = A ∩ k`
(`New.valRingBelow k A`) must be a discrete valuation ring whose residue field has finite order `q`
(`New.residueCard k A`); completeness is not assumed. `A.valuation` is multiplicative (at most 1 on
`A`). For a uniformiser `π` of `k`, the additive valuation `New.ordRat k A : Ωˣ → ℚ` is normalised
so that `π` has order `1`; it is defined on `DiscreteUnits Ω`, which is `Ωˣ` written additively
(`x.toMul` is the unit). `valuationVia k A c` is `A.valuation` of the image of `c : k` in `Ω`.

## Main definitions and results

* `New.IsLocalGalois.frobenius_spec`: for a henselian local field `k`, `Γ` contains an arithmetic
  Frobenius `φ`. The products of a power `φ ^ n` (`n ≥ 0`) with an element of inertia are dense in
  `Γ`, and `A` is integral over `A ∩ k`. The three parts are `New.IsLocalGalois.exists_isFrob`,
  `New.IsLocalGalois.denseRange_frob_pow_mul_inertia` and
  `New.IsLocalGalois.isIntegral_valRingBelow`.
* `New.IsLocalGalois.of_finite`: a finite extension `k'` of `k` is local, and its ramification index
  `e` and residue degree `f` satisfy `e * f = [k' : k]`. Moreover `e = 1` if the group of `k'`
  contains inertia.
* `New.existsUnique_unramified_char`: for a local field `k` and `r ∈ ℚ/ℤ` there is exactly one
  continuous character of its absolute Galois group that is trivial on inertia and sends a given
  Frobenius to `r`. It comes from the action on roots of unity of order dividing `q ^ m - 1`, `m`
  the order of `r`.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.residueCard k A`: the order of the residue field of A ∩ k (zero if infinite).
* `New.ordRat k A`: the order on Ωˣ normalised on k, chosen so that `n * ordRat k A x = a` exactly
  when `x ^ n` and `π ^ a` have the same valuation, for uniformisers `π` of `k`.
* `New.QZ`: the group ℚ/ℤ; it is given the discrete topology.

## Relation to the literature

Known result: Hilbert ramification theory for infinite Galois extensions, here for local fields.
Places are valuation rings of an algebraic closure acted on by an abstract profinite group, and
local fields are only henselian with finite residue field. Source: J. Neukirch, Algebraic Number
Theory, 1999, I §9, II §§7–9, VI §1; J.-P. Serre, Local Fields, 1979, I §7, IV §2; Stacks Project,
tag 09EE.
-/

/-! ## Existence of Frobenius; Frobenius and inertia are topological generators -/

namespace New

/-!
## Uniformisers and the normalised additive valuation

The idea: the product of the conjugates of x ∈ Ω lies in k and has the valuation of a power of x
(`New.Cohomology.exists_val_eq_pow_index`), so the order of x is a rational number.
-/

section LocalValuation

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MulAction _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Finset _root_.Finset _root_.Valuation

variable {Γ k Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

/-- A uniformiser `π` of `k` has order `1` for the order `New.ordRat k A` normalised on `k`. -/
lemma IsUniformiser.ordRat_eq_one (L : IsLocalGalois Γ k A) {π : kˣ} (h : IsUniformiser A π.val) :
    ordRat k A (DiscreteUnits.ofBase Γ Ω (Additive.ofMul π)) = 1 := by
  -- `ofBase` sends `π` to its image in `Ω`
  have h_val : A ((DiscreteUnits.ofBase Γ Ω (Additive.ofMul π) : DiscreteUnits Ω).toMul : Ω) =
      valuationVia k A π := rfl
  simpa using (h.valuation_pow_eq_zpow_iff_mul_ordRat_eq L 1 1).mp (by simpa using h_val)

lemma IsLocalGalois.ordRat_eq_zero (L : IsLocalGalois Γ k A) {x : DiscreteUnits Ω} :
    ordRat k A x = 0 ↔ A x.toMul = 1 := by
  simpa using (L.exists_isUniformiser.choose_spec.valuation_pow_eq_zpow_iff_mul_ordRat_eq L 1
    0).symm

end LocalValuation

/-! ## Finite extensions, ramification index and residue degree -/

/-!
## Unramified characters with a given value at Frobenius

* `New.exists_openNormalSubgroup_apply_eq`: a continuous map from `Γ × Y` (`Γ` a Galois group as in
  `New.IsProGalois`, `Y` compact) to a discrete space satisfies `f (u, y) = f (1, y)` on an open
  normal subgroup.
-/

section UnramifiedCharacters

variable {Γ Ω k : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

/-- Let `Γ` be the absolute Galois group of a local field `k` and `φ` an arithmetic Frobenius
(`New.IsFrob` for `q = residueCard k A`). For every `r` in `QZ = ℚ/ℤ` there is exactly one
continuous character `χ : Γ → ℚ/ℤ` (an element of `New.QZChar Γ`, applied as `χ.val`) that is
trivial on inertia and has `χ φ = r`. -/
lemma existsUnique_unramified_char {φ : Γ} (hφ : IsFrob A (residueCard k A) φ) (r : QZ) :
    ∃! χ : QZChar Γ, (∀ g ∈ inertiaGroup Γ A, χ.val g = 0) ∧ χ.val φ = r := by
  -- Let `m` be the order of `r` and `N = q ^ m - 1`. The action on the `N`-th roots of unity is
  -- unramified, and a character of `(ℤ/N)ˣ` takes the image of `φ` to `r`.
  have h_fin : Finite (IsLocalRing.ResidueField (valRingBelow k A)) := L.finite_residue
  have hq : 1 < residueCard k A := Finite.one_lt_card
  have hN_pos : 0 < residueCard k A ^ addOrderOf r - 1 := by simp [hq, r.isAddTorsion]
  let N : ℕ+ := ⟨residueCard k A ^ addOrderOf r - 1, hN_pos⟩
  -- `N` is a unit of `A`, as `q` lies in the maximal ideal.
  have hN : A N = 1 := by
    simp [N, Valuation.map_sub_eq_of_lt_right, pow_lt_one', r.isAddTorsion,
      valuation_residueCard_lt_one]
  -- Let `n` be the order of the image of `φ`. Then `φ ^ n`, a `q ^ n`-Frobenius, fixes the `N`-th
  -- roots of unity, so `q ^ m - 1 ∣ q ^ n - 1`, and `m ∣ n`.
  have order_dvd : addOrderOf r ∣ orderOf (cyclotomicCharMod Ω N φ) := by
    have h_mod : residueCard k A ^ orderOf (cyclotomicCharMod Ω N φ) ≡ 1 [MOD N] :=
      ((hφ.pow _).mem_ker_cyclotomicCharMod_iff hN).mp (by simp)
    simpa [Nat.dvd_iff_mod_eq_zero, Nat.sub_eq_iff_eq_add, NeZero.one_le, N, hq.ne'] using
      h_mod.symm.dvd'
  -- So `i ↦ i • r` factors through the powers of the image of `φ`, and it extends to `(ℤ/N)ˣ`
  -- because `ℚ/ℤ` is divisible.
  have h_ker : (zmultiplesHom (Additive (ZMod N)ˣ) (.ofMul (cyclotomicCharMod Ω N φ))).ker ≤
      (zmultiplesHom QZ r).ker := by
    simpa [zmultiplesHom_ker_eq, Int.mem_zmultiples_iff, Int.ofNat_dvd] using order_dvd
  obtain ⟨e, he⟩ :
      ∃ e : Additive (ZMod N)ˣ →+ QZ, ∀ i : ℤ, e (i • .ofMul (cyclotomicCharMod Ω N φ)) = i • r :=
    QZ.exists_extend _ _ h_ker
  let χ : QZChar Γ :=
    ⟨(e ∘ .ofMul) ∘ cyclotomicCharMod Ω N, .comp (by fun_prop) (.of_isOpen_ker _ Fact.out), by simp⟩
  refine existsUnique_of_exists_of_unique ⟨χ, fun g hg ↦ ?_, ?_⟩ fun a b ha hb ↦ ?_
  · simp [χ, cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg hN]
  · simpa [χ] using he 1
  · -- The elements `φ ^ n * g` with `g` in inertia are dense, and `a`, `b` agree on them.
    have h_dense : DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ) :=
      L.denseRange_frob_pow_mul_inertia hφ
    obtain ⟨ha_cont, ha_add⟩ : (a : Γ → QZ) ∈ QZChar Γ := a.property
    obtain ⟨hb_cont, hb_add⟩ : (b : Γ → QZ) ∈ QZChar Γ := b.property
    refine Subtype.ext (h_dense.equalizer ha_cont hb_cont ?_)
    ext ⟨n, g⟩
    induction n with
    | zero => simp_all
    | succ n ih => simp_all [pow_succ]

end UnramifiedCharacters

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.KummerCyclicClasses
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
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

/-! ## Galois descent from a subgroup of finite index -/

/-!
## Hilbert 90, Kummer cocycles and their cup products

`Ωˣ` is written additively (`New.DiscreteUnits`), so `n • a` is `a ^ n` and `g a - a` is `g a / a`;
`New.unitsModule Γ` is `Ωˣ` as a discrete `Γ`-module, with the action `New.unitsRep`. `New.Z1` of a
trivial module consists of the continuous homomorphisms.
-/

namespace New

open _root_.DFunLike _root_.GRHReadable.Set _root_.Set _root_.Submodule _root_.DistribSMul _root_.Function _root_.GRHReadable.New.QZ _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.QZChar _root_.IntermediateField _root_.GRHReadable.New.Period _root_.GRHReadable.New.DiscreteModule _root_.NeZero

variable {Γ K Ω : Type _} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (f : Z1 (unitsRep (Γ := Γ) (Ω := Ω)))

/-- The fixed field of a normal subgroup `U` of `Γ` is Galois over `K`. -/
instance isGalois_fixedFieldOf (U : Subgroup Γ) [U.Normal] : IsGalois K (fixedFieldOf U) where
  to_normal := by
    -- Each automorphism comes from some `g` in `Γ`, and `g` preserves the fixed field of the
    -- normal subgroup `U`.
    refine normal_iff_forall_map_le'.mpr ((toAlgAut_surjective Γ).forall.mpr fun g ↦ ?_)
    exact image_subset_iff.mpr fun _ hx ↦ smul_mem_fixedPoints_of_normal g hx

end New

/-!
## Symbols of cyclic extensions and norms

Let `χ : Γ → ℚ/ℤ` be a continuous character with kernel `U`. The proofs use Hilbert's Theorem 90
(`New.hilbert90_unitsRep`) for `U` and Shapiro's lemma.
-/

section CyclicNorm

namespace New

open _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.DiscreteModule _root_.Algebra _root_.IsGalois _root_.Function _root_.Quotient _root_.QuotientGroup _root_.MulSemiringAction

variable {Γ K Ω L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] [Field L] [Algebra K L] [Algebra L Ω]
  [IsScalarTower K L Ω]

open _root_.LinearMap _root_.Mathlib.Tactic.LinearCombination _root_.GRHReadable.New.QZ _root_.Submodule _root_.Group

attribute [local instance low] Fintype.ofFinite

/-- The classes that vanish on the kernel of a character are symbols. Let `Γ` be the profinite
Galois group of the extension `Ω/K` (`IsProGalois`), and `H²(Γ, Ωˣ)` the continuous cohomology of
`Ωˣ`, written additively. Let `χ : Γ → ℚ/ℤ` be a continuous character with kernel `U`, an open
subgroup of `Γ`. If a class `x` in `H²(Γ, Ωˣ)` restricts to zero on `U`, then `x` is the symbol
`(χ, w)` (`New.cyclicClass`) of some `w` in `Kˣ`, where `w` is embedded in `Ωˣ` by
`New.DiscreteUnits.ofBase`. -/
lemma QZChar.exists_eq_cyclicClass_of_resH2_eq_zero (χ : ↥(QZChar Γ)) (x : (unitsModule Γ).H2)
    (hx : (unitsModule Γ).resH2 (OpenSubgroup.mk (ker χ) (isOpen_ker χ)) x = 0) :
    ∃ w : Kˣ, x = cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul w)) := by
  classical
  -- By Shapiro's lemma a cocycle `z` of the class `x`, with values in the constant functions
  -- `Γ ⧸ U → Ωˣ`, is the coboundary of some `a`. The difference operator `D` along a suitable coset
  -- `γ` makes `D ∘ a` a 1-cocycle, by Hilbert 90 the coboundary of some `ε`, and `x` is the symbol
  -- of the sum of `ε` over `Γ ⧸ U`.
  let U : OpenSubgroup Γ := OpenSubgroup.mk (ker χ) (isOpen_ker χ)
  have h_finite : Finite (Γ ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  -- `f` is the injective character of `Γ ⧸ U` induced by `χ`; the symbol has cocycle `c g l • w`.
  let f (q : Γ ⧸ U.toSubgroup) : QZ := (kerLift (toHom χ) q).toAdd
  let c (p q : Γ ⧸ U.toSubgroup) : ℤ := carry (f p) (f q)
  have χ_eq (g : Γ) : χ.val g = f g := rfl
  have smul_eq (g : Γ) (q : Γ ⧸ U.toSubgroup) : g • q = mk' U g * q := rfl
  obtain ⟨γ, carry_max⟩ :
      ∃ γ : Γ ⧸ U.toSubgroup, ∀ q : Γ ⧸ U.toSubgroup, c q γ = 1 - if q = 1 then 1 else 0 :=
    exists_carry_eq_one_sub_ite _ (kerLift_injective (toHom χ))
  have carry_cocycle (p q r : Γ ⧸ U.toSubgroup) :
      c p (q * r) = c p q - (c q r - c (p * q) r) := by
    qify [c]
    grind [toAdd_mul]
  let M : DiscreteModule ℤ Γ := unitsModule Γ
  let N : DiscreteModule ℤ Γ := M.funModule U.toSubgroup
  -- `D F q = F (q * γ) - F q`
  let D : (Γ ⧸ U.toSubgroup → M) →ₗ[ℤ] Γ ⧸ U.toSubgroup → M := funLeft ℤ M (fun q ↦ q * γ) - 1
  have sum_shift (F : Γ ⧸ U.toSubgroup → M) : ∑ q, F (q * γ) = ∑ q, F q :=
    (mulRight_bijective γ).sum_comp F
  obtain ⟨z, rfl⟩ : ∃ z : Z2 M.ρ, ⟦z⟧ = x := Quot.exists_rep x
  -- The cocycle `z` dies on `U`, so with values in the functions it is the coboundary of some `a`.
  obtain ⟨a, a_cont : Continuous a,
      ha : ∀ g l : Γ, (fun _ ↦ z.val (g, l)) = N.ρ g (a l) - a (g * l) + a g⟩ :=
    (ker_mkQ _).le (shapiroH2_injective U (a₁ := (M.const U).mapH2 ⟦z⟧) hx)
  -- `D` kills the constant left side of `ha`, so `D ∘ a` is a 1-cocycle, hence a coboundary.
  have Da_cocycle (g l : Γ) : D (a (g * l)) = D (a g) + N.ρ g (D (a l)) := by
    funext q
    have hD_ha : D (fun _ ↦ z.val (g, l)) q = D (N.ρ g (a l) - a (g * l) + a g) q := by rw [ha g l]
    linear_combination (norm :=
      (simp [N, D, smul_eq, mul_assoc, sub_eq_zero]
       abel)) hD_ha
  -- Hilbert 90 for `U`, with Shapiro's lemma.
  obtain ⟨ε, hε : ∀ g : Γ, D (a g) = N.ρ g ε - ε⟩ :=
    hilbert90_funModule (K := K) U ⟨D ∘ a, by fun_prop, Da_cocycle⟩
  -- The sum of `D (a g)` is zero, so the sum of `ε` is invariant: it comes from `Kˣ`.
  have sum_invariant : M.sum U ε ∈ M.H0 := fun g : Γ ↦ by
    rw [← (M.sum U).isIntertwining, ← sub_eq_zero, ← map_sub, ← hε]
    simp [D, sum_shift, sum]
  obtain ⟨w, hw⟩ := (ofBase_bijective (K := K) Γ).surjective ⟨M.sum U ε, sum_invariant⟩
  -- `z` differs from the cocycle of the symbol of `M.sum U ε` by the coboundary of
  -- `g ↦ a g γ - g (s g)`.
  let s (g : Γ) : M := M.sum U (c g • ε)
  refine ⟨Additive.toMul w, ?_⟩
  rw [ofMul_toMul, hw]
  refine (Submodule.Quotient.eq _).mpr ⟨fun g ↦ a g γ - M.ρ g (s g), by fun_prop, fun g l ↦ ?_⟩
  -- Sum `hε l` against `c g`; summing by parts on the left, only `q = g⁻¹` and `q = 1` survive.
  have h_parts : ∑ q, c g q • D (a l) q = a l (g⁻¹ • γ) - a l γ := by
    linear_combination (norm :=
      simp [U, D, smul_eq, carry_cocycle, carry_max, smul_sub, mul_eq_one_iff_inv_eq, sub_smul])
      sum_shift (c g • a l)
  -- On the right, translate by `q ↦ l * q`.
  have h_translate : ∑ q, c g q • N.ρ l ε q = M.ρ l (c g l • M.sum U ε - s l + s (g * l)) := by
    rw [← (mulLeft_bijective (l : Γ ⧸ U.toSubgroup)).sum_comp]
    simp [N, s, carry_cocycle, smul_eq, Finset.smul_sum, sub_add, sub_smul, sum]
  -- `D (a l) = N.ρ l ε - ε` (`hε l`), and `s g` is the sum of `c g q • ε q`.
  have h_diff_eq : a l (g⁻¹ • γ) - a l γ = M.ρ l (c g l • M.sum U ε - s l + s (g * l)) - s g := by
    rw [← h_parts, ← h_translate, hε l]
    simp [N, s, smul_sub, sum]
  -- Evaluate `ha g l` at `γ` and replace `a l (g⁻¹ • γ)` by `h_diff_eq`.
  have ha_γ : z.val (g, l) = N.ρ g (a l) γ - a (g * l) γ + a g γ := congrFun (ha g l) γ
  linear_combination (norm :=
    (simp [N, c, χ_eq, sum, Finset.smul_sum, sub_eq_zero]
     abel)) ha_γ + c g l • sum_invariant (g * l) + congrArg (M.ρ g) h_diff_eq

include K in
/-- A symbol that vanishes is a norm. Let `Γ` be the profinite Galois group of the extension `Ω/K`
(`IsProGalois`), acting on `Ωˣ` (written additively), and let `χ : Γ → ℚ/ℤ` be a continuous
character with kernel `U`, an open subgroup of `Γ`. Let `w` be a `Γ`-invariant element of `Ωˣ`. If
the symbol `(χ, w)` (`New.cyclicClass`) is zero in `H²(Γ, Ωˣ)`, then `w` is the norm
`New.DiscreteModule.corestrictH0 U y` of some `U`-invariant element `y` of `Ωˣ`, that is, the sum of
`g y` over the cosets `gU`. -/
lemma QZChar.exists_corestrictH0_eq_of_cyclicClass_eq_zero (χ : ↥(QZChar Γ))
    (w : (unitsModule Γ).H0) (hw : cyclicClass (unitsModule Γ).ρ χ w = 0) :
    ∃ y : ↥((unitsModule Γ).restrictTo (OpenSubgroup.mk (ker χ) (isOpen_ker χ))).H0,
      corestrictH0 (OpenSubgroup.mk (ker χ) (isOpen_ker χ)) y = w.val := by
  classical
  -- If the symbol of `w` is the coboundary of `a`, a 1-cocycle `z` with values in the functions
  -- `Γ ⧸ U → Ωˣ` is built from `a`; by Hilbert 90 it is the coboundary of some `η`, and a
  -- `Γ`-invariant function built from `η` has sum `w`, which makes `w` a norm by Shapiro's lemma.
  let U : OpenSubgroup Γ := OpenSubgroup.mk (ker χ) (isOpen_ker χ)
  have h_finite : Finite (Γ ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  -- `f` is the injective character of `Γ ⧸ U` induced by `χ`; the symbol has cocycle `c g l • w`.
  let f (q : Γ ⧸ U.toSubgroup) : QZ := (kerLift (toHom χ) q).toAdd
  let c (p q : Γ ⧸ U.toSubgroup) : ℤ := carry (f p) (f q)
  have smul_eq (g : Γ) (q : Γ ⧸ U.toSubgroup) : g • q = mk' U g * q := rfl
  obtain ⟨γ, carry_max⟩ :
      ∃ γ : Γ ⧸ U.toSubgroup, ∀ q : Γ ⧸ U.toSubgroup, c q γ = 1 - if q = 1 then 1 else 0 :=
    exists_carry_eq_one_sub_ite _ (kerLift_injective (toHom χ))
  let M : DiscreteModule ℤ Γ := unitsModule Γ
  let N : DiscreteModule ℤ Γ := M.funModule U.toSubgroup
  -- `D F q = F (q * γ) - F q`
  let D : (Γ ⧸ U.toSubgroup → M) →ₗ[ℤ] Γ ⧸ U.toSubgroup → M := funLeft ℤ M (fun q ↦ q * γ) - 1
  have sum_shift (F : Γ ⧸ U.toSubgroup → M) : ∑ q, F (q * γ) = ∑ q, F q :=
    (mulRight_bijective γ).sum_comp F
  have carry_cocycle (p q r : Γ ⧸ U.toSubgroup) :
      c p (q * r) = c p q - (c q r - c (p * q) r) := by
    qify [c]
    grind [toAdd_mul]
  obtain ⟨a, a_cont : Continuous a,
      ha : ∀ g l : Γ, c g l • w.val = M.ρ g (a l) - a (g * l) + a g⟩ :=
    (ker_mkQ _).le hw
  have hw_fixed (g : Γ) : M.ρ g w.val = w.val := w.property g
  let z (g : Γ) (q : Γ ⧸ U.toSubgroup) : M := c g (g⁻¹ • q) • w.val - a g
  have z_cocycle (g l : Γ) : z (g * l) = z g + N.ρ g (z l) := by
    funext q
    have h_q : (l : Γ ⧸ U.toSubgroup) * (l⁻¹ • g⁻¹ • q) = g⁻¹ • q := by simp [smul_eq]
    -- `ha g l` and the carry cocycle at `(g, l, l⁻¹ • g⁻¹ • q)`
    linear_combination (norm :=
      (simp [z, N, h_q, hw_fixed, mul_smul, sub_smul]
       abel)) -ha g l - carry_cocycle g l (l⁻¹ • g⁻¹ • q) • w.val
  obtain ⟨η, hη : ∀ g : Γ, z g = N.ρ g η - η⟩ :=
    hilbert90_funModule (K := K) U ⟨z, by fun_prop, z_cocycle⟩
  -- By `carry_max` the function below is `w` at `q = 1` and `0` elsewhere, minus `D η`, so its
  -- sum is `w`. It is invariant, so its sum is a norm by `shapiro_H0`.
  have h_invariant : (fun q : Γ ⧸ U.toSubgroup ↦ w.val - c q γ • w.val) - D η ∈ N.H0 := by
    refine fun g ↦ funext fun q ↦ ?_
    have hD_hη : D (z g) q = D (N.ρ g η - η) q := by rw [hη g]
    -- `hη g` and the carry cocycle at `(g, g⁻¹ • q, γ)`
    linear_combination (norm :=
      (simp [z, N, D, smul_eq, mul_assoc, hw_fixed, sub_smul]
       abel)) hD_hη - carry_cocycle g (g⁻¹ • q) γ • w.val
  obtain ⟨y, hy⟩ : ∃ y : ↥(M.restrictTo U.toSubgroup).H0,
      (fun q : Γ ⧸ U.toSubgroup ↦ M.ρ q.out y) =
        (fun q : Γ ⧸ U.toSubgroup ↦ w.val - c q γ • w.val) - D η :=
    shapiro_H0 U ⟨_, h_invariant⟩
  -- Summing `hy` over the cosets: the left side is the norm of `y`, the right side is `w`.
  refine ⟨y, ?_⟩
  show M.sum U (fun q ↦ M.ρ q.out y) = w.val
  rw [hy]
  simp [U, D, carry_max, sum_shift, sum, sub_smul]

/-- Let `χ : Γ → ℚ/ℤ` be a continuous character and `U` its kernel, an open subgroup of `Γ`. A class
in `H²(Γ, Ωˣ)` dies on `U` exactly when it is a symbol `(χ, w)` with `w` in `Kˣ`; and for a
`Γ`-invariant `w` in `Ωˣ` the symbol `(χ, w)` is zero exactly when `w` is a norm
`New.DiscreteModule.corestrictH0 U y` of a `U`-invariant `y`. -/
lemma QZChar.cyclicClass_spec (χ : ↥(QZChar Γ)) :
    let U := OpenSubgroup.mk (ker χ) (isOpen_ker χ)
    -- (a) the classes that die on `U` are the symbols of `χ` with elements of `Kˣ`
    (∀ x : (unitsModule Γ).H2,
      (unitsModule Γ).resH2 U x = 0 ↔
        ∃ w : Kˣ, x = cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul w))) ∧
    -- (b) a symbol of `χ` is zero exactly on the norms from `U`
    ∀ w : (unitsModule Γ).H0,
      cyclicClass (unitsModule Γ).ρ χ w = 0 ↔
        ∃ y : ↥((unitsModule Γ).restrictTo U).H0, corestrictH0 U y = w.val := by
  intro U
  refine ⟨fun x ↦ ⟨exists_eq_cyclicClass_of_resH2_eq_zero χ x, ?_⟩,
    fun w ↦ ⟨exists_corestrictH0_eq_of_cyclicClass_eq_zero (K := K) χ w, ?_⟩⟩
  · -- A symbol `(χ, w)` with `w` in `Kˣ` dies on `U`, which fixes `w` and kills `χ`.
    rintro ⟨w, rfl⟩
    refine resH2_cyclicClass_eq_zero (one_smul ℕ _) fun u : U.toSubgroup ↦ ?_
    exact ⟨(ofBase Γ Ω (.ofMul w)).property u, (one_smul ℕ (χ.val u)).trans u.property⟩
  · -- The symbol of `y` on `U` belongs to the zero character, so it is the restriction of the
    -- zero class, and the symbol of the norm of `y` is the index of `U` times that class.
    rintro ⟨y, hy⟩
    have h_zero : QZChar.comap (subgroupIncl U) χ = 0 :=
      Subtype.ext (funext fun u : U.toSubgroup ↦ u.property)
    rw [cyclicClass_corestrictH0 U χ y hy 0, smul_zero]
    rw [h_zero, map_zero, map_zero, AddMonoidHom.zero_apply]

variable [IsAlgClosed Ω] [Module.Finite K L] [Algebra.IsSeparable K L]

/-- Let the open subgroup `U` of `Γ` act on `Ω` as the Galois group of `Ω / L`, with `L / K` finite
separable and `Ω` algebraically closed. Then the norm from `U` to `Γ`
(`New.DiscreteModule.corestrictH0`) of a unit `y` of `L` is its field norm to `K`. -/
lemma corestrictH0_ofBase_eq_norm (U : OpenSubgroup Γ) [IsProGalois U.toSubgroup L Ω] (y : Lˣ) :
    (unitsModule Γ).corestrictH0 U (DiscreteUnits.ofBase U.toSubgroup Ω (Additive.ofMul y)) =
      DiscreteUnits.ofBase Γ Ω (Additive.ofMul (y.map (Algebra.norm K))) := by
  -- Both sides are products of conjugates of `y`: over the cosets `gU` on the left, over the
  -- `K`-embeddings of `L` on the right. Restriction to `L` matches the two index sets.
  obtain ⟨h_fix : U.toSubgroup = fixingSubgroup Γ (Set.range (algebraMap L Ω)),
    h_index : U.toSubgroup.index = Module.finrank K L⟩ :=
    eq_fixingSubgroup_of_isProGalois (L := L) (V := U.toSubgroup)
  let res (x : Γ ⧸ U.toSubgroup) : L →ₐ[K] Ω := (toAlgHom K Ω x.out).domRestrict L
  -- Two elements with the same restriction differ by an element fixing `L`, that is, of `U`.
  have res_inj : Injective res := fun x x' h_res ↦ by
    refine out_equiv_out.mp (leftRel_apply.mpr (h_fix.ge ?_))
    -- `res x l` is `x.out • l`, with `l` viewed in `Ω`.
    have h_smul_eq (l : L) : x'.out • algebraMap L Ω l = x.out • algebraMap L Ω l :=
      (DFunLike.congr_fun h_res l).symm
    simpa [mem_fixingSubgroup_iff, mul_smul, inv_smul_eq_iff] using h_smul_eq
  -- There are at most `[L : K] = [Γ : U]` embeddings.
  have res_bij : Bijective res :=
    res_inj.bijective_of_nat_card_le ((card_algHom_le_finrank K L Ω).trans h_index.ge)
  refine DiscreteUnits.ext ?_
  suffices h_prod : ∏ x : Γ ⧸ U.toSubgroup, x.out • algebraMap L Ω y = ∏ σ : L →ₐ[K] Ω, σ y by
    simpa [corestrictH0, norm_eq_prod_embeddings, sum] using h_prod
  exact Finset.prod_bijective res res_bij (by simp) fun x _ ↦ rfl

/-- If the kernel of the character `χ : Γ → ℚ/ℤ` is the Galois group of `Ω / L` (`J`), with `L / K`
finite separable and `Ω` algebraically closed, then the symbol `(χ, x)` (`New.cyclicClass`) of `x`
in `Kˣ` vanishes exactly when `x` is the norm of a unit of `L`. -/
lemma cyclicClass_eq_zero_iff_norm {χ : QZChar Γ} [J : IsProGalois (ker χ) L Ω] (x : Kˣ) :
    cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x)) = 0 ↔
      ∃ z : Lˣ, z.map (Algebra.norm K) = x := by
  -- By `cyclicClass_spec` the symbol vanishes exactly on norms from the kernel of `χ`, whose
  -- invariants are the units of `L`; `corestrictH0_ofBase_eq_norm` identifies this norm with the
  -- field norm.
  rw [(cyclicClass_spec χ).right]
  refine (ofBase_bijective (K := L) _).surjective.exists.trans ?_
  simp [corestrictH0_ofBase_eq_norm, DiscreteUnits.ext_iff, Units.ext_iff]

end New

end CyclicNorm

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.KummerFiniteness
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isLocalGalois_padic
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The order at the maximal ideal as an additive map. Let `L` be a local field
(`New.IsLocalGalois Γ L A`) with absolute value `|x| = A.valuation x`, `π` a uniformiser and `Y` an
additive group isomorphic to `Lˣ` (by `y`). Then some surjective `f : Y → ℤ` has
`|y a| = |π| ^ n` exactly when `f a = n`. -/
lemma New.IsLocalGalois.exists_surjective_ord {Γ L Ω : Type} [Group Γ] [TopologicalSpace Γ]
    [Field L] [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    (hLocal : IsLocalGalois Γ L A) {π : Lˣ} (hπ : IsUniformiser A π.val) {Y : Type} [AddCommGroup Y]
    (y : Y ≃+ Additive Lˣ) :
    ∃ f : Y →+ ℤ, Function.Surjective f ∧ ∀ (a : Y) (n : ℤ),
      A.valuation.comap (algebraMap L Ω) (y a).toMul = A.valuation.comap (algebraMap L Ω) π ^ n ↔
        f a = n := by
  set w : Valuation L A.ValueGroup := A.valuation.comap (algebraMap L Ω)
  have h_ord_exists : ∀ a : Y, ∃ n : ℤ, w (y a).toMul = w π ^ n :=
    fun a ↦ hπ.exists_valuationVia_eq_zpow hLocal _ (y a).toMul.ne_zero
  choose ord h_ord using h_ord_exists
  have hπ_pos : 0 < w π := by simp [w, pos_iff]
  have ord_eq {a : Y} {n : ℤ} (h_val : w (y a).toMul = w π ^ n) : ord a = n :=
    zpow_right_injective₀ hπ_pos hπ.valuationVia_lt_one.ne ((h_ord a).symm.trans h_val)
  have ord_add (a b : Y) : ord (a + b) = ord a + ord b :=
    ord_eq <| by
      rw [zpow_add₀ hπ_pos.ne', ← h_ord, ← h_ord]
      simp [w]
  refine ⟨AddMonoidHom.mk' ord ord_add, fun n ↦ ?_, fun a n ↦ ⟨ord_eq, ?_⟩⟩
  · -- `f` is onto: `n` is the order of `π ^ n`.
    exact ⟨y.symm (n • .ofMul π), ord_eq (by simp)⟩
  · rintro rfl
    exact h_ord a

end LocalPowerIndex

/-!
## Kummer count and finiteness of continuous 1-cocycles

`New.DiscreteUnits` is Ωˣ written additively, `New.unitsModule` the same as a discrete Γ-module, and
`New.Z1` the module of continuous 1-cocycles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCompletion
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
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

/-- A number field with an algebra map into `Ω` is an embedded number field. -/
instance instEmbeddedNumberFieldOfNumberFieldOfAlgebraΩ {K : Type*} [Field K] [NumberField K] [Algebra K Ω] : EmbeddedNumberField K where

variable {K : Type*} [Field K] [EmbeddedNumberField K] (v : FinPlace K)
  (p : ℕ) [f : Fact (Nat.Prime p)]
  (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

-- The instance binders `f` and `a` are named so that they can be passed to `IsCompletionEmb`.
variable (A : ClosurePlace) [a : Algebra (LocField v) (PadicAlgCl p)] (j : Ω →+* PadicAlgCl p)

/-- An embedding of the completion `K_v = LocField v` in `ℚ̄_p` (the algebra structure) and an
embedding `j : Ω → ℚ̄_p` that fit together: the first is continuous and induces the integers of
`K_v`, `j` agrees with it on `K`, and `j` pulls the integers of `ℚ̄_p` back to `A`. -/
structure IsPadicAt : Prop where
  /-- The map from `K_v` to `ℚ̄_p` is continuous. -/
  continuous : Continuous (algebraMap (LocField v) (PadicAlgCl p))
  /-- The integers of `ℚ̄_p` meet `K_v` (the `_`) in its ring of integers `LocInt v`. -/
  valRingBelow_eq : valRingBelow _ (intQpBar p) = LocInt v
  /-- The integers of `ℚ̄_p` pull back under `j` to `A`. -/
  comap_eq : (intQpBar p).comap j = A
  /-- On `K`, the embedding `j` agrees with the map through `K_v`. -/
  map_algebraMap (x : K) :
      j (algebraMap K Ω x) = algebraMap (LocField v) (PadicAlgCl p) (algebraMap K (LocField v) x)

/-- The decomposition group of `A` acts on `ℚ̄_p` as its Galois group over the completion
`LocField v`. The embedding of `LocField v` in `ℚ̄_p` is continuous and induces the integers
`LocInt v`. The map `j : Ω → ℚ̄_p` is an equivariant `K`-embedding that induces `A`. -/
class IsCompletionEmb extends MulSemiringAction (decompGroup Γ A) (PadicAlgCl p),
  IsLocalGalois (decompGroup Γ A) (LocField v) (intQpBar p), IsPadicAt v p A j where
  /-- The embedding `j` commutes with the action of the decomposition group. -/
  equivariant (g : decompGroup Γ A) (x : Ω) : j (g • x) = g • j x

variable {v p A}

/-- The place of `Ω` induced by an embedding `j` in `ℚ̄_p` lies over the prime of `K` induced by the
restriction of `j`. -/
lemma isPlaceOver_placeOfEmb :
    IsPlaceOver ((intQpBar p).comap j) (placeOfEmb (j.comp (algebraMap K Ω))) := by
  simp [IsPlaceOver, comap_apply_lt_one_iff]

end CompletionEmbedding

/-!
## The decomposition group as a local Galois group; orders and towers

For a map `x : G → M` with `x(gk) = x(g) + a(g)x(k)`, the zero set of `x` is a subgroup when `a` is
a monoid homomorphism (`New.cocycleKer`).

For a place `A` of `Ω` over the prime `v` of `K`, the field fixed by `decompGroup Γ A` is a local
field with the residue field of `v`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinMap
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions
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

/-- g lies in the kernel of χ exactly when `abelianLift χ` kills the class of g. -/
lemma QZChar.mem_ker_iff_abelianLift_eq_one [IsTopologicalGroup Γ] (χ : QZChar Γ) (g : Γ) :
    g ∈ ker χ ↔ abelianLift χ (g : TopologicalAbelianization Γ) = 1 :=
  Iff.rfl

/-! ### The global Artin map -/

/- `χ` is a character of `Γ` and `L` a number field over `K`. -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.IdelicThetaSum
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Continuous end GRHReadable.Continuous
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Idelic theta sums over principal ideles as Riemann sums

This file proves the lattice-sum estimate behind the continuation of Hecke `L`-functions to
`s = 1`. Ideles are pairs of a unit of the Minkowski space `mixedSpace K` and a finite idele. The
file defines the principal ideles, the module of an idele, an adelic tent and its theta sum over
the principal ideles. It writes theta sums as Riemann sums over the image of `K`. It shows that
`thetaSum d (r / 3) b` depends, up to an error, only on the module of `b`.

## Main definitions and results

* `New.ZetaIntegral.principalIdeles`: the image of `Kˣ` in the idele group;
  `New.ZetaIntegral.ideleModule` is the module of an idele.
* `New.ZetaIntegral.adelicTent r d`: a tent of height and radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.ZetaIntegral.thetaSum d r b`: the sum of the tent over the coset of `b` modulo the
  principal ideles. `New.ZetaIntegral.exists_abs_sub_thetaSum_le_mul_rpow`: `thetaSum d (r / 3) b`
  depends only on the module `l` of `b`, up to an error: for each `l > 0` some `i` has
  `|i - thetaSum d (r / 3) b| ≤ C * l ^ δ * thetaSum d r b` for all `b` of module `l`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

noncomputable section

section IdelicThetaSum

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Metric _root_.NumberField.mixedEmbedding _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal _root_.Module _root_.Algebra _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.ContinuousLinearMap _root_.MeasureTheory.Measure.ContinuousLinearMap _root_.Units _root_.NumberField.Units _root_.GRHReadable.Continuous _root_.Continuous _root_.Real

namespace New.ZetaIntegral

/-! ### The principal ideles, the module and the test function -/

/-- The subgroup of principal ideles: the image of K^× in the idele group. -/
def principalIdeles (K : Type*) [Field K] [NumberField K] : Subgroup ((mixedSpace K)ˣ × (𝔸f K)ˣ) :=
  ((Units.map (mixedEmbedding K).toMonoidHom).prod principalIdele).range

variable {K : Type*} [Field K] [NumberField K]
  (r : ℝ) (d : (𝔸f K)ˣ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ)

/-- The module of an idele, a homomorphism to ℝ: the absolute value of the norm to ℝ of its
infinite part times the module `New.finIdeleAbs` of its finite part. -/
def ideleModule : (mixedSpace K)ˣ × (𝔸f K)ˣ →* ℝ :=
  (normHom.toMonoidHom.comp ((Algebra.norm ℝ).comp (coeHom (mixedSpace K)))).coprod
    (finIdeleAbs (E := K))

open scoped _root_.Classical in
/-- The function on adeles x = (x_∞, x_f) equal to the tent max(r − dist(x_∞, 1), 0) if x_f lies
in 1 + d⁻¹Ô, and 0 otherwise. -/
@[simp]
def adelicTent (x : mixedSpace K × 𝔸f K) : ℝ :=
  if d.val * (x.snd - 1) ∈ Ô K then max (r - dist x.fst 1) 0 else 0

/-! ### Continuity, scaling and supports -/

@[simp]
lemma ideleModule_pos : 0 < ideleModule a := mul_pos (a.fst.map (norm ℝ)).norm_pos ideleAbs_pos

/-- The module of an idele is continuous. -/
@[fun_prop]
lemma continuous_ideleModule : Continuous (ideleModule (K := K)) := by
  classical
  have h_inf : Continuous fun x : (mixedSpace K)ˣ ↦ |norm ℝ x.val| :=
    (continuous_det.comp ((mul ℝ (mixedSpace K)).continuous.comp continuous_val)).abs
  have h_fin : Continuous (finIdeleAbs (E := K)) :=
    continuous_ideleAbs.comp (units_map _ (prodMk_right _))
  exact h_inf.fst'.mul h_fin.snd'

@[fun_prop]
lemma continuous_adelicTent : Continuous (adelicTent r d) := by
  -- The condition on the finite part cuts out a clopen set, on which the tent is continuous.
  have h_clopen : IsClopen {x : mixedSpace K × 𝔸f K | d.val * (x.snd - 1) ∈ Ô K} :=
    IsClopen.preimage ⟨isCompact_Ô.isClosed, isOpen_Ô⟩ (by fun_prop)
  exact h_clopen.continuous_indicator (by fun_prop)

/-- The product formula: a principal idele has module one. -/
@[simp]
lemma ideleModule_principal_eq_one : ∀ γ : principalIdeles K, ideleModule γ.val = 1 := by
  -- The finite part of the module of `x` is `|norm ℚ x|⁻¹` (`finIdeleAbs_principalIdele`), so it is
  -- enough to compare the two norms of `x`; the matrices of multiplication by `x` in
  -- `latticeBasis K` and `integralBasis K` have the same entries.
  have h_norm (x : K) : norm ℝ (mixedEmbedding K x) = norm ℚ x := by
    simp [← map_mul, norm_eq_matrix_det (latticeBasis K), norm_eq_matrix_det (integralBasis K),
      Matrix.det_apply', leftMulMatrix_eq_repr_mul, latticeBasis_repr_apply]
  simp [principalIdeles, ideleModule, finIdeleAbs_principalIdele, field, h_norm]

/-! ### Theta sums as Riemann sums over the image of `K` -/

end New.ZetaIntegral

end IdelicThetaSum

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermitianMatrices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Determinants of positive semidefinite matrices, principal minors and hermitian involutions

The file proves inequalities and identities for complex matrices. The norm of a matrix is the `L²`
operator norm, and `≤` between matrices is the positive semidefinite order. It also studies a
hermitian involution `J` and its unitary group `New.U J`, the group of invertible matrices `g` with
`gᴴ * J * g = J`, with real coordinates on skew-hermitian matrices. For signs `ε i = ±1`,
`New.signMatrix ε` is their diagonal matrix and `New.USign ε` its unitary group.

## Main definitions and results

* `New.norm_det_le_norm_det_of_posSemidef`: `0 ≤ P ≤ Q` implies `|det P| ≤ |det Q|`.
* `New.norm_det_sq_le_of_posSemidef`: if the block matrix with rows `(P, A)` and `(B, Q)` is
  positive semidefinite, then `|det A|² ≤ |det P| |det Q|`.
* `New.principalMinor`: the principal minor on the indices satisfying a predicate `p`.
* `New.jacobi_complementary_minor`: Jacobi's theorem, the principal minors of `x⁻¹` from the
  complementary principal minors of `x`.
* `New.IsHermitianInvolution J`: `J` is hermitian and `J * J = 1`. Examples are `1` and the diagonal
  matrices of signs `New.signMatrix ε`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Haar.TotalMass` for sources.
-/

/-! ## Positive semidefinite matrices -/

/-!
## Principal minors and Jacobi's complementary minor theorem

* `New.principalMinor_eq_det`: the principal minor of `x` on the indices satisfying `p` is the
  determinant of the matrix with the rows of `x` on `p` and those of `1` off `p`. Most identities of
  this section are reduced to determinants in this way.
* `New.U.principalMinor_coe_inv`, `New.U.principalMinor_compl`: inverse and complementary minors in
  `New.USign ε`. This is the group of `g` in `GL n ℂ` with `gᴴ J g = J`, for the diagonal matrix
  `J = New.signMatrix ε` of signs `ε i = ±1`.
-/

section PrincipalMinors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.ComplexConjugate _root_.MatrixOrder _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.CStarAlgebra

namespace New

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Definition and the operator norm bound -/

variable {x b : Matrix n n ℂ} {p : n → Prop} [DecidablePred p] {ε : n → ℤˣ} (g : USign ε)

-- lets `aesop` reduce an equality of two determinants to an equality of the two matrices
attribute [local aesop 1%] congr

/-! ### Principal minors as determinants -/

/-! ### Special cases, products and reindexing -/

/-! ### Indefinite unitary groups, and the bound for the determinant -/

/-- For `g` in `USign ε = U (signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε i = ±1`, the principal minor on the complement of `p` is `det g` times the conjugate of the
principal minor on `p`. -/
theorem U.principalMinor_compl :
    principalMinor g (fun i : n ↦ ¬p i) = g.val.val.det * conj (principalMinor g p) := by
  -- Jacobi's identity for `g⁻¹`, whose minor on `p` is the conjugate of that of `g`.
  have h_inv : principalMinor (g.val.val : Matrix n n ℂ)⁻¹ p = conj (principalMinor g p) := by
    rw [← coe_units_inv, ← InvMemClass.coe_inv, principalMinor_coe_inv]
  rw [← h_inv, jacobi_complementary_minor g.val.det_ne_zero, mul_div_cancel₀ _ g.val.det_ne_zero]

end New

end PrincipalMinors

namespace New

/-!
## Hermitian involutions and coordinates on skew-hermitian matrices

* `New.skewOfReal`, `New.skewCoords`: real coordinates on skew-hermitian matrices. The `n²`
  coordinates are held in a real `n × n` matrix.
-/

/-!
## Norms and determinants in the unitary group of a hermitian involution

* `New.U.norm_det`: the determinant of `g` in `New.U J` has absolute value `1`.
-/

section UnitaryNorm

open _root_.GRHReadable.Matrix _root_.Matrix _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.IsHermitianInvolution

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  [IsHermitianInvolution (n := n) J] (g : U J)

/-- For a hermitian involution `J` and `g` in `U J`, the group of `g` with `gᴴ * J * g = J`, the
inverse of `g` has the operator norm of `g`. -/
theorem U.norm_inv : ‖g⁻¹.val.val‖ = ‖g.val.val‖ := by
  -- `g⁻¹ = J * gᴴ * J` with `J` unitary, and the conjugate transpose keeps the operator norm
  have hJ : J ∈ unitary (Matrix n n ℂ) := IsHermitianInvolution.mem_unitary
  calc
    ‖g⁻¹.val.val‖ = ‖J * g.val.valᴴ * J‖ := by rw [coe_inv mul_self]
    _ = ‖J * g.val.valᴴ‖ := norm_mul_mem_unitary (J * g.val.valᴴ) hJ
    _ = ‖g.val.valᴴ‖ := norm_mem_unitary_mul g.val.valᴴ hJ
    _ = ‖g.val.val‖ := l2_opNorm_conjTranspose g.val.val

/-- For a hermitian involution `J` in positive dimension, every element of `U J`, the group of `g`
with `gᴴ * J * g = J`, has operator norm at least `1`. -/
theorem U.one_le_norm [Nonempty n] : 1 ≤ ‖g.val.val‖ := by
  refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
  calc
    (1 : ℝ) = ‖g⁻¹.val.val * g.val.val‖ := by simp
    _ ≤ ‖g.val.val‖ ^ 2 := (norm_mul_le _ _).trans_eq (by rw [norm_inv g, pow_two])

end UnitaryNorm

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.CayleyChart
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Haar end GRHReadable.New.Haar
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cayley chart and an explicit Haar measure on the unitary group U(J)

For a hermitian involution J, this file builds an explicit Haar measure on the unitary group
`New.U J` through the Cayley chart and shows how it transforms. The Jacobians of the chart are
computed from the logarithmic derivative `Φᴴ J dΦ`, with real coordinates on skew-hermitian
matrices.

## Main definitions and results

* `New.logDerivU`: the form `Φᴴ J dΦ` of a map `Φ` to `New.U J`; it is skew-hermitian
  (`New.conjTranspose_logDerivU`).
* `New.HasGaussianIntegral.measurePreserving`,
  `New.HasGaussianIntegral.exists_measurePreserving_equiv`: a linear isomorphism that matches the
  forms of two volumes normalised by `New.HasGaussianIntegral` preserves measure.
* `New.cayleyChart`: the chart y ↦ 2 (1 - X)⁻¹ - 1, X = J⁻¹ (`New.skewOfReal` y) / 2, which is
  (1 + X)(1 - X)⁻¹ where 1 - X is invertible; its density is `New.cayleyDensity`.
* `New.haarU`, `New.lintegral_eq_cayleyChart`: the measure, and integrals against it in the chart.
* `New.cayleyChart_jacobian`: the Jacobian of q ↦ a · cayleyChart J (y q) · b.
* `New.measurePreserving_haarU`: maps g ↦ a g b of unitary groups, for suitable a and b, preserve
  `New.haarU`. It follows that `New.haarU` is a Haar measure.

Notions from other files:

* `New.skewOfReal`, `New.skewCoords`: real coordinates on skew-hermitian matrices: the imaginary
  parts of the diagonal entries, and orthonormal coordinates of one entry in each pair off it.
* `New.HasGaussianIntegral a q`: the volume gives `exp (-t * q)` the integral `(π / t) ^ a` for
  all `t > 0`.

## Relation to the literature

Part of a known result: the Haar measure of U(J) in Cayley coordinates.
-/

noncomputable section

namespace New

/-!
## Skew coordinates, U(J) as a closed set, and determinants

* `New.isClosedEmbedding_U`, `New.continuous_U_iff_matrix`: U(J) has the topology of a closed set of
  matrices.
-/

/-! ## The logarithmic derivative, Jacobians of congruences, measure-preserving maps -/

/-!
## The Cayley chart and the Haar measure on U(J)

* `New.Haar.lintegral_chart_rotate_le`: an injective parametrisation, rotated by a generic scalar,
  integrates to at most the full integral.

No chart is assumed to cover almost all of U(J). Instead, rotating by a generic scalar e^{it} moves
almost all points of any parametrisation into the Cayley chart.
-/

section CompactDualMeasure

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.IsHermitianInvolution _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype _root_.GRHReadable.New.Haar

section

variable {n : Type} [Fintype n] [DecidableEq n] (J J' : Matrix n n ℂ) [IsHermitianInvolution J]
  (y : Matrix n n ℝ)

section

variable {J J' y} [IsHermitianInvolution J']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Let S = `New.skewOfReal` y be the skew-hermitian matrix with coordinates y, put X = J⁻¹S/2, and
assume that `cayleyDenom J y` = 1 − X has nonzero determinant. Then the Cayley chart `cayleyChart J`
(the element 2(1 − X)⁻¹ − 1 of U(J)) is differentiable at y. Moreover, the linear map
v ↦ `skewCoords`(Φ(y)ᴴ J dΦ_y(v)), which is the form Jg⁻¹dg pulled back by Φ = `cayleyChart J` and
written in real coordinates, has absolute determinant `cayleyDensity J y` =
(|det J| · |det(1 − X)|²)^(−N), where N = card n. -/
theorem abs_det_logDerivU_cayleyChart (h_det : (cayleyDenom J y).det ≠ 0) :
    DifferentiableAtU (cayleyChart J) y ∧
    |(skewCoords ∘ₗ logDerivU (cayleyChart J) y).det| = cayleyDensity J y :=
  ⟨differentiableAtU_cayleyChart h_det, abs_det_skewCoords_comp_logDerivU_cayleyChart h_det⟩

/-! ### Invariance -/

end

end

end CompactDualMeasure

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.GramPolar
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The polar formula for the Gram map on bases

Let `J` be a hermitian involution of size `r` and `G = U(J)`, with the compact dual Haar measure
`dγ` (`New.haarU`). A basis `Y` whose Gram matrix `T = Yᴴ J Y` is near `J` is `γ σ(T)`, with `γ` in
`G` and `σ` a local section of the Gram map (`New.exists_isGramSection`).

* `New.IsGramSection.lintegral_eq`: the polar formula `dY = (vol U(r) / 2 ^ r) dγ dT`, where
  `vol U(r)` is `New.volU r`. The Jacobian is computed on tangent vectors: `Yᴴ J dY` has hermitian
  part `dT / 2`, and for fixed `T` it is `σᴴ (J γ⁻¹ dγ) σ`, which is skew-hermitian. The constant
  does not depend on the signature of `J`.

Notions from other files:
* `IsHermitianInvolution J`: the complex matrix `J` is hermitian and `J * J = 1`;
* `U J`: the group of `g` with `gᴴ * J * g = J`, where `volume` is the Haar measure `New.haarU J`,
  normalized so that it has mass `1` for `J = 1`;
* `gramCoords J Y`: the real coordinates of the hermitian matrix `Yᴴ * J * Y`;
* `cayleyChart J`: the Cayley parametrization of almost all of `U J` by real matrices `y` with
  `(cayleyDenom J y).det ≠ 0`; the density of the Haar measure there is `cayleyDensity J y` divided
  by `volU r`;
* `logDerivU (cayleyChart J) y`: the linear map `v ↦ γᴴ J dγ(v)`, with `γ = cayleyChart J y`;
* `skewAddHerm`: the linear equivalence from pairs of real matrices to complex matrices; its inverse
  sends `X` to the coordinates of the hermitian matrix `X + Xᴴ` and of the skew-hermitian matrix
  `(X - Xᴴ) / 2`.

## Relation to the literature

Known result: the invariant measure `dY / dT` on tuples of vectors with a given Gram matrix. Source:
C. L. Siegel, Über die analytische Theorie der quadratischen Formen, Ann. of Math. 36 (1935).
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.Fintype _root_.ENNReal _root_.Matrix.Norms.L2Operator _root_.Filter _root_.Topology

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n]
  {J : Matrix ι ι ℂ} [IsHermitianInvolution J]

/-- The Haar measure of `U J` is invariant under right translations. -/
instance instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume : (volume (α := U J)).IsMulRightInvariant :=
  ⟨fun g ↦ (measurePreserving_haarU 1 g 1 (.mulRight g) (by simp [mem_U.1 g.2]) (by simp)).map_eq⟩

omit [Fintype n] [IsHermitianInvolution J] in
theorem gramCoords_U_mul (g : U J) (Y : Matrix ι n ℂ) :
    gramCoords J ((g : Matrix ι ι ℂ) * Y) = gramCoords J Y := by
  rw [gramCoords, U.gram_invariant, gramCoords]

/-- Almost every element `g` of `U(J)`, for its Haar measure, has no eigenvalue `-1`. -/
theorem ae_isUnit_add_one : ∀ᵐ g : U J, IsUnit ((g : Matrix ι ι ℂ) + 1) := by
  have h_chart : ∀ᵐ g : U J, ∃ y, (cayleyDenom J y).det ≠ 0 ∧ cayleyChart J y = g :=
    measurableEmbedding_cayleyChart.ae_map_iff.2 (.of_forall fun ⟨y, hy⟩ ↦ ⟨y, hy, rfl⟩)
  filter_upwards [h_chart]
  rintro _ ⟨y, hy, rfl⟩
  have h_eq : (cayleyChart J y : Matrix ι ι ℂ) + 1 = (2 : ℂ) • (cayleyDenom J y)⁻¹ :=
    sub_add_cancel _ _
  simp [h_eq, isUnit_iff_isUnit_det, hy]

namespace IsGramSection

variable {V S : Set (Matrix ι ι ℝ)} {σ : Matrix ι ι ℝ → Matrix ι ι ℂ}

/-- Let `σ` be a differentiable section of the Gram map over the open set `V` (`IsGramSection`), and
let `γ = cayleyChart J`, with `cayleyDenom J y` invertible. At `t ∈ V`, let
`T(t', s) = σᴴ (γᴴ J dγ_y s) σ + σᴴ J dσ_t t'`. In coordinates via `skewAddHerm.symm`
(`Z ↦ (Z + Zᴴ, (Z - Zᴴ)/2)`), `|det T| = ‖det σ t‖ ^ (2 card ι) · cayleyDensity J y`. -/
theorem abs_det_skewAddHerm_symm_comp (hσ : IsGramSection J V σ) {t y : Matrix ι ι ℝ}
    (ht : t ∈ V) (hy : (cayleyDenom J y).det ≠ 0)
    {T : Matrix ι ι ℝ × Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℂ}
    (hT : ∀ p : Matrix ι ι ℝ × Matrix ι ι ℝ, T p =
      (σ t)ᴴ * logDerivU (cayleyChart J) y p.2 * σ t + (σ t)ᴴ * J * fderiv ℝ σ t p.1) :
    |(skewAddHerm.symm.toLinearMap ∘ₗ T).det| =
      ‖(σ t).det‖ ^ (2 * card ι) * cayleyDensity J y := by
  -- The first summand is skew-hermitian and the hermitian part of the second is `dt / 2`.
  obtain ⟨h_diff, h_density⟩ := abs_det_logDerivU_cayleyChart hy
  let W (v : Matrix ι ι ℝ) : Matrix ι ι ℂ := (σ t)ᴴ * logDerivU (cayleyChart J) y v * σ t
  have h_skew (v : Matrix ι ι ℝ) : (W v)ᴴ = -W v := by
    simp [W, conjTranspose_logDerivU h_diff, Matrix.mul_assoc]
  have h_herm (p : Matrix ι ι ℝ × Matrix ι ι ℝ) : (skewAddHerm.symm (T p)).1 = p.1 := by
    have h_sum : T p + (T p)ᴴ =
        (σ t)ᴴ * J * fderiv ℝ σ t p.1 + (fderiv ℝ σ t p.1)ᴴ * J * σ t := by
      rw [hT, conjTranspose_add, h_skew]
      simp only [W, conjTranspose_mul, conjTranspose_conjTranspose,
        IsHermitianInvolution.isHermitian.eq, Matrix.mul_assoc]
      abel
    rw [skewAddHerm_symm_apply, h_sum]
    exact hσ.skewCoords_fderiv_gram ht p.1
  let B : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ := skewCoords ∘ₗ LinearMap.mulLeftRight ℝ ((σ t)ᴴ, σ t) ∘ₗ
    skewOfReal ∘ₗ skewCoords ∘ₗ logDerivU (cayleyChart J) y
  have h_second (v : Matrix ι ι ℝ) : (skewAddHerm.symm (T (0, v))).2 = B v := by
    have h_half : (2⁻¹ : ℂ) • (T (0, v) - (T (0, v))ᴴ) = W v := by
      simp [hT, h_skew, ← two_smul ℂ, smul_smul, W]
    simp [B, W, skewAddHerm_symm_apply, h_half,
      skewOfReal_skewCoords (conjTranspose_logDerivU h_diff v)]
  rw [Haar.det_eq_mul_of_fst_eq_of_snd_eq LinearMap.id B h_herm h_second, LinearMap.det_id,
    one_mul, ← h_density]
  exact abs_det_skew_congruence (.refl ℝ (Matrix ι ι ℝ)) (σ t)
    (skewCoords ∘ₗ logDerivU (cayleyChart J) y)

/-- Let `J` be a hermitian involution, `σ` a section of the Gram map over `V`, `t ∈ V`, and `y` real
with `det (cayleyDenom J y) ≠ 0`. Then the map `(t, y) ↦ γ(y) σ(t)`, with `γ = cayleyChart J` the
Cayley chart, is differentiable at `(t, y)`. The absolute value of its Jacobian is the density
`New.cayleyDensity J y`, which is the absolute Jacobian of `J γ⁻¹ dγ`. The Jacobian is read in the
real coordinates `skewAddHerm.symm`, which send a complex matrix `Z` to the coordinates of the
hermitian matrix `Z + Zᴴ` and of the skew-hermitian matrix `(Z - Zᴴ) / 2`. -/
theorem exists_hasFDerivAt_cayleyChart_mul (hσ : IsGramSection J V σ) {t y : Matrix ι ι ℝ}
    (ht : t ∈ V) (hy : (cayleyDenom J y).det ≠ 0) :
    ∃ D : (Matrix ι ι ℝ × Matrix ι ι ℝ) →L[ℝ] Matrix ι ι ℂ,
      HasFDerivAt
        (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ (cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1) D
        (t, y) ∧
      |(skewAddHerm.symm.toLinearMap ∘ₗ D.toLinearMap).det| = cayleyDensity J y := by
  -- Multiplication by `Yᴴ J`, with `Y = γ(y) σ(t)`, has the Jacobian `‖det σ‖ ^ (2 r)`, which is
  -- also the factor in the Jacobian of `Yᴴ J dY`.
  let g : Matrix ι ι ℂ := cayleyChart J y
  have h_fst := (hσ.differentiableAt ht).hasFDerivAt.comp (f := Prod.fst) (t, y) hasFDerivAt_fst
  have h_snd := (differentiableAtU_cayleyChart hy).hasFDerivAt.comp (f := Prod.snd) (t, y)
    hasFDerivAt_snd
  obtain ⟨D, hD, hD_apply⟩ : ∃ D, HasFDerivAt
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ (cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1) D (t, y) ∧
      ∀ p, D p = g * fderiv ℝ σ t p.1 +
        fderiv ℝ (fun x ↦ (cayleyChart J x : Matrix ι ι ℂ)) y p.2 * σ t :=
    ⟨_, h_snd.mul' h_fst, fun _ ↦ rfl⟩
  refine ⟨D, hD, ?_⟩
  set P : Matrix ι ι ℂ := (g * σ t)ᴴ * J
  have h_tangent (p : Matrix ι ι ℝ × Matrix ι ι ℝ) : P * D p =
      (σ t)ᴴ * logDerivU (cayleyChart J) y p.2 * σ t + (σ t)ᴴ * J * fderiv ℝ σ t p.1 := by
    rw [hD_apply, Matrix.mul_add, U.gram_invariant, add_comm]
    -- By definition the logarithmic derivative is v ↦ γᴴ * J * dγ v.
    simp [P, g, logDerivU, conjTranspose_mul, Matrix.mul_assoc]
  have h_block : |(skewAddHerm.symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ P ∘ₗ D.toLinearMap).det| =
      ‖(σ t).det‖ ^ (2 * card ι) * cayleyDensity J y :=
    hσ.abs_det_skewAddHerm_symm_comp ht hy h_tangent
  rw [abs_det_skewAddHerm_mulLeft_comp,
    show ‖P.det‖ = ‖(σ t).det‖ by simp [P, g, IsHermitianInvolution.norm_det]] at h_block
  have h_det : (σ t).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (hσ.isUnit ht)).ne_zero
  exact mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 h_det)) h_block

/-- Let `J` be a hermitian involution (`Jᴴ = J`, `J² = 1`). Let `σ` be a section of the Gram map
`gramCoords J` over the open set `V`: a differentiable map with invertible values, where
`gramCoords J Y` is the real coordinates, in the sense of `hermOfReal`, of `Yᴴ J Y`. For
Lebesgue-almost every complex matrix `Y` with `t = gramCoords J Y` in `V`, written `Y = γ σ(t)` with
`γ` in `U(J)`, the matrix `Y + σ(t) = (γ + 1) σ(t)` is invertible; that is, `γ` has no eigenvalue
`-1`. -/
theorem ae_isUnit_add (hσ : IsGramSection J V σ) :
    ∀ᵐ Y : Matrix ι ι ℂ, gramCoords J Y ∈ V → IsUnit (Y + σ (gramCoords J Y)) := by
  -- For each `Y` the claim holds at `g Y` for almost every `g` in `U(J)`. By Fubini's theorem it
  -- holds at almost every `g Y` for some `g`, and `g` preserves Lebesgue measure.
  let B : Set (Matrix ι ι ℂ) := {Y | gramCoords J Y ∈ V → IsUnit (Y + σ (gramCoords J Y))}
  have h_gram : Measurable (gramCoords J) := (continuous_gramCoords (n := ι) J).measurable
  have hB : MeasurableSet B := (h_gram hσ.isOpen.measurableSet).imp
    ((measurable_id.add (hσ.measurable.comp h_gram)) Units.isOpen.measurableSet)
  have h_orbit (Y : Matrix ι ι ℂ) : ∀ᵐ g : U J, (g : Matrix ι ι ℂ) * Y ∈ B := by
    by_cases hY : gramCoords J Y ∈ V
    · obtain ⟨γ, hγ⟩ := hσ.exists_mul_eq hY
      have h_translate : ∀ᵐ g : U J, IsUnit (((g * γ : U J) : Matrix ι ι ℂ) + 1) :=
        (measurePreserving_mul_right volume γ).quasiMeasurePreserving.ae ae_isUnit_add_one
      filter_upwards [h_translate] with g hg _
      have h_factor : (g : Matrix ι ι ℂ) * Y + σ (gramCoords J Y) =
          (((g * γ : U J) : Matrix ι ι ℂ) + 1) * σ (gramCoords J Y) := by
        simp [Matrix.add_mul, Matrix.mul_assoc, hγ]
      rw [gramCoords_U_mul, h_factor]
      exact hg.mul (hσ.isUnit hY)
    · simp [B, gramCoords_U_mul, hY]
  have h_comm : ∀ᵐ g : U J, ∀ᵐ Y : Matrix ι ι ℂ, (g : Matrix ι ι ℂ) * Y ∈ B :=
    (ae_ae_comm (p := fun Y (g : U J) ↦ (g : Matrix ι ι ℂ) * Y ∈ B)
      (((isClosedEmbedding_U.measurable.comp measurable_snd).mul measurable_fst) hB)).1
        (.of_forall h_orbit)
  obtain ⟨g, hg⟩ := h_comm.exists
  rw [← (measurePreserving_U_mul g).map_eq]
  exact (ae_map_iff (measurePreserving_U_mul g).measurable.aemeasurable hB).2 hg

/-- On `V` times the domain of the Cayley chart the map `(t, y) ↦ γ(y) σ(t)`, with `γ` the Cayley
chart, is injective. -/
theorem injOn_cayleyChart_mul (hσ : IsGramSection J V σ) :
    (V ×ˢ {y : Matrix ι ι ℝ | (cayleyDenom J y).det ≠ 0}).InjOn
      fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ (cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1 := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩ ⟨t', y'⟩ ⟨ht', hy'⟩ h_image
  obtain rfl : t = t' := by
    simpa only [gramCoords_U_mul, hσ.gramCoords_eq ht, hσ.gramCoords_eq ht'] using
      congrArg (gramCoords J) h_image
  exact Prod.ext rfl (cayleyChart_injOn hy hy'
    (Subtype.ext (Units.ext ((hσ.isUnit ht).mul_right_cancel h_image))))

/-- Up to a null set, the matrices `Y` with `gramCoords J Y` in `V` are the products `γ(y) σ(t)`
with `t` in `V` and `y` in the domain of the Cayley chart `γ`. -/
theorem preimage_gramCoords_ae_eq_image (hσ : IsGramSection J V σ) :
    gramCoords J ⁻¹' V =ᵐ[volume]
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ (cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1) ''
        (V ×ˢ {y : Matrix ι ι ℝ | (cayleyDenom J y).det ≠ 0}) := by
  refine Filter.eventuallyEq_set.2 ?_
  filter_upwards [hσ.ae_isUnit_add] with Y h_unit
  refine ⟨fun hY ↦ ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := hσ.exists_mul_eq hY
    have hγ_unit : IsUnit ((γ : Matrix ι ι ℂ) + 1) :=
      isUnit_of_mul_isUnit_left (y := σ (gramCoords J Y))
        (by simpa only [Matrix.add_mul, hγ, Matrix.one_mul] using h_unit hY)
    obtain ⟨h_dom, h_chart⟩ := cayleyChart_cayleyChartInv γ hγ_unit
    exact ⟨(gramCoords J Y, cayleyChartInv γ), ⟨hY, h_dom⟩, by simp only [h_chart, hγ]⟩
  · rintro ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
    simpa only [Set.mem_preimage, gramCoords_U_mul, hσ.gramCoords_eq ht] using ht

/-- The polar formula in the Cayley chart. Let `J` be a hermitian involution, `gramCoords J Y` the
real coordinates of the Gram matrix `Yᴴ J Y`, and `σ` a section of the Gram map over `V`. For
measurable `K ≥ 0`, the integral of `K` over all of `gramCoords J ⁻¹' V` equals `2 ^ (-r)`, with
`r = card ι`, times the integral of `cayleyDensity J y * K (cayleyChart J y * σ t)` over `t ∈ V` and
`y` with `det (cayleyDenom J y) ≠ 0`. Here `cayleyDensity J y` is the Jacobian of the Cayley chart
`γ = cayleyChart J`. -/
theorem lintegral_eq_cayleyChart_mul (hσ : IsGramSection J V σ) {K : Matrix ι ι ℂ → ℝ≥0∞}
    (hK : Measurable K) :
    ∫⁻ Y : Matrix ι ι ℂ in gramCoords J ⁻¹' V, K Y =
      (2 ^ card ι)⁻¹ * ∫⁻ p : Matrix ι ι ℝ × Matrix ι ι ℝ in
          V ×ˢ {y : Matrix ι ι ℝ | (cayleyDenom J y).det ≠ 0},
        ENNReal.ofReal (cayleyDensity J p.2) * K ((cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1) := by
  -- The map `(t, y) ↦ γ(y) σ(t)` is injective on `A` and its image is the domain of integration up
  -- to a null set. Change variables along it, in the coordinates `skewAddHerm.symm`.
  set A : Set (Matrix ι ι ℝ × Matrix ι ι ℝ) := V ×ˢ {y | (cayleyDenom J y).det ≠ 0}
  let Φ (p : Matrix ι ι ℝ × Matrix ι ι ℝ) : Matrix ι ι ℂ :=
    (cayleyChart J p.2 : Matrix ι ι ℂ) * σ p.1
  have hA : MeasurableSet A :=
    (hσ.isOpen.prod continuous_cayleyDenom.matrix_det.isOpen_support).measurableSet
  have h_inj : A.InjOn Φ := hσ.injOn_cayleyChart_mul
  have h_jac : ∀ p ∈ A, ∃ D : (Matrix ι ι ℝ × Matrix ι ι ℝ) →L[ℝ] Matrix ι ι ℂ,
      HasFDerivAt Φ D p ∧
      |(skewAddHerm.symm.toLinearMap ∘ₗ D.toLinearMap).det| = cayleyDensity J p.2 :=
    fun _ ⟨ht, hy⟩ ↦ hσ.exists_hasFDerivAt_cayleyChart_mul ht hy
  choose! D hD hD_det using h_jac
  let e : Matrix ι ι ℂ ≃L[ℝ] Matrix ι ι ℝ × Matrix ι ι ℝ := skewAddHerm.symm.toContinuousLinearEquiv
  calc ∫⁻ Y in gramCoords J ⁻¹' V, K Y = ∫⁻ Y in Φ '' A, K Y :=
        setLIntegral_congr hσ.preimage_gramCoords_ae_eq_image
    _ = (2 ^ card ι)⁻¹ * ∫⁻ p in (e ∘ Φ) '' A, K (e.symm p) := by
      have h_meas : MeasurableSet (Φ '' A) := hA.image_of_continuousOn_injOn
        (fun p hp ↦ (hD p hp).continuousAt.continuousWithinAt) h_inj
      rw [← lintegral_indicator h_meas, lintegral_eq_comp_skewAddHerm (hK.indicator h_meas),
        Set.image_comp, e.image_eq_preimage_symm,
        ← lintegral_indicator (e.symm.continuous.measurable h_meas)]
      simp only [← Function.comp_def K, Set.indicator_comp_right]
      rfl
    _ = (2 ^ card ι)⁻¹ * ∫⁻ p in A, ENNReal.ofReal (cayleyDensity J p.2) * K (Φ p) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA (fun p hp ↦
        (e.hasFDerivAt.comp p (hD p hp)).hasFDerivWithinAt) (e.injective.comp_injOn h_inj)]
      congr 1
      refine setLIntegral_congr_fun hA fun p hp ↦ ?_
      rw [← hD_det p hp, Function.comp_apply, e.symm_apply_apply]
      -- The two determinants are those of one linear map, once as a continuous map.
      rfl

/-- The polar formula. Let `J` be a hermitian involution, let `σ` be a differentiable section with
invertible values over the open set `V` of the Gram map `gramCoords J` (the real coordinates, in the
sense of `hermOfReal`, of `Yᴴ J Y`), and let `K ≥ 0` be measurable. On the matrices `Y = γ σ(t)`
with `γ` in `U(J)` and `t = gramCoords J Y` in `V`, Lebesgue measure is
`dY = (vol U(r) / 2 ^ r) dγ dt`, where `r` is the size of the matrices, `vol U(r) = New.volU r` and
`dγ` is the compact dual Haar measure `New.haarU J`, the `volume` of `U J`; that is,
`∫ Y in gramCoords J ⁻¹' V, K Y` equals that constant times `∫ t in V, ∫ γ, K (γ σ(t))`. -/
theorem lintegral_eq (hσ : IsGramSection J V σ) {K : Matrix ι ι ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ Y : Matrix ι ι ℂ in gramCoords J ⁻¹' V, K Y =
      ENNReal.ofReal (volU (card ι) / 2 ^ card ι) *
        ∫⁻ t : Matrix ι ι ℝ in V, ∫⁻ g : U J, K ((g : Matrix ι ι ℂ) * σ t) := by
  have hσ_meas : Measurable σ := hσ.measurable
  have h_const (x : ℝ) : (2 ^ card ι)⁻¹ * ENNReal.ofReal x =
      ENNReal.ofReal (volU (card ι) / 2 ^ card ι) * ENNReal.ofReal (x / volU (card ι)) := by
    have h_vol : 0 < volU (card ι) := volU_pos _
    rw [← ENNReal.ofReal_mul (by positivity),
      show volU (card ι) / 2 ^ card ι * (x / volU (card ι)) = x / 2 ^ card ι by field_simp,
      ENNReal.ofReal_div_of_pos (by positivity)]
    simp [ENNReal.div_eq_inv_mul]
  have h_inner (t : Matrix ι ι ℝ) :
      (2 ^ card ι)⁻¹ * ∫⁻ y : Matrix ι ι ℝ in {y | (cayleyDenom J y).det ≠ 0},
          ENNReal.ofReal (cayleyDensity J y) * K ((cayleyChart J y : Matrix ι ι ℂ) * σ t) =
        ENNReal.ofReal (volU (card ι) / 2 ^ card ι) *
          ∫⁻ g : U J, K ((g : Matrix ι ι ℂ) * σ t) := by
    simp (disch := finiteness) only [lintegral_eq_cayleyChart, ← lintegral_const_mul',
      ← mul_assoc, h_const]
  rw [hσ.lintegral_eq_cayleyChart_mul hK, volume_eq_prod, ← prod_restrict,
    lintegral_prod _ (by fun_prop)]
  simp (disch := finiteness) only [← lintegral_const_mul', h_inner]

end IsGramSection

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.TotalMass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Haar measure on U(J): U(n) has mass one, covering bounds for norm balls

The measure `volume` on `U J` is the compact dual measure `New.haarU J`, normalised by
`New.volU n = ∏ i < n, 2 π ^ (i + 1) / i!`, the product of the areas of the unit spheres of
`ℂ, …, ℂ ^ n`. The first part shows that U(n) has mass one, by computing the image of Lebesgue
measure under the Gram map in two ways. For the second part let `J` be a hermitian involution of
size `n`, `j : S →* U J` a proper homomorphism, and `ν` a right invariant measure on `S` that is
finite on compact sets. Then norm balls are compared by a covering argument, with operator norms
throughout.

## Main definitions and results

* `New.exists_hasGramDensity`: near the identity, the image of Lebesgue measure under the
  Gram map `Y ↦ Yᴴ Y` of square matrices is `volU n / 2 ^ n` times Lebesgue measure. One column
  ranges over a sphere, and the parts of the other columns orthogonal to it form a square matrix of
  size `n - 1`.
* `New.isProbabilityMeasure_haarU`: for `J = 1` the measure has mass one, by comparison with the
  polar formula `New.IsGramSection.lintegral_eq`. The same holds for the sign matrix with all signs
  equal to 1.
* `New.DiscreteSeries.measure_ball_le_covering`: for `D, R ≥ 1` the set `‖j s * y‖ ≤ R` has at most
  `(3 D R²) ^ (2 n²)` times the measure of the ball `‖j s - 1‖ ≤ 1 / D`.
* `New.DiscreteSeries.integral_decay_le`, `New.DiscreteSeries.lintegral_decay_le`: for `n ≥ 1` and a
  natural number `c > 8 n²` the function `(2 / ‖j s * y‖) ^ c` is integrable, with integral at most
  `16 ^ c` times the measure of `‖j s - 1‖ ≤ 1`.

Notions from other files:
* `New.gramCoords J Y`: the real coordinates `skewCoords (I • (Yᴴ J Y))` of the hermitian matrix
  `Yᴴ J Y`: with `x = I • (Yᴴ J Y)` they are `(x a b).re + (x a b).im`, divided by `√2` for `a ≠ b`.
* `New.U J`: the group of matrices `g` with `gᴴ J g = J`; thus `U 1` is the unitary group.
* `New.sphereDensity k r`: the number `2 π ^ k r ^ (k - 1) / (k - 1)!`.

## Relation to the literature

Known result: volume of U(n), polynomial volume growth of U(J).
Here J is any hermitian matrix with J² = 1, and the measure is normalised so that U(n) has mass one.
The covering bound for norm balls holds for any group with a right invariant measure and a
homomorphism to U(J), with an explicit crude constant. Source: L. K. Hua, Harmonic Analysis of
Functions of Several Complex Variables in the Classical Domains (1963), ch. III; I. G. Macdonald,
The volume of a compact Lie group, Invent. Math. 56 (1980); B. Gross, On the motive of a reductive
group, Invent. Math. 130 (1997).
-/

/-! ## U(n) has mass one -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Fintype _root_.Real _root_.Complex _root_.GRHReadable.Set _root_.Set _root_.ComplexOrder

variable {κ n n' : Type} [Fintype κ] [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']

/-- The unitary group of `ℂ^κ` takes a vector to any vector of the same norm. -/
lemma exists_unitary_mulVec_eq [DecidableEq κ]
    (ω : κ → ℂ) {v : κ → ℂ} (h_norm : star ω ⬝ᵥ ω = star v ⬝ᵥ v) :
    ∃ u : U (1 : Matrix κ κ ℂ), (u : Matrix κ κ ℂ) *ᵥ ω = v := by
  obtain rfl | hω := eq_or_ne ω 0
  · exact ⟨1, by simpa [eq_comm (b := v)] using h_norm.symm⟩
  -- Witt's theorem for the one-column matrices of `ω` and `v`
  have hv : v ≠ 0 := fun hv ↦ hω (by simpa [hv] using h_norm)
  obtain ⟨u, hu⟩ : ∃ u : U (1 : Matrix κ κ ℂ),
      (u : Matrix κ κ ℂ) * replicateCol Unit ω = replicateCol Unit v :=
    witt ⟨I, by simp⟩ conjTranspose_one isUnit_one (.of_ne_zero hω) (.of_ne_zero hv)
      (by simpa [← ext_iff, mul_apply, dotProduct] using h_norm)
  exact ⟨u, by rwa [← replicateCol_mulVec, replicateCol_inj] at hu⟩

/-- For nonempty `κ` with `k` elements, the set `|ω|² < a` in `ℂ ^ κ` is the ball of radius `√a`, of
volume `(√a) ^ (2 k) π ^ k / k!`. -/
lemma volume_map_normSq_Iio [Nonempty κ] (a : ℝ) :
    volume.map (fun ω : κ → ℂ ↦ ‖star ω ⬝ᵥ ω‖) (Iio a) =
      ENNReal.ofReal √a ^ (2 * card κ) * ENNReal.ofReal (π ^ card κ / (card κ).factorial) := by
  have h_volume : volume {ω : κ → ℂ | (∑ i : κ, ‖ω i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < √a} =
      ENNReal.ofReal √a ^ (2 * card κ) * ENNReal.ofReal (π ^ card κ / (card κ).factorial) := by
    rw [Complex.volume_sum_rpow_lt κ one_le_two √a]
    simp [Real.Gamma_nat_eq_factorial, one_add_one_eq_two]
  rw [← h_volume]
  -- ↓ keeps simp from rewriting inside the square root and the dot product first
  simp (disch := first | positivity | measurability) [preimage, ↓← sqrt_eq_rpow,
    ↓Fock.star_dotProduct_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]

/-- For `k > 0` the integral of `sphereDensity k r / 2` over `[0, a]` is `a ^ k π ^ k / k!`. -/
lemma integral_sphereDensity_div_two {k : ℕ} (hk : 0 < k) (a : ℝ) :
    ∫ r : ℝ in 0..a, sphereDensity k r / 2 = a ^ k * (π ^ k / k.factorial) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [Nat.factorial_succ, field]

/-- For nonempty `κ` with `k` elements, the map `ω ↦ |ω|²` carries Lebesgue measure on `ℂ ^ κ` to
the measure on `r > 0` with density `sphereDensity k r / 2 = π ^ k r ^ (k - 1) / (k - 1)!`. -/
lemma measurePreserving_normSq_sphereDensity [Nonempty κ] :
    MeasurePreserving (fun ω : κ → ℂ ↦ ‖star ω ⬝ᵥ ω‖) volume
      ((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card κ) r / 2)) := by
  -- Both measures give the half-line `Iio a` the volume of the ball of radius `√a`.
  refine ⟨by fun_prop, ext_of_generateFrom_of_iUnion _ (fun n : ℕ ↦ Iio (n : ℝ))
    (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio (iUnion_eq_univ_iff.2 exists_nat_gt) (by simp)
    (fun n ↦ ?_) (forall_mem_range.2 fun a ↦ ?_)⟩
  · rw [volume_map_normSq_Iio]
    finiteness
  have h_inter : Iio a ∩ Ioi 0 = Ioo 0 (√a ^ 2) := by grind
  have h_nonneg : ∀ᵐ r : ℝ ∂volume.restrict (Ioc 0 (√a ^ 2)), 0 ≤ sphereDensity (card κ) r / 2 :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun r ⟨_, _⟩ ↦ by positivity
  rw [volume_map_normSq_Iio, withDensity_apply', restrict_restrict measurableSet_Iio, h_inter,
    restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop)) h_nonneg,
    ← intervalIntegral.integral_of_le (sq_nonneg _), integral_sphereDensity_div_two card_pos,
    ENNReal.ofReal_mul (by positivity), ← pow_mul, ENNReal.ofReal_pow (by positivity)]

/-- The real coordinates of the hermitian matrix `w wᴴ` of rank at most one, in the same convention
as `New.gramCoords`. -/
noncomputable def outerCoords (w : n → ℂ) : Matrix n n ℝ := skewCoords (I • vecMulVec w (star w))

@[fun_prop]
theorem continuous_outerCoords : Continuous (outerCoords : (n → ℂ) → Matrix n n ℝ) :=
  skewCoords.continuous_of_finiteDimensional.comp (by fun_prop)

/-- The Gram map `Y ↦ gramCoords 1 Y`, the real coordinates of `Yᴴ Y` for square matrices `Y`, has
density `c` on the set `W` of real matrices: on `W` it carries Lebesgue measure to `c` times
Lebesgue measure. -/
def HasGramDensity (W : Set (Matrix n n ℝ)) (c : ENNReal) : Prop :=
  ∀ G : Matrix n n ℝ → ENNReal, Measurable G → G.support ⊆ W →
    ∫⁻ Y : Matrix n n ℂ, G (gramCoords 1 Y) = c * ∫⁻ t : Matrix n n ℝ, G t

/-- Let the index set `n` consist of `n'` and one further index, fix a vector `v` of squared norm
`r > 0` in `ℂ ^ n`, and let the Gram map in size `n'` have the density `c` on `W`. Let `k` be the
number of elements of `n'`. The map that sends `k` vectors `Y` of `ℂ ^ n` to the coordinates `t` of
their Gram matrix and their products `w` with `v` carries Lebesgue measure to `c / r ^ k` times
Lebesgue measure, on the set where `t - outerCoords w / r`, the coordinates of the Gram matrix
minus `w wᴴ / r`, lies in `W`. -/
theorem HasGramDensity.lintegral_conjTranspose_mulVec {W : Set (Matrix n' n' ℝ)} {c : ENNReal}
    (hW : HasGramDensity W c) (e : n' ⊕ Unit ≃ n) {v : n → ℂ} {r : ℝ} (hr : 0 < r)
    (hv : star v ⬝ᵥ v = r) {F : Matrix n' n' ℝ × (n' → ℂ) → ENNReal} (hF : Measurable F)
    (h_supp : ∀ p ∈ F.support, p.1 - r⁻¹ • outerCoords p.2 ∈ W) :
    ENNReal.ofReal (r ^ card n') * ∫⁻ Y : Matrix n n' ℂ, F (gramCoords 1 Y, Yᴴ *ᵥ v) =
      c * ∫⁻ p : Matrix n' n' ℝ × (n' → ℂ), F p := by
  -- Rotate `v` to `√r` times a basis vector. Then `Y` consists of a square matrix `X` and a row
  -- `wᴴ`; its Gram matrix is `Xᴴ X + w wᴴ` and its products with `v` are `√r w`.
  let v₀ : n → ℂ := √r • Pi.single (e (.inr ())) 1
  obtain ⟨u, hu⟩ : ∃ u : U (1 : Matrix n n ℂ), (u : Matrix n n ℂ) *ᵥ v₀ = v :=
    exists_unitary_mulVec_eq v₀ (by simp [v₀, hv, star_trivial, ← ofReal_mul, hr.le])
  let rows : Matrix n' n' ℂ × (n' → ℂ) → Matrix n n' ℂ := fun (X, w) ↦ (joinCol e (Xᴴ, w))ᴴ
  have h_rows : MeasurePreserving fun p ↦ (u : Matrix n n ℂ) * rows p :=
    (measurePreserving_U_mul u).comp <| measurePreserving_conjTranspose.comp <|
      (measurePreserving_joinCol e).comp (measurePreserving_conjTranspose.prod (.id _))
  have h_gram (X : Matrix n' n' ℂ) (w : n' → ℂ) :
      gramCoords 1 ((u : Matrix n n ℂ) * rows (X, w)) = gramCoords 1 X + outerCoords w := by
    have h_sum : (rows (X, w))ᴴ * rows (X, w) = Xᴴ * X + vecMulVec w (star w) := by
      simp [← ext_iff, rows, mul_apply, ← e.sum_comp, vecMulVec_apply]
    rw [gramCoords_U_mul]
    simp [gramCoords, outerCoords, h_sum]
  have h_prod (X : Matrix n' n' ℂ) (w : n' → ℂ) :
      ((u : Matrix n n ℂ) * rows (X, w))ᴴ *ᵥ v = √r • w := by
    have h_unitary : (u : Matrix n n ℂ)ᴴ * u = 1 := by simpa using mem_U.1 u.property
    rw [← hu, mulVec_mulVec, conjTranspose_mul, Matrix.mul_assoc, h_unitary]
    simp [funext_iff, v₀, rows, mulVec_smul]
  have h_outer (w : n' → ℂ) : r⁻¹ • outerCoords (√r • w) = outerCoords w := by
    simp [outerCoords, star_trivial, smul_comm I, smul_smul, hr.le, hr.ne']
  -- For fixed `w`, the translate of `F` by `outerCoords w` is supported in `W`.
  have h_inner (w : n' → ℂ) : ∫⁻ X : Matrix n' n' ℂ, F (gramCoords 1 X + outerCoords w, √r • w) =
      c * ∫⁻ t, F (t, √r • w) := by
    rw [hW (fun t ↦ F (t + outerCoords w, √r • w)) (by fun_prop)
        fun t ht ↦ by simpa [h_outer] using h_supp _ ht,
      lintegral_add_right_eq_self fun t ↦ F (t, √r • w)]
  let T : (n' → ℂ) →ₗ[ℝ] n' → ℂ := √r • .id
  have hT : T.det = r ^ card n' := by simp [T, Module.finrank_pi_fintype, pow_mul', hr.le]
  calc _ = ENNReal.ofReal (r ^ card n') *
          ∫⁻ w, ∫⁻ X : Matrix n' n' ℂ, F (gramCoords 1 X + outerCoords w, √r • w) := by
        rw [← h_rows.lintegral_comp (hF.fun_comp (Continuous.measurable (by fun_prop)))]
        simp only [h_gram, h_prod]
        rw [volume_eq_prod, lintegral_prod_symm' _ (by fun_prop)]
    _ = ENNReal.ofReal (r ^ card n') * ∫⁻ w, c * ∫⁻ t, F (t, √r • w) := by simp only [h_inner]
    _ = ∫⁻ w, c * ∫⁻ t, F (t, w) := by
        rw [eq_comm, lintegral_eq_abs_det_mul_comp volume (hT.trans_ne (by positivity))
          (by fun_prop), hT]
        simp [T, abs_of_pos hr]
    _ = c * ∫⁻ p, F p := by
        rw [volume_eq_prod, lintegral_prod_symm' _ hF, lintegral_const_mul c (by fun_prop)]

/-- The step from size `n'` to size `n`, one more than `n'`. Let `φ` be a volume-preserving
homeomorphism that splits the coordinates of the Gram matrix of the columns `(Y, v)` (joined by
`joinCol e`, which puts column `a` of `Y` at index `e (.inl a)` and `v` at index `e (.inr ())`) into
the block `t = gramCoords 1 Y`, the column `w = Yᴴ v` and the corner `r = |v|²`. Suppose the Gram
map `Y ↦ gramCoords 1 Y` (real coordinates of `Yᴴ Y`) carries Lebesgue measure on `W` to `c` times
Lebesgue measure in size `n'`. Then in size `n` it does so with constant `sphereDensity (card n)
1 / 2 * c = (π^k / (k−1)!) c`, where `k = card n`, on the set where `r > 0` and
`t - outerCoords w / r` lies in `W`; here `outerCoords w` is the real coordinates of `w wᴴ`. -/
theorem HasGramDensity.succ {W : Set (Matrix n' n' ℝ)} {c : ENNReal} (hW : HasGramDensity W c)
    (e : n' ⊕ Unit ≃ n) {φ : Matrix n n ℝ ≃ₜ Matrix n' n' ℝ × (n' → ℂ) × ℝ}
    (φ_vol : MeasurePreserving φ)
    (φ_gram : ∀ (Y : Matrix n n' ℂ) (v : n → ℂ),
      φ (gramCoords 1 (joinCol e (Y, v))) = (gramCoords 1 Y, Yᴴ *ᵥ v, ‖star v ⬝ᵥ v‖)) :
    HasGramDensity (φ ⁻¹' {p : Matrix n' n' ℝ × (n' → ℂ) × ℝ |
        0 < p.2.2 ∧ p.1 - p.2.2⁻¹ • outerCoords p.2.1 ∈ W})
      (ENNReal.ofReal (sphereDensity (card n) 1 / 2) * c) := by
  -- Let `m = card n'`. One column `v` ranges over the sphere `|v|² = r`, whose mass
  -- `π ^ (m + 1) r ^ m / m!` cancels the power of `r` that comes from the other `m` columns.
  intro G hG h_supp
  have : Nonempty n := ⟨e (.inr ())⟩
  let F (r : ℝ) (p : Matrix n' n' ℝ × (n' → ℂ)) : ENNReal := G (φ.symm (p.1, p.2, r))
  have hF_supp (r : ℝ) (p : Matrix n' n' ℝ × (n' → ℂ)) (hp : F r p ≠ 0) :
      0 < r ∧ p.1 - r⁻¹ • outerCoords p.2 ∈ W := by simpa using h_supp hp
  let H (r : ℝ) : ENNReal := ENNReal.ofReal (r ^ card n')⁻¹ * (c * ∫⁻ p, F r p)
  have h_column (v : n → ℂ) (hv : v ≠ 0) :
      ∫⁻ Y : Matrix n n' ℂ, G (gramCoords 1 (joinCol e (Y, v))) = H ‖star v ⬝ᵥ v‖ := by
    have hr : 0 < ‖star v ⬝ᵥ v‖ := by simpa using hv
    simp only [H]
    rw [← hW.lintegral_conjTranspose_mulVec e hr
      (norm_of_nonneg' (dotProduct_star_self_nonneg v)).symm (by fun_prop)
      fun p hp ↦ (hF_supp _ p hp).right, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    simp [F, ← φ_gram, hv]
  have h_mass (r : ℝ) (hr : 0 < r) :
      sphereDensity (card n) r / 2 * (r ^ card n')⁻¹ = sphereDensity (card n) 1 / 2 := by
    simp [← card_congr e, field]
  have hF_subset : (fun r : ℝ ↦ ∫⁻ p, F r p).support ⊆ Ioi 0 := fun r hr ↦ by
    obtain ⟨p, hp⟩ : ∃ p, F r p ≠ 0 := by_contra fun h ↦ hr (by simp_all)
    exact (hF_supp r p hp).left
  calc ∫⁻ Y, G (gramCoords 1 Y) = ∫⁻ v : n → ℂ, H ‖star v ⬝ᵥ v‖ := by
        rw [← (measurePreserving_joinCol e).lintegral_comp (by fun_prop), volume_eq_prod,
          lintegral_prod_symm' _ (by fun_prop)]
        exact lintegral_congr_ae ((ae_ne volume 0).mono h_column)
    _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (sphereDensity (card n) r / 2) * H r := by
        rw [measurePreserving_normSq_sphereDensity.lintegral_comp (by fun_prop)]
        exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)
    _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (sphereDensity (card n) 1 / 2) * c * ∫⁻ p, F r p := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        simp (disch := positivity) only [H, ← h_mass r hr, ENNReal.ofReal_mul, mul_assoc]
    _ = ENNReal.ofReal (sphereDensity (card n) 1 / 2) * c * ∫⁻ r, ∫⁻ p, F r p := by
        rw [lintegral_const_mul _ (by fun_prop), setLIntegral_eq_of_support_subset hF_subset]
    _ = ENNReal.ofReal (sphereDensity (card n) 1 / 2) * c * ∫⁻ t : Matrix n n ℝ, G t := by
        rw [← (φ_vol.symm φ.toMeasurableEquiv).lintegral_comp hG,
          ← volume_preserving_prodAssoc.lintegral_comp (by fun_prop), volume_eq_prod _ ℝ,
          lintegral_prod_symm' _ (by fun_prop)]
        rfl

omit [Fintype n'] in
/-- The Gram matrix of columns `(Y, v)`, joined by `joinCol e`, in the coordinates `φ` of block,
column and corner, where the column entries are read from `hermOfReal t`, the hermitian matrix with
real coordinates `t`: they are `gramCoords 1 Y`, `Yᴴ v` and `|v|²`. -/
lemma apply_gramCoords_joinCol (e : n' ⊕ Unit ≃ n)
    {φ : Matrix n n ℝ ≃ₜ Matrix n' n' ℝ × (n' → ℂ) × ℝ}
    (φ_apply : ∀ t : Matrix n n ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
      fun a : n' ↦ hermOfReal t (e (.inl a)) (e (.inr ())), t (e (.inr ())) (e (.inr ()))))
    (Y : Matrix n n' ℂ) (v : n → ℂ) :
    φ (gramCoords 1 (joinCol e (Y, v))) = (gramCoords 1 Y, Yᴴ *ᵥ v, ‖star v ⬝ᵥ v‖) := by
  have h_corner : ((joinCol e (Y, v))ᴴ * joinCol e (Y, v)) (e (.inr ())) (e (.inr ())) =
      ‖star v ⬝ᵥ v‖ := by
    rw [norm_of_nonneg' (dotProduct_star_self_nonneg v)]
    simp [mul_apply, dotProduct]
  rw [φ_apply, hermOfReal_gramCoords isHermitian_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [← ext_iff, gramCoords, skewCoords, mul_apply]
  · simp [funext_iff, mul_apply, mulVec, dotProduct]
  · simp [gramCoords, skewCoords, h_corner]

/-- There is an open set `W` of real `n × n` matrices containing `gramCoords 1 1` on which the Gram
map `Y ↦ gramCoords 1 Y` has density `volU (card n) / 2 ^ card n`. Here `gramCoords 1 Y` is the
vector of real coordinates, in the sense of `hermOfReal` (which takes real coordinates back to the
hermitian matrix), of `Yᴴ Y` for complex square matrices `Y`. Having this density means that on `W`
the map carries Lebesgue measure to that constant times Lebesgue measure, where
`volU j = ∏ i < j, 2 π ^ (i + 1) / i!`. -/
theorem exists_hasGramDensity :
    ∃ W : Set (Matrix n n ℝ), IsOpen W ∧ gramCoords 1 (1 : Matrix n n ℂ) ∈ W ∧
      HasGramDensity W (ENNReal.ofReal (volU (card n) / 2 ^ card n)) := by
  induction hk : card n generalizing n with
  | zero =>
    rw [card_eq_zero_iff] at hk
    refine ⟨univ, isOpen_univ, trivial, fun G hG _ ↦ ?_⟩
    simp [volU, volume_eq_dirac_of_isEmpty (1 : Matrix n n ℂ),
      volume_eq_dirac_of_isEmpty (gramCoords 1 (1 : Matrix n n ℂ))]
  | succ k ih =>
    obtain ⟨k₀⟩ : Nonempty n := card_pos_iff.1 (by lia)
    let n' : Type := {a : n // a ≠ k₀}
    let e : n' ⊕ Unit ≃ n := (Equiv.optionEquivSumPUnit n').symm.trans (Equiv.optionSubtypeNe k₀)
    obtain ⟨W, hW_open, hW_one, hW⟩ := ih (n := n') (by simp [n', hk])
    -- `φ` splits the coordinates of a hermitian matrix into block, column and corner.
    obtain ⟨φ, φ_vol, φ_apply⟩ := exists_measurePreserving_hermCorner e
    have h_const : ENNReal.ofReal (volU (k + 1) / 2 ^ (k + 1)) =
        ENNReal.ofReal (sphereDensity (card n) 1 / 2) * ENNReal.ofReal (volU k / 2 ^ k) := by
      rw [← ENNReal.ofReal_mul (by positivity), hk, volU, Finset.prod_range_succ_comm, ← volU,
        pow_succ', mul_div_mul_comm]
    have h_open : IsOpen {p : Matrix n' n' ℝ × (n' → ℂ) × ℝ |
        0 < p.2.2 ∧ p.1 - p.2.2⁻¹ • outerCoords p.2.1 ∈ W} := by
      refine ContinuousOn.isOpen_inter_preimage (fun p hp ↦ ContinuousAt.continuousWithinAt ?_)
        (isOpen_Ioi.preimage continuous_snd.snd) hW_open
      fun_prop (disch := exact ne_of_gt hp)
    have h_one : φ (gramCoords 1 (1 : Matrix n n ℂ)) =
        (gramCoords 1 (1 : Matrix n' n' ℂ), 0, 1) := by
      rw [φ_apply, hermOfReal_gramCoords isHermitian_one]
      simp [← ext_iff, funext_iff, gramCoords, skewCoords, one_apply]
    exact ⟨_, h_open.preimage φ.continuous, by simpa [h_one, outerCoords] using hW_one,
      by simpa only [h_const] using hW.succ e φ_vol (apply_gramCoords_joinCol e φ_apply)⟩

/-- The compact unitary group `U(n)` has total mass one for the measure `New.haarU 1`, which is
the `volume` of `U 1`. -/
instance isProbabilityMeasure_haarU :
    IsProbabilityMeasure (volume : Measure (U (1 : Matrix n n ℂ))) where
  measure_univ := by
    -- Compute the volume of the matrices with Gram matrix in a small open set `S` in two ways: by
    -- the polar formula over a section `σ`, and by the density of the Gram map near the identity.
    obtain ⟨W, hW_open, hW_one, hW⟩ := exists_hasGramDensity (n := n)
    obtain ⟨V, σ, hσ, hV_one, -⟩ := exists_isGramSection (1 : Matrix n n ℂ)
    obtain ⟨O, hO_one, hO_open, hO_fin⟩ :=
      exists_isOpen_measure_lt_top volume (gramCoords 1 (1 : Matrix n n ℂ))
    let S : Set (Matrix n n ℝ) := V ∩ W ∩ O
    have hS : IsOpen S := (hσ.isOpen.inter hW_open).inter hO_open
    have hS_pos : volume S ≠ 0 := hS.measure_ne_zero volume ⟨_, ⟨hV_one, hW_one⟩, hO_one⟩
    have hS_fin : volume S ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt hO_fin).ne
    set c : ENNReal := ENNReal.ofReal (volU (card n) / 2 ^ card n)
    have hc : c ≠ 0 := by simp [c, volU_pos]
    rw [← ENNReal.mul_left_inj hS_pos hS_fin, ← ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top]
    calc c * (volume (univ : Set (U (1 : Matrix n n ℂ))) * volume S)
        = c * ∫⁻ t : Matrix n n ℝ in S, ∫⁻ g : U (1 : Matrix n n ℂ), 1 := by simp
      _ = ∫⁻ Y : Matrix n n ℂ in gramCoords 1 ⁻¹' S, 1 :=
          ((hσ.mono hS (by grind)).lintegral_eq measurable_const).symm
      _ = ∫⁻ Y : Matrix n n ℂ, S.indicator 1 (gramCoords 1 Y) :=
          (lintegral_indicator ((continuous_gramCoords 1).measurable hS.measurableSet) _).symm
      _ = c * (1 * volume S) := by
          simpa [hS.measurableSet] using hW _ (measurable_one.indicator hS.measurableSet)
            (support_indicator_subset.trans (by grind))

/-- For all signs equal to one, the unitary group of the sign matrix `signMatrix 1`, which equals
`1` by `signMatrix_one`, has total mass one. -/
instance instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume : IsProbabilityMeasure (α := U (signMatrix (n := n) 1)) volume := by
  rw! [signMatrix_one]
  infer_instance

end New

/-!
## Covering bounds for norm balls in U(J) and integrals of (2/‖j s y‖)^c

The covering bound compares volumes of balls in the real space of matrices, of dimension `2 n²`. The
integral bound integrates it over the level sets of the norm.
-/

section HaarCovering

open _root_.GRHReadable.New _root_.GRHReadable.New.U _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Fintype _root_.Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} [IsHermitianInvolution J]
  {S : Type} [Group S] [MeasurableSpace S]

omit [IsHermitianInvolution J] in
open _root_.IsProperMap in
theorem IsProperMap.monoidHom_id : IsProperMap (MonoidHom.id (U J)) := by simp

/-- The distance on `U J` is the operator norm of the difference of matrices. -/
noncomputable instance instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU : MetricSpace (U J) := isClosedEmbedding_U.toIsEmbedding.comapMetricSpace _

/-- Closed balls of `U J` are compact, as `U J` is a closed set of matrices. -/
instance instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU : ProperSpace (U J) where
  isCompact_closedBall x r :=
    isClosedEmbedding_U.isCompact_preimage (isCompact_closedBall (x : Matrix n n ℂ) r)

theorem New.isCompact_U_norm_le (T : ℝ) : IsCompact {y : U J | ‖(y : Matrix n n ℂ)‖ ≤ T} := by
  simpa [Set.preimage] using
    isClosedEmbedding_U.isCompact_preimage (isCompact_closedBall (0 : Matrix n n ℂ) T)

namespace New.DiscreteSeries

/-- Covering bound. For `D, R ≥ 1` and `3 D R² ≤ K`, the set where `‖j s * y‖ ≤ R` has measure
at most `K ^ (2 n²)` times the measure of the set where `‖j s - 1‖ ≤ 1 / D`. Here `ν` is a
right invariant measure on `S`, `j` is a homomorphism to the unitary group `U J` of a hermitian
involution `J` of size `n`, and the norms are operator norms. -/
theorem measure_ball_le_covering (ν : Measure S) [MeasurableMul S] [ν.IsMulRightInvariant]
    (j : S →* U J) (y : U J) {D R K : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) (hK : 3 * D * R ^ 2 ≤ K) :
    ν {s : S | ‖((j s * y : U J) : Matrix n n ℂ)‖ ≤ R} ≤
      ENNReal.ofReal (K ^ (2 * card n ^ 2)) * ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ D⁻¹} := by
  -- Among the `s` with `‖j s * y‖ ≤ R` take a maximal family `M` whose matrices `j s * y` are
  -- `1 / (D R)`-separated. The packing bound counts `M`, and by maximality the right translates
  -- of the small ball `B` by the points of `M` cover the set on the left.
  let f (s : S) : Matrix n n ℂ := ((j s * y : U J) : Matrix n n ℂ)
  set B : Set S := {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ D⁻¹}
  let IsFar (s t : {s : S // ‖f s‖ ≤ R}) : Prop := D⁻¹ / R ≤ ‖f s - f t‖
  obtain ⟨M, h_sep, h_max⟩ : ∃ M, IsMaxChain IsFar M := ⟨maxChain IsFar, maxChain_spec⟩
  have h_card : M.encard ≤ ENNReal.ofReal (K ^ (2 * card n ^ 2)) := by
    have h_pairwise : M.Pairwise IsFar := by simpa [IsChain, IsFar, norm_sub_rev] using h_sep
    have h_base : 1 + 2 * R / (D⁻¹ / R) ≤ K :=
      calc _ = 1 + 2 * D * R ^ 2 := by field
        _ ≤ K := by linarith [show 1 ≤ D * R ^ 2 by bound]
    calc _ ≤ ENNReal.ofReal ((1 + 2 * R / (D⁻¹ / R)) ^ Module.finrank ℝ (Matrix n n ℂ)) :=
          encard_le_of_separated (by positivity) (by positivity) h_pairwise fun s _ ↦ s.property
      _ ≤ ENNReal.ofReal (K ^ Module.finrank ℝ (Matrix n n ℂ)) := by gcongr
      _ = _ := by simp [Module.finrank_matrix, ← sq, mul_comm 2]
  have : Finite M := Set.Finite.to_subtype (by simpa using h_card.trans_lt ofReal_lt_top)
  have h_cover : {s : S | ‖f s‖ ≤ R} ⊆ ⋃ k : M, (· * (k : S)⁻¹) ⁻¹' B := by
    intro g hg
    by_contra! h_not_mem
    -- Otherwise `g` is far from all of `M`: `j (g k⁻¹) - 1 = (f g - f k) (j k * y)⁻¹`, and an
    -- element of `U J` has the norm of its inverse.
    have h_far (k : M) : IsFar ⟨g, hg⟩ k := (div_le_iff₀ (by positivity)).2 <|
      calc D⁻¹ ≤ ‖(j (g * (k : S)⁻¹) : Matrix n n ℂ) - 1‖ :=
          le_of_not_ge fun h ↦ h_not_mem (Set.mem_iUnion.2 ⟨k, h⟩)
        _ = ‖(f g - f k) * (((j k * y)⁻¹ : U J) : Matrix n n ℂ)‖ := by simp [f, sub_mul, mul_assoc]
        _ ≤ ‖f g - f k‖ * R := by grw [norm_mul_le, U.norm_inv, k.val.property]
    -- Maximality puts `g` into `M`, so `g` is far from itself.
    have h_mem : ⟨g, hg⟩ ∈ M := Set.insert_eq_self.1
      (h_max (h_sep.insert fun k hk _ ↦ .inl (h_far ⟨k, hk⟩)) (Set.subset_insert ..)).symm
    have h_self : D⁻¹ / R ≤ 0 := by simpa [IsFar] using h_far ⟨_, h_mem⟩
    exact h_self.not_gt (by positivity)
  calc ν {s : S | ‖f s‖ ≤ R} ≤ ∑' k : M, ν ((· * (k : S)⁻¹) ⁻¹' B) :=
        (measure_mono h_cover).trans (measure_iUnion_le _)
    _ = M.encard * ν B := by simp only [measure_preimage_mul_right, tsum_set_const]
    _ ≤ ENNReal.ofReal (K ^ (2 * card n ^ 2)) * ν B := by gcongr

/-- For a proper homomorphism `j` to `U J` and a measure `ν` that is finite on compact sets, the
ball `‖j s - 1‖ ≤ R` in the operator norm has finite measure. -/
lemma measure_ball_ne_top_of_isProperMap (ν : Measure S) [MeasurableMul S]
    [ν.IsMulRightInvariant] {j : S →* U J} [TopologicalSpace S] [IsFiniteMeasureOnCompacts ν]
    (hj : IsProperMap j) (R : ℝ) : ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ R} ≠ ⊤ := by
  have h_eq : {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ R} = j ⁻¹' Metric.closedBall 1 R :=
    Set.ext fun s ↦ (mem_closedBall_iff_norm (b := (j s : Matrix n n ℂ))).symm
  simpa only [h_eq] using (hj.isCompact_preimage (isCompact_closedBall 1 R)).measure_ne_top

/-- Let `J` be a hermitian involution of size `n ≥ 1`, let `j : S →* U J` be proper, let `ν` be
right invariant and finite on compact sets, and let `c > 8 n²` be a natural number. Then
`s ↦ (2 / ‖j s * y‖) ^ c` is integrable, and its integral is at most `16 ^ c` times the measure of
the set where `‖j s - 1‖ ≤ 1` (operator norms). The bound does not depend on `y`. -/
theorem integral_decay_le (ν : Measure S) [MeasurableMul S] [ν.IsMulRightInvariant]
    {j : S →* U J} [TopologicalSpace S] [IsFiniteMeasureOnCompacts ν] [BorelSpace S] [Nonempty n]
    (hj : IsProperMap j) {c : ℕ} (hc : 8 * card n ^ 2 < c) (y : U J) :
    Integrable (fun s : S ↦ (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c) ν ∧
      ∫ s : S, (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c ∂ν ≤
        16 ^ c * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by
  -- By `measure_ball_le_covering` with `D = 1`, the set `‖j s * y‖ ≤ R` has measure at most
  -- `(3 R²) ^ (2 n²)` times that of `‖j s - 1‖ ≤ 1`. As `‖j s * y‖ ≥ 1` and `c ≤ 3 (c - 4 n²)`,
  -- integration by layers gives the factor `3 ^ (2 n²) * 3`.
  let N (s : S) : ℝ := ‖((j s * y : U J) : Matrix n n ℂ)‖
  have h_layers (R : ℝ) (hR : 1 ≤ R) : ν {s : S | N s ≤ R} ≤
      ENNReal.ofReal ((3 * 1 * R ^ 2) ^ (2 * card n ^ 2)) *
        ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1⁻¹} :=
    measure_ball_le_covering ν j y le_rfl hR le_rfl
  have hc_real : 8 * (card n : ℝ) ^ 2 < c := mod_cast hc
  have h_exp : (2 : ℕ) * (2 * card n ^ 2 : ℕ) < (c : ℝ) := mod_cast by lia
  have h_factor : (c : ℝ) ≤ 3 * (c - (2 : ℕ) * (2 * card n ^ 2 : ℕ)) := by grind
  obtain ⟨h_int, h_le⟩ : Integrable (fun s : S ↦ N s ^ (-c : ℝ)) ν ∧
      ∫ s : S, N s ^ (-c : ℝ) ∂ν ≤
        (3 * 1) ^ (2 * card n ^ 2) * 3 * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1⁻¹} :=
    integral_rpow_neg_le_of_measure_le (Continuous.measurable (by fun_prop)) (fun _ ↦ one_le_norm _)
      (by norm_num) (measure_ball_ne_top_of_isProperMap ν hj 1⁻¹) h_layers h_exp h_factor
  have h_split (s : S) :
      (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c = 2 ^ c * N s ^ (-c : ℝ) := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, div_pow, div_eq_mul_inv]
  have h_const : (2 : ℝ) ^ c * (3 ^ (2 * card n ^ 2) * 3) ≤ 16 ^ c :=
    calc _ ≤ (2 : ℝ) ^ c * 3 ^ c := by
          grw [← pow_succ, pow_le_pow_right₀ (by norm_num) (show 2 * card n ^ 2 + 1 ≤ c by lia)]
      _ ≤ 16 ^ c := by grw [← mul_pow, show (2 * 3 : ℝ) ≤ 16 by norm_num]
  simp only [h_split]
  refine ⟨h_int.const_mul _, ?_⟩
  calc ∫ s : S, 2 ^ c * N s ^ (-c : ℝ) ∂ν
      ≤ 2 ^ c * (3 ^ (2 * card n ^ 2) * 3) * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by
        grw [integral_const_mul, h_le, mul_one, inv_one, ← mul_assoc]
    _ ≤ 16 ^ c * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by gcongr

end New.DiscreteSeries

end HaarCovering
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- O is a discrete valuation ring (in particular a domain). -/
class DVR (O : Type*) [CommRing O] extends IsDomain O, IsDiscreteValuationRing O

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

/-- Evaluation of relations. A finitely supported function `f` from `Γ` to `n × n` matrices over
`O` is sent to the `O`-linear map `c ↦ ∑ γ, f γ • c γ` from functions `Γ → Bⁿ` to `Bⁿ`. The
dependence on `f` is linear over the matrix ring. -/
@[simp]
def relEval : (Γ →₀ Matrix n n O) →ₗ[Matrix n n O] (Γ → n → B) →ₗ[O] n → B :=
  (bilinearCombination (Matrix n n O) O).flip

/-- The length of S/(S ∩ T) as an A-module, for submodules S, T of M. -/
def relLength : ℕ∞ := length A (S ⧸ T.submoduleOf S)

variable {R B S T Z}

/-! ### Maps and monotonicity of relative lengths -/

@[simp]
lemma relLength_eq_zero : relLength S T = 0 ↔ S ≤ T := by simp [relLength, length_quotient]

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
-- module Solutions.GRHReadable.Lib.General.Analysis.MeanValueAndTaylor
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-- Averaging over a family of measure preserving maps. Let `μ` be s-finite. Let `T θ`, for `θ` in
`ℝ / ℤ`, be jointly measurable maps that preserve `μ`. If `f` is integrable and the mean of
`f (T θ x)` over `θ` is `g x` for every `x`, then `f` and `g` have the same integral. -/
theorem New.integral_eq_of_circle_mean {G : Type*} [MeasurableSpace G] {μ : Measure G} [SFinite μ]
    {f g : G → ℂ} {T : UnitAddCircle → G → G} (hT_meas : Measurable T.uncurry)
    (hT : ∀ θ : UnitAddCircle, MeasurePreserving (T θ) μ μ) (hf : Integrable f μ)
    (h_mean : ∀ x : G, ∫ θ : UnitAddCircle, f (T θ x) = g x) :
    ∫ x : G, f x ∂μ = ∫ x : G, g x ∂μ := by
  -- Fubini's theorem: average over `θ` last; each `T θ` preserves `μ`, so the inner integral is
  -- then the integral of `f`.
  calc ∫ x : G, f x ∂μ = ∫ _ : UnitAddCircle, ∫ x : G, f x ∂μ := by simp [Measure.real]
    _ = ∫ x : G, (∫ θ : UnitAddCircle, f (T θ x)) ∂μ :=
      (integral_integral_skew_product (fun θ ↦ (hT θ).map_eq) (hf.comp_snd _) hT_meas).symm
    _ = ∫ x : G, g x ∂μ := by simp only [h_mean]

/-- The mean value property: the mean over the unit circle of a function holomorphic on the closed
unit disc is its value at the centre. -/
theorem New.integral_comp_toCircle_eq_apply_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    ∫ θ : UnitAddCircle, f θ.toCircle = f 0 := by
  -- Mathlib's mean value property, with the period of the angle rescaled from `2π` to `1`.
  calc ∫ θ : UnitAddCircle, f θ.toCircle
      = ∫ t in (0 : ℝ)..1, f (Circle.exp (2 * π * t)) := by
        simp [← AddCircle.intervalIntegral_preimage 1 0, toCircle, -Circle.coe_exp]
    _ = circleAverage f 0 1 := by
        rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ f (Circle.exp t)) (by positivity)]
        simp [circleAverage, circleMap]
    _ = f 0 := (hf.diffContOnCl_ball (by rw [abs_one])).circleAverage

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

namespace New

@[simp]
lemma coeff_taylorAtZero {f : ℂ → ℂ} (n : ℕ) :
    coeff n (taylorAtZero f) = iteratedDeriv n f 0 / n ! :=
  coeff_mk n _

@[simp]
lemma constantCoeff_taylorAtZero {f : ℂ → ℂ} : constantCoeff (taylorAtZero f) = f 0 := by
  simp [taylorAtZero]

@[simp]
lemma taylorAtZero_const (c : ℂ) : (taylorAtZero fun _ : ℂ ↦ c) = C c := by
  ext ⟨_ | n⟩ <;> simp [iteratedDeriv_const]

/-- The Taylor series `taylorAtZero` at 0 of `z ↦ f (a * z)` is that of `f` with the `n`-th
coefficient multiplied by `a ^ n` (`PowerSeries.rescale a`). No analyticity is needed. -/
@[simp]
lemma taylorAtZero_comp_mul (a : ℂ) (f : ℂ → ℂ) :
    taylorAtZero (fun z : ℂ ↦ f (a * z)) = rescale a (taylorAtZero f) := by
  -- each derivative of `z ↦ f (a * z)` brings out one factor `a`
  have h_deriv (n : ℕ) : iteratedDeriv n (fun z : ℂ ↦ f (a * z)) =
      fun z : ℂ ↦ a ^ n * iteratedDeriv n f (a * z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      ext z
      simp [iteratedDeriv_succ, ih, deriv_comp_mul_left, _root_.pow_succ, mul_assoc]
  ext n
  simp [h_deriv, mul_div_assoc]

/-- The Taylor series at 0 of a sum of two functions analytic at 0 is the sum of their Taylor
series. -/
@[simp]
lemma taylorAtZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z + g z) = taylorAtZero f + taylorAtZero g := by
  ext n
  simp [iteratedDeriv_fun_add, hf.contDiffAt, hg.contDiffAt, add_div]

/-- The Taylor series at 0 of a product of two functions analytic at 0 is the product of their
Taylor series. -/
@[simp]
lemma taylorAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z * g z) = taylorAtZero f * taylorAtZero g := by
  ext n
  -- Leibniz's rule for `(f g)⁽ⁿ⁾`, with `n.choose i / n ! = 1 / (i ! * (n - i)!)` in each term
  simp only [coeff_mul, coeff_taylorAtZero, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    sum_div, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [cast_choose ℂ (mem_range_succ_iff.1 hi)]
  field [factorial_ne_zero]

/-- Let `f` be analytic at 0 and `P` a polynomial. Then the Taylor series of `P ∘ f` is `P`
evaluated at the Taylor series of `f`. -/
@[simp]
lemma taylorAtZero_eval {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (P : Polynomial ℂ) :
    taylorAtZero (fun z : ℂ ↦ P.eval (f z)) = Polynomial.aeval (taylorAtZero f) P := by
  -- build `P` by adding constants and multiplying by `X`; `taylorAtZero` respects both
  induction P using Polynomial.recOnHorner with
  | M0 => simp
  | MC P c _ _ ih => simp (disch := fun_prop) [ih]
  | MX P _ ih => simp (disch := fun_prop) [ih]

/-- The Taylor series at 0 of `f ^ n` is the `n`-th power of that of `f`, for `f` analytic
at 0. -/
@[simp]
lemma taylorAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorAtZero (fun z : ℂ ↦ f z ^ n) = taylorAtZero f ^ n := by
  simpa using taylorAtZero_eval hf (Polynomial.X ^ n)

end New

end TaylorSeries

/-! ## A bound of x^l by a factorial and an exponential -/

/-!
## Smoothness of matrix operations and extension of analytic germs

Matrices carry the elementwise sup norm. The exponent `N` is any order of smoothness, finite, `∞`
or analytic (`ω`).
-/

section SmoothMatrices

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ContDiff _root_.Matrix.Norms.Elementwise _root_.NormedSpace

namespace New

variable {X l m o : Type*}
  {N : ℕ∞ω} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]

/-- Complex conjugation is smooth over `ℝ`, of every order `N`. -/
@[fun_prop]
lemma contDiff_conj : ContDiff ℝ N (starRingEnd ℂ) := Complex.conjCLE.contDiff

/-- Matrix multiplication of complex matrices is smooth over `ℝ` for the elementwise norm. -/
@[fun_prop]
lemma contDiff_matrix_mul [Fintype o] :
    ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ ↦ p.1 * p.2 := by
  refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

/-- The conjugate transpose of complex matrices is smooth over `ℝ` for the elementwise norm. -/
@[fun_prop]
lemma contDiff_conjTranspose : ContDiff ℝ N (conjTranspose : Matrix l m ℂ → Matrix m l ℂ) := by
  refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
  simp only [conjTranspose_apply, ← starRingEnd_apply]
  fun_prop

/-- The exponential of complex square matrices is smooth over `ℝ` for the elementwise norm. -/
@[fun_prop]
lemma contDiff_matrix_exp [DecidableEq m] : ContDiff ℝ N (NormedSpace.exp (𝔸 := Matrix m m ℂ)) := by
  -- The goal uses the elementwise norm, but `exp` is known to be analytic for the operator norm.
  -- The identity `e` from the first normed space to the second is a continuous linear
  -- equivalence, so smoothness carries over.
  open _root_.Matrix.Norms.Operator in
    let e : (m → m → ℂ) ≃L[ℝ] Matrix m m ℂ := .refl ..
    have h_exp : ContDiff ℝ N (exp (𝔸 := Matrix m m ℂ)) :=
      AnalyticOnNhd.contDiff fun A _ ↦ exp_analytic A
    -- `e` is the identity map, so `e.symm ∘ exp ∘ e` is `exp` itself, now for the elementwise norm
    have h_conj : ContDiff ℝ N (e.symm ∘ exp (𝔸 := Matrix m m ℂ) ∘ e) :=
      e.symm.contDiff.comp (h_exp.comp e.contDiff)
    exact h_conj

end New

end SmoothMatrices
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- Let S be the ring of a p-adic test, that is, the product of its family of valuation rings, with
its ring map from O_C. Then the kernel of Fontaine's map θ: W(S^♭) → S is the principal ideal
generated by the image of ξ = ∑_{0 ≤ i < p} [ε^{1/p}]^i ∈ A_inf = W(O^♭) under the map
W(O^♭) → W(S^♭) induced by the algebra map O^♭ → S^♭, where O^♭ is the tilt of O_C. -/
@[simp]
lemma ker_theta :
    ker (fontaineTheta c.ProdRing p) = span {xi.map (algebraMap OFlat (PreTilt c.ProdRing p))} := by
  -- `θ` kills `ξ`: it commutes with `tiltMap`, and `θ ξ = 0` over `O_C`.
  have hξ : xi.map (algebraMap OFlat c.TiltRing) ∈ ker (fontaineTheta c.ProdRing p) :=
    mem_ker.mpr ((fontaineTheta_map_tiltMap c.structureMap xi).trans (by rw [theta_xi, map_zero]))
  -- A `p`-saturated ideal of Witt vectors is generated by any of its elements whose zeroth
  -- coordinate divides the zeroth coordinates of all its elements
  -- (`Witt.dvd_of_mem_of_constantCoeff_dvd`).
  refine le_antisymm
    (fun w hw ↦ mem_span_singleton.mpr (Witt.dvd_of_mem_of_constantCoeff_dvd hξ ?_ ?_ w hw))
    ((span_singleton_le_iff_mem _).mpr hξ)
  · -- the kernel is `p`-saturated, since `p` is regular in `c.ProdRing`
    simp [c.isLeftRegular_p.mul_left_eq_zero_iff]
  · -- divisibility of zeroth coordinates is read off after untilting: `ξ₀♯ ∣ p ∣ a₀♯`
    refine fun a ha ↦ c.dvd_of_untilt_dvd ?_
    calc
      _ = c.structureMap xi.constantCoeff.untilt := untilt_tiltMap ..
      _ ∣ c.structureMap p := map_dvd _ untilt_constantCoeff_xi_dvd_p
      _ ∣ a.constantCoeff.untilt := by
        -- modulo `p`, `a₀♯` is `θ a = 0`
        simp [← Quotient.eq_zero_iff_dvd, ← mk_fontaineTheta, mem_ker.mp ha]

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
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.AlmostDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

section VDescent

open _root_.RingHom hiding mk
open _root_.LinearMap hiding lTensor rTensor mk ker rTensor_tensor
open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.Function _root_.GRHReadable.New.Period _root_.ValuationRing _root_.Module _root_.NeZero _root_.Algebra _root_.TensorProduct.Algebra _root_.Ideal.Algebra _root_.ULift _root_.IsLocalRing _root_.Module.IsLocalRing _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.TensorProduct.AlgebraTensorModule _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison _root_.Filter _root_.Localization _root_.CategoryTheory.Localization _root_.CategoryTheory.MonoidalCategory _root_.Module.Flat _root_.WittVector _root_.AlgHom
open _root_.ModuleCat hiding ofHom

variable {p : ℕ}
  [ThePrime p]
  {S M : Type}
  {M' M'' V A : Type _}
  [CommRing S]
  [AddCommGroup M]
  [AddCommGroup M']
  [AddCommGroup M'']
  [CommRing V]
  [CommRing A]
  (N : Type)
  [AddCommGroup N]
  [Module OFlat N]
  [Algebra OFlat S]
  [Module S M]
  [Module S M']
  [Module S M'']
  {C : Type 1}
  [Category C]
  {K : AbFunctor C}
  {n : ℕ}
  {Φ : C ⥤ ModuleCat S}
  {z : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n}
  {f : M →ₗ[S] M'}
  {g : M' →ₗ[S] M''}

/-! ### Two facts of commutative algebra over O^♭ -/

local instance instIsScalarTower_solutions : IsScalarTower S S M := inferInstance

/-- For a functor Φ from C to S-modules, a functor K from C to abelian groups and a degree n: the
additive map that sends an S-linear map f: M → M' to the induced homomorphism
H^n(K, M ⊗_S Φ) → H^n(K, M' ⊗_S Φ). -/
def tensorPush :
    (M →ₗ[S] M') →+ H K (moduleCoeff (Φ ⋙ tensorWith S M)) n →+
      H K (moduleCoeff (Φ ⋙ tensorWith S M')) n :=
  (pushHom K (moduleCoeff (Φ ⋙ tensorWith S M)) (moduleCoeff (Φ ⋙ tensorWith S M')) n).comp <|
    AddMonoidHom.mk'
      (fun f ↦ coeffMap (Φ.whiskerLeft ((curriedTensor (ModuleCat S)).map (↟f)) :
        Φ ⋙ tensorWith S M ⟶ Φ ⋙ tensorWith S M'))
      (by aesop)

/-- The coefficient map of a composite of natural maps is the composite of the coefficient maps. -/
lemma coeffMap_comp {Ψ Θ : C ⥤ ModuleCat S} (β : Φ ⟶ Ψ) (β' : Ψ ⟶ Θ) :
    coeffMap (β ≫ β') = coeffMap β ≫ coeffMap β' :=
  rfl

/-- For a functor Φ to S-modules, the natural map M ⊗ Φ → M' ⊗ Φ induced by an S-linear map
f: M → M'. -/
def tensorCoeffMap (Φ : C ⥤ ModuleCat S) (f : M →ₗ[S] M') :
    Φ ⋙ tensorWith S M ⟶ Φ ⋙ tensorWith S M' :=
  Φ.whiskerLeft ((curriedTensor (ModuleCat S)).map (↟f))

lemma tensorCoeffMap_comp :
    tensorCoeffMap Φ (g ∘ₗ f) = tensorCoeffMap Φ f ≫ tensorCoeffMap Φ g :=
  congrArg Φ.whiskerLeft ((curriedTensor (ModuleCat S)).map_comp (↟f) (↟g))

/-- `tensorPush f` is the push-forward along the map of coefficients M ⊗ Φ → M' ⊗ Φ induced by f. -/
lemma tensorPush_apply (f : M →ₗ[S] M') (x : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n) :
    tensorPush f x = push K (coeffMap (tensorCoeffMap Φ f)) n x :=
  rfl

@[simp]
lemma tensorPush_comp : tensorPush (g ∘ₗ f) z = tensorPush g (tensorPush f z) := by
  simp only [tensorPush_apply, tensorCoeffMap_comp, coeffMap_comp, push_comp]

/-! ### Reduction to valuation rings -/

end VDescent

/-!
## Acyclicity of points in tilts

`New.Variety.IsAcyclicAt φ F B` says that the functor Hom(B, φ –) with coefficients F∘φ has
cohomology F(B), in degree 0. `New.Variety.IsAcyclicOnPerfect F` says this for the tilt functor and
every perfect O♭-algebra B.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.HeisenbergModel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Fock.isVacuum_realVac _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Fock.piTensor_apply _root_.GRHReadable.New.Fock.polyVector_apply _root_.GRHReadable.New.Fock.polyVector_injective _root_.GRHReadable.New.Fock.polyVector_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_vacElem _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_weilOp _root_.GRHReadable.New.Heisenberg.IsVacuum.transport_apply _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heisenberg cocycles, vacua, the reproducing model and Schur's lemma

This file sets up an abstract setting for the Weil representation that covers the real places
and the adeles. The data are a topological abelian group `W` with a measure `μ`, a Heisenberg
cocycle `β` on `W`, and a vacuum `e` for it. It also defines multiplier actions of a group `G` on
`W`. The vacuum defines a space of integrable functions reproduced by a kernel, on which `W` acts
by a Heisenberg representation `ρ`. The file proves superposition and Schur's lemma for this model.

## Main definitions and results

* `New.Heisenberg W`: a continuous alternating bicharacter `β`, the cocycle of a Heisenberg group.
* `New.Heisenberg.IsVacuum`: a function `e` on `W` that plays the part of the matrix coefficient of
  a vacuum vector (a Gaussian, or a lattice indicator times a semicharacter).
* `New.Heisenberg.MultiplierAction`: a group `G` acting on `W` by symmetries, with a multiplier `Δ`
  that turns a double integral of `e` and `β` attached to the action into a given `c` (by default
  `1`).
* `New.Heisenberg.IsVacuum.Model`: integrable v with v x = ∫ v y β(y, x) e(x - y), a Banach space
  for the L¹ norm, with the representation `New.Heisenberg.IsVacuum.heisenbergRep`, the vector
  `New.Heisenberg.IsVacuum.vacElem` and the form `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.IsVacuum.form_eq_mul_modelInner`,
  `New.Heisenberg.IsVacuum.eq_smul_one_of_commute`: Schur's lemma. An invariant form is a multiple
  of the inner product, and a bounded operator that commutes with the representation is a scalar.
  `New.Heisenberg.IsVacuum.integral_form_eq_mul_modelInner` treats a form given as an integral.

## Relation to the literature

Known; see `Lib.Weil.Construction.WeilOperators` for sources.
-/

noncomputable section

/-!
## Heisenberg cocycles, representations, vacua and multiplier actions

* `New.Heisenberg.Rep`: isometric operators `ρ x` with `ρ x ∘ ρ y = β x y • ρ (x + y)`.
-/

/-!
## First properties of cocycles, representations and vacua

* `New.Heisenberg.IsVacuum.integral_norm_sq_eq_one`, `New.Heisenberg.IsVacuum.norm_le_one`: a vacuum
  has `L²` norm one and is bounded by one.
-/

section HeisenbergBasic

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex

namespace New.Heisenberg

end New.Heisenberg

end HeisenbergBasic

/-!
## A Heisenberg representation twisted by a group element

A group `G` acting on `W` and preserving the bicharacter `β` (a part of
`New.Heisenberg.MultiplierAction`) twists any Heisenberg representation: `New.Heisenberg.Rep.moveBy`
is `x ↦ ρ (g • x)`.
-/

/-!
## The L¹ reproducing model of a vacuum and Schur's lemma

* `New.Heisenberg.Rep.integrated`: the integrated action ∫ v y • R.ρ y f on any representation R.
* `New.Heisenberg.IsVacuum.map_eq_integral`, `New.Heisenberg.IsVacuum.hom_ext` (superposition):
  every v is the integral of the translates of the vacuum against v, so these translates determine
  bounded maps.
* `New.Heisenberg.IsVacuum.integrated_eq_smul`: in the model itself, the integrated action of v on
  w is w(0) • v.
-/

section Model

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Subtype _root_.LinearMap _root_.DFunLike

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  (H : Heisenberg W) [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W}
  {e : W → ℂ} [he : IsVacuum H μ e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### The space and its norm -/

variable [μ.IsAddHaarMeasure]

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

attribute [local simp] _root_.GRHReadable.New.Heisenberg.IsVacuum.norm_apply_le
attribute [local simp] _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_apply
/-- The inner product of the model is definite: if ⟨v, v⟩ = 0, then v = 0. -/
lemma eq_zero_of_modelInner_self {v : he.Model} (h : he.modelInner v v = 0) : v = 0 := by
  ext x
  -- If `v x ≠ 0`, the integral of the continuous function `‖v ·‖ ^ 2` is positive.
  by_contra hx_ne
  have h_pos : 0 < ∫ y : W, ‖v y‖ ^ 2 ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (x := x) (by fun_prop) (integrable_norm_sq v)
      (fun y ↦ sq_nonneg ‖v y‖) (by simpa using hx_ne)
  exact h_pos.ne' (mod_cast (modelInner_self v).symm.trans h)

end IsVacuum

/-! ### The integrated action -/

end New.Heisenberg

end Model

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.WeilOperators
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Fock.isVacuum_realVac _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Fock.piTensor_apply _root_.GRHReadable.New.Fock.polyVector_apply _root_.GRHReadable.New.Fock.polyVector_injective _root_.GRHReadable.New.Fock.polyVector_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil operators, orthogonal sums and transport of the reproducing model

This file defines the Weil operators of a multiplier action of a group `G` on `W` on the
reproducing model of a vacuum. It proves their cocycle relation, and shows that they preserve the
inner product. For cocycle `1` it defines the Weil representation and proves that it intertwines
the Heisenberg operators and is continuous. The file then treats orthogonal sums `W = W₁ × W₂`,
with tensor products of model vectors and Wiener's bound, and the transport of the model along
isomorphisms.

## Main definitions and results

* `New.Heisenberg.IsVacuum.weilOp_mul`, `New.Heisenberg.IsVacuum.modelInner_weilOp`: if c(g, 1) = 1,
  the Weil operators `New.Heisenberg.IsVacuum.weilOp` multiply up to the cocycle c and preserve the
  inner product.
* `New.Heisenberg.IsVacuum.weilRep`: for c = 1 the Weil representation; it intertwines ρ(x) and
  ρ(gx) (`New.Heisenberg.IsVacuum.weilRep_heisenbergOp`) and, for first countable G, is jointly
  continuous (`New.Heisenberg.IsVacuum.continuous_weilRep`). Elements that preserve `e` act by Δ(g)
  times substitution (`New.Heisenberg.IsVacuum.weilRep_apply_of_vacuum_smul`). The operator of g
  has norm at most ‖vac‖ |Δ(g)| (`New.Heisenberg.IsVacuum.norm_weilRep_le`).

Notions from other files:
* `New.Heisenberg.IsVacuum.Model`: the integrable functions v with v x = ∫ v y β(y, x) e(x - y),
  with the L¹ norm and the inner product `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.MultiplierAction`: an action of `G` on `W` preserving `β` and `μ`, with a
  multiplier `Δ` and a cocycle `c`.
* `New.Heisenberg.IsVacuum.heisenbergOp`, `New.Heisenberg.IsVacuum.vacElem`: the Heisenberg
  operators ρ(x) on the model and the vacuum `e` as an element of the model.

## Relation to the literature

This file contributes to the adelic Weil representation of a unitary group and the invariant theta
functional. See `Lib.Weil.MixedModel.ZeroTerm`. Sources: Weil; Kudla.

The usual proof of the product rule ω(g) ω(h) = ω(gh) compares ω with a Schrödinger model on a
Siegel parabolic subgroup of a split space, and then uses the Iwasawa decomposition and the sum
V ⊕ V⁻. The proof here does not use a Schrödinger model. The scalar c(g, h) in
ω(g) ω(h) = c(g, h) ω(gh) is an integral of three vacua times values of the multiplier
(`New.Heisenberg.IsVacuum.weilOp_inv_mul_weilOp_mul_weilOp`). Later files show directly that it is
1, from three local facts: a Gaussian determinant at the real places (`New.Fock.realAction`),
positivity at the split places and the sign of a Gauss sum at the inert places
(`New.stdLattice.mem_cocycleRadical`). The formulas of the Schrödinger model are then proved for the
slices in `Lib.Weil.MixedModel.ZeroTerm`.
-/

noncomputable section

/-!
## Weil operators: cocycle relation, unitarity and continuity

Below, `B` is an action of `G` on `W` with multiplier `Δ` and cocycle `c`
(`New.Heisenberg.MultiplierAction`), `A` one with cocycle `1`, `ρ = heisenbergOp` and
`vac = vacElem`.

* `New.Heisenberg.IsVacuum.weilOp`: the operator v ↦ Δ(g) ∫ v(y) ρ(gy) vac dμ(y).
* `New.Heisenberg.IsVacuum.integrated_moveBy_vacElem_eq_smul`: a nonzero overlap with the vacuum
  determines a unitary intertwining operator.
* `New.Heisenberg.IsVacuum.cocycleRadical`: the elements s with c(g, s) = 1 for all g, a subgroup.
-/

namespace New.Heisenberg.IsVacuum

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Heisenberg.Rep _root_.ContinuousLinearMap

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : IsVacuum H μ e]
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (A : H.MultiplierAction μ e G) (g h k : G)
  (x : W) (v w : Model H)

/-! ### The operators of an action with a cocycle -/

/-! ### The Weil representation -/

attribute [local semireducible] _root_.GRHReadable.New.Heisenberg.IsVacuum.weilRep in
/-- Let e be a vacuum for β and μ, and let `A` be a multiplier action of G on W with trivial
cocycle, that is, an action preserving β and μ with multiplier Δ. Let ω = `weilRep A` be the Weil
representation on `Model H` (the integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y)), given by
ω(g)v = Δ(g) ∫ v(y) ρ(g • y) e dμ(y). Then the overlap ⟨vac, ω(g) vac⟩ = (ω(g) vac)(0) of the Weil
operator of `g` is the inverse of conj Δ(g): conj Δ(g) · (ω(g) e)(0) = 1. -/
lemma conj_delta_mul_weilRep_vacElem : starRingEnd ℂ (A.Δ g) * weilRep A g vacElem 0 = 1 := by
  -- The overlap determines `ω(g)` (`integrated_moveBy_vacElem_eq_smul`); compare with the
  -- definition of `ω(g)` on the unit vector `ω(g) vac`.
  have h_surj : Function.Surjective (weilRep A g) := fun v ↦
    ⟨weilRep A g⁻¹ v, by rw [rep_apply_apply, mul_inv_cancel, map_one, one_apply_eq_self]⟩
  have h_eq : weilRep A g vacElem =
      (A.Δ g * starRingEnd ℂ (weilRep A g vacElem 0)) • weilRep A g vacElem := by
    calc weilRep A g vacElem = A.Δ g • (heisenbergRep.moveBy A g).integrated vacElem vacElem := by
          unfold weilRep; show weilOp A g vacElem = _; unfold weilOp; rfl
      _ = (A.Δ g * starRingEnd ℂ (weilRep A g vacElem 0)) • weilRep A g vacElem := by
        rw [mul_smul, integrated_moveBy_vacElem_eq_smul A g vacElem (weilRep A g) h_surj
          (modelInner_weilRep A g) fun y w ↦ weilRep_heisenbergOp A g y w]
  have h_unit : modelInner (weilRep A g vacElem) (weilRep A g vacElem) = 1 := by
    rw [modelInner_weilRep, modelInner_vacElem, vacElem_apply, he.apply_zero]
  have h_one : A.Δ g * starRingEnd ℂ (weilRep A g vacElem 0) = 1 := by
    calc A.Δ g * starRingEnd ℂ (weilRep A g vacElem 0)
        = modelInner (weilRep A g vacElem)
            ((A.Δ g * starRingEnd ℂ (weilRep A g vacElem 0)) • weilRep A g vacElem) := by
          rw [map_smul, h_unit, smul_eq_mul, mul_one]
      _ = 1 := by rw [← h_eq, h_unit]
  simpa using congrArg (starRingEnd ℂ) h_one

end New.Heisenberg.IsVacuum

/-!
## Orthogonal sums, tensor products of model vectors and Wiener's bound

* `New.Heisenberg.IsVacuum.wiener_bound`: a sum of coefficients along a group homomorphism into `W₁`
  is bounded by the number of terms that fall in a fixed compact set, times a constant `M` and the
  norm of the model vector `v`.
* `New.Heisenberg.OrthogonalSum.tmul`: the tensor product of model vectors, a product of functions.
  It is multiplicative for norms and inner products (`New.Heisenberg.OrthogonalSum.norm_tmul`,
  `New.Heisenberg.OrthogonalSum.modelInner_tmul`).
* `New.Heisenberg.OrthogonalSum.weilRep_tmul`, `New.Heisenberg.Rep.integrated_tmul`: the tensor
  product is compatible with the Weil representation and with the integrated action.
-/

/-!
## Transport of the model along a linear or conjugate linear isomorphism

Let `e`, `e'` be vacua (`New.Heisenberg.IsVacuum`) for Heisenberg cocycles on `W`, `W'`, and let
`φ : W' ≃ W` be an isomorphism of topological groups that matches the vacua and matches the cocycles
up to `σ`, the identity or the conjugation of `ℂ`. `New.Heisenberg.IsVacuum.transport` is the
`σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the models `New.Heisenberg.IsVacuum.Model` (integrable
functions reproduced by the vacuum kernel); `New.Heisenberg.IsVacuum.map_integral_and_map_vacuum` is
the change of variables behind it.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
namespace GRHReadable.Finset end GRHReadable.Finset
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

/-- The bounded sesquilinear form on the Fock space, conjugate-linear in the first variable:
(c, c′) ↦ ∫ c̄ c′ for the measure `New.Fock.normalizedVolume`. -/
abbrev fockInner : fockSpace ε →L⋆[ℂ] fockSpace ε →L[ℂ] ℂ := modelInner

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

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.WeightedNorms
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The moment `fockMoment N v` = ∫ (1 + ‖y‖)^N |v(y)| dy in [0, ∞], with ‖y‖ the sup norm and dy
Lebesgue measure divided by π^|ι|. -/
noncomputable def fockMoment : ENNReal := ∫⁻ y : ι → ℂ,
  (1 + ‖y‖ₑ) ^ N * ‖v y‖ₑ ∂normalizedVolume ι

lemma integrable_fockVector (f : fockSpace ε) : Integrable (⇑f) (normalizedVolume ι) :=
  f.prop.1

lemma enorm_eq_lintegral_enorm (f : fockSpace ε) :
    ‖f‖ₑ = ∫⁻ x : ι → ℂ, ‖f x‖ₑ ∂normalizedVolume ι := by
  rw [← ofReal_norm, Heisenberg.IsVacuum.norm_eq_integral_norm f,
    ofReal_integral_norm_eq_lintegral_enorm (integrable_fockVector f)]

/-- The moment of order 0 is the L¹ norm of the Fock vector `v`. -/
lemma fockMoment_zero : fockMoment 0 v = ‖v‖ₑ := by
  simp [fockMoment, enorm_eq_lintegral_enorm]

lemma fockMoment_eq :
    fockMoment N v =
      ∫⁻ y : ι → ℂ, ENNReal.ofReal ((1 + ‖y‖) ^ N * ‖v y‖) ∂normalizedVolume ι := by
  simp (disch := bound) [fockMoment, ENNReal.ofReal_add]

/-- The Heisenberg translation by `y` multiplies the moment of order `N` by at most
`(1 + ‖y‖) ^ N`. -/
lemma fockMoment_realHeisenbergOp_le (y : ι → ℂ) :
    fockMoment N (realHeisenbergOp y v) ≤ (1 + ‖y‖ₑ) ^ N * fockMoment N v := by
  -- Substitute `x + y`: then `‖realHeisenbergOp y v (x + y)‖ = ‖v x‖`, and the weight is
  -- submultiplicative.
  have h_weight (x : ι → ℂ) : 1 + ‖x + y‖ₑ ≤ (1 + ‖y‖ₑ) * (1 + ‖x‖ₑ) := by
    grw [enorm_add_le]
    exact le_self_add.trans_eq (b := 1 + (‖x‖ₑ + ‖y‖ₑ) + ‖y‖ₑ * ‖x‖ₑ) (by ring)
  calc
    fockMoment N (realHeisenbergOp y v) = ∫⁻ x,
      (1 + ‖x + y‖ₑ) ^ N * ‖v x‖ₑ ∂normalizedVolume ι := by
      rw [fockMoment, ← lintegral_add_right_eq_self _ y]
      simp [← ofReal_norm, Heisenberg.norm_eq_one]
    _ ≤ ∫⁻ x, ((1 + ‖y‖ₑ) * (1 + ‖x‖ₑ)) ^ N * ‖v x‖ₑ ∂normalizedVolume ι := by
      gcongr with x
      exact h_weight x
    _ = (1 + ‖y‖ₑ) ^ N * fockMoment N v := by
      simp [fockMoment, mul_pow, mul_assoc, lintegral_const_mul']

/-- The Fock vector v is a Schwartz vector: all its moments `fockMoment N v` are finite. -/
def _root_.GRHReadable.New.Exchange.IsSchwartzVector : Prop := ∀ N : ℕ, fockMoment N v ≠ ⊤

variable {v}

/-! ### Functionals, polynomial vectors and integrals -/

/-- For every complex polynomial `P`, the polynomial vector `polyVector ε P` has finite moment of
every order `N`. Here `polyVector ε P` is x ↦ P(ζ(x)) exp(−|x|²/2), with ζ(x)ᵢ equal to x̄ᵢ where
`ε i = 1` and xᵢ otherwise. `fockMoment N c` = ∫ (1 + ‖y‖)^N |c(y)| dy, with ‖y‖ the sup norm and dy
Lebesgue measure divided by π^|ι|. -/
lemma fockMoment_polyVector_ne_top (P : MvPolynomial ι ℂ) :
    fockMoment N (polyVector ε P) ≠ ⊤ := by
  -- The integrand is at most `|C| * exp ((N + k) * ‖y‖) * ‖realVac y‖`, which is integrable.
  obtain ⟨k, C, h_eval⟩ : ∃ (k : ℕ) (C : ℝ), ∀ l : ι → ℂ,
      ‖MvPolynomial.eval l P‖ ≤ |C| * Real.exp (k * ‖l‖) := exists_norm_eval_le_exp P
  have h_int : Integrable (fun y : ι → ℂ ↦ |C| * (Real.exp ((N + k) * ‖y‖) * ‖realVac y‖))
      (normalizedVolume ι) :=
    (integrable_exp_mul_realVac _).const_mul _
  rw [fockMoment_eq, ← lt_top_iff_ne_top]
  refine lt_of_le_of_lt (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_) h_int.lintegral_lt_top
  -- Use `1 + ‖y‖ ≤ exp ‖y‖` and `‖holomorphicCoord ε y‖ = ‖y‖`.
  calc
    _ = (1 + ‖y‖) ^ N * ‖MvPolynomial.eval (holomorphicCoord ε y) P‖ * ‖realVac y‖ := by
      simp [← mul_assoc]
    _ ≤ Real.exp ‖y‖ ^ N * (|C| * Real.exp (k * ‖holomorphicCoord ε y‖)) * ‖realVac y‖ := by
      grw [h_eval, add_comm, add_one_le_exp]
    _ = |C| * (Real.exp ((N + k) * ‖y‖) * ‖realVac y‖) := by
      simp only [norm_holomorphicCoord, add_mul, Real.exp_add, Real.exp_nat_mul]
      ring

lemma isSchwartzVector_vacVector : Exchange.IsSchwartzVector (vacVector : fockSpace ε) := fun N ↦ by
  simpa only [polyVector_one] using fockMoment_polyVector_ne_top (ε := ε) N 1

/-- Minkowski's inequality for moments: for a family `F t` of Fock vectors over an s-finite measure
`ν`, the moment of the Bochner integral `∫ F t dν(t)` is at most the lower integral of the moments
`fockMoment N (F t)`. -/
lemma fockMoment_integral_le :
    fockMoment N (integral ν F) ≤ ∫⁻ t : Y, fockMoment N (F t) ∂ν := by
  by_cases hF : Integrable F ν
  · -- `F t y` is the value at `0` of `realHeisenbergOp (-y) (F t)`, which is jointly continuous in
    -- `y` and `F t`; hence it is jointly measurable in `t` and `y`.
    have h_cont : Continuous (Function.uncurry fun (y : ι → ℂ) (f : fockSpace ε) ↦
        valueAt (0 : ι → ℂ) (realHeisenbergOp (-y) f)) := by fun_prop
    have h_meas :
        AEStronglyMeasurable (fun p : Y × (ι → ℂ) ↦ F p.1 p.2) (ν.prod (normalizedVolume ι)) := by
      simpa using h_cont.comp_aestronglyMeasurable₂
        (aestronglyMeasurable_id (μ := normalizedVolume ι)).comp_snd
          hF.aestronglyMeasurable.comp_fst
    -- Evaluation at `y` commutes with the integral.
    have h_apply (y : ι → ℂ) : (∫ t, F t ∂ν) y = ∫ t, F t y ∂ν := by
      rw [← valueAt_apply y, ← ContinuousLinearMap.integral_comp_comm (valueAt y) hF]
      simp only [valueAt_apply]
    -- Then the triangle inequality and Tonelli (`measurability` uses `h_meas`).
    calc
      _ ≤ ∫⁻ y, (1 + ‖y‖ₑ) ^ N * ∫⁻ t, ‖F t y‖ₑ ∂ν ∂normalizedVolume ι := by
        simp only [fockMoment, h_apply]
        grw [enorm_integral_le_lintegral_enorm]
      _ = ∫⁻ y, ∫⁻ t, (1 + ‖y‖ₑ) ^ N * ‖F t y‖ₑ ∂ν ∂normalizedVolume ι :=
        lintegral_congr fun y ↦ (lintegral_const_mul' _ _ (by finiteness)).symm
      _ = _ := (lintegral_lintegral_swap (by measurability)).symm
  · simp [fockMoment, integral_undef hF]

/-! ### Approximation by polynomial vectors -/

omit [DecidableEq ι] in
/-- For reals s, t ≥ 0 and u in ℂ^ι with s ≤ (‖u‖ + 1)t, where ‖u‖ is the sup norm, the
Gaussian absorbs the factor: s^N · ‖realVac u‖ ≤ exp(N²) · t^N, where
‖realVac u‖ = exp(−Σ |u_i|² / 2). -/
lemma pow_mul_realVac_le {s t : ℝ} {u : ι → ℂ} (h_le_mul : s ≤ (‖u‖ + 1) * t) (hs_nonneg : 0 ≤ s)
    (ht_nonneg : 0 ≤ t) :
    s ^ N * ‖realVac u‖ ≤ Real.exp (N ^ 2) * t ^ N := by
  -- Use `‖u‖ + 1 ≤ exp ‖u‖`; the exponents compare because `‖u‖ ^ 2 ≤ (star u ⬝ᵥ u).re`.
  have h_exp : -(Star.star u ⬝ᵥ u).re / 2 + N * ‖u‖ ≤ N ^ 2 := by
    nlinarith [norm_sq_le_re_star_dotProduct_self u]
  grw [h_le_mul, add_one_le_exp, mul_comm, mul_pow, ← h_exp]
  simp [realVac, norm_exp, ← Real.exp_nsmul, ← mul_assoc, ← Real.exp_add]

/-- Gaussian domination of the Fock kernel: for `y, w` in ℂ^ι with sup norms,
`(1 + ‖w‖)^N · |e(w)| · |e(y)| · exp |Σᵢ conj(ζ(y)ᵢ) ζ(w)ᵢ| ≤ exp(N²) · (1 + ‖y‖)^N`. Here
`e = realVac` is the Gaussian x ↦ exp(−|x|²/2), and `ζ = holomorphicCoord ε` has i-th coordinate x̄ᵢ
if `ε i = 1` and xᵢ otherwise. So the kernel trades a polynomial weight in `w` for one in `y`. -/
lemma pow_mul_realVac_mul_realVac_mul_exp_le (y w : ι → ℂ) :
    (1 + ‖w‖) ^ N * (‖realVac w‖ * ‖realVac y‖ * rexp ‖Star.star (holomorphicCoord ε y) ⬝ᵥ
      holomorphicCoord ε w‖) ≤
      rexp (N ^ 2) * (1 + ‖y‖) ^ N := by
  -- Completing the square bounds the bracket by the Gaussian at `u`, `u i = ‖y i‖ - ‖w i‖`.
  let u : ι → ℂ := fun i ↦ ‖y i‖ - ‖w i‖
  -- In the coordinates, `‖realVac x‖ = exp (-∑ ‖x i‖² / 2)`, and `|ζ(y)* ζ(w)| ≤ ∑ ‖y i‖ ‖w i‖`.
  have h_norm_realVac (x : ι → ℂ) : ‖realVac x‖ = rexp (-(∑ i, ‖x i‖ ^ 2) / 2) := by
    simp [realVac, norm_exp, star_dotProduct_self_eq_sum, neg_div, -ofReal_pow]
  have h_s_le : ‖Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w‖ ≤ ∑ i,
    ‖y i‖ * ‖w i‖ := by
    grw [dotProduct, norm_sum_le]
    simp
  have h_norm_u (i : ι) : ‖u i‖ ^ 2 = (‖y i‖ - ‖w i‖) ^ 2 := by simp [u, ← ofReal_sub, sq_abs]
  have h_sum_u : ∑ i, ‖u i‖ ^ 2 =
      ∑ i, ‖w i‖ ^ 2 + ∑ i, ‖y i‖ ^ 2 - 2 * ∑ i, ‖y i‖ * ‖w i‖ := by
    simp only [h_norm_u, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h_sq :
      ‖realVac w‖ * ‖realVac y‖ * rexp ‖Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w‖ ≤
        ‖realVac u‖ := by
    simp only [h_norm_realVac, ← Real.exp_add, Real.exp_le_exp]
    linarith [h_s_le, h_sum_u]
  have h_tri : 1 + ‖w‖ ≤ (‖u‖ + 1) * (1 + ‖y‖) := by
    have h_norm_w_le : ‖w‖ ≤ ‖y‖ + ‖u‖ := by
      simpa [u, Pi.norm_def, ← ofReal_sub] using norm_le_insert (‖y ·‖) (‖w ·‖)
    nlinarith [norm_nonneg y, norm_nonneg u]
  grw [h_sq, pow_mul_realVac_le N h_tri (by positivity) (by positivity)]

/-- The monomial `∏ j, X (p j)` of a word `p : Fin k → ι`. -/
noncomputable def prodX {k : ℕ} (p : Fin k → ι) : MvPolynomial ι ℂ := ∏ j, .X (p j)

/-- The `n`-th partial sum of the exponential series of the reproducing kernel, as an operator:
`∑_{k < n} (1 / k!) ∑_{p : Fin k → ι} ⟨w_p, ·⟩ w_p`, where `w_p` is the polynomial vector of
`prodX p`, and `⟨a, ·⟩` is the continuous linear functional `fockInner a`, linear in the second
slot. -/
noncomputable def partialKernelOp (ε : ι → ℤˣ) (n : ℕ) : fockSpace ε →L[ℂ] fockSpace ε :=
  ∑ k ∈ range n, ∑ p : Fin k → ι,
    (k.factorial⁻¹ : ℂ) • (fockInner (polyVector ε (prodX p))).smulRight (polyVector ε (prodX p))

/-- The kernel of `1 - partialKernelOp ε n`: its value on the translate of the vacuum by `y`, at
`w`, is `e(w) e(y)` times the tail `exp s - ∑_{k < n} sᵏ / k!` of the exponential series at
`s = ζ(y)* ζ(w)`, with `e` the Gaussian and `ζ = holomorphicCoord ε`. Here it is multiplied by
`v y`. -/
lemma smul_one_sub_partialKernelOp_apply (v : fockSpace ε) (n : ℕ) (y w : ι → ℂ) :
    (v y • (1 - partialKernelOp ε n) (realHeisenbergOp y vacVector)) w =
      v y * realVac w * realVac y *
        (NormedSpace.exp (Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w) -
          ∑ k ∈ range n, (Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w) ^ k /
            k.factorial) := by
  set s : ℂ := Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w with hs_def
  -- Pairing with the translate of the vacuum evaluates at `y` (`modelInner_heisenbergOp_vacElem`).
  have h_apply : (v y • (1 - partialKernelOp ε n) (realHeisenbergOp y vacVector)) w =
      v y * ((realHeisenbergOp y vacVector : fockSpace ε) w - ∑ k ∈ range n, ∑ p : Fin k → ι,
        (k.factorial : ℂ)⁻¹ * starRingEnd ℂ (polyVector ε (prodX p) y) *
          polyVector ε (prodX p) w) := by
    simp [partialKernelOp, ← conj_modelInner (realHeisenbergOp _ _),
      modelInner_heisenbergOp_vacElem, ← valueAt_apply, ← mul_assoc]
  -- A translate of the vacuum is two Gaussians times `exp s` (`beta_mul_realVac`).
  have h_translate : (realHeisenbergOp y vacVector : fockSpace ε) w =
      realVac w * realVac y * NormedSpace.exp s := by
    simp [hs_def, beta_mul_realVac, exp_eq_exp_ℂ]
  -- Pairing the vectors of the monomial of a word `p` gives two Gaussians times a product.
  have h_word {k : ℕ} (p : Fin k → ι) :
      starRingEnd ℂ (polyVector ε (prodX p) y) * polyVector ε (prodX p) w = realVac w *
        (realVac y *
          ∏ j, Star.star (holomorphicCoord ε y (p j)) * holomorphicCoord ε w (p j)) := by
    simp [prodX, (isVacuum_realVac (ε := ε)).conj_apply, prod_mul_distrib]
    ring
  -- Their sum over all words of length `k` is the multinomial expansion of `s ^ k`.
  have h_pow (k : ℕ) :
      ∑ p : Fin k → ι, ∏ j, Star.star (holomorphicCoord ε y (p j)) * holomorphicCoord ε w (p j) =
        s ^ k := by
    simp [hs_def, dotProduct, Fintype.sum_pow]
  have h_sum : ∑ k ∈ range n, ∑ p : Fin k → ι, (k.factorial : ℂ)⁻¹ *
      starRingEnd ℂ (polyVector ε (prodX p) y) * polyVector ε (prodX p) w =
        realVac w * realVac y * ∑ k ∈ range n, s ^ k / k.factorial := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [mul_assoc, h_word, ← mul_sum, h_pow]
    ring
  rw [h_apply, h_translate, h_sum]
  ring

/-- Domination of the partial sums: with `ζ = holomorphicCoord ε`, `e = realVac` the Gaussian and
`s = ζ(y)* ζ(w)`, the weighted `n`-th partial sum `(1 + ‖w‖)^N v(y) e(w) e(y) ∑_{k < n} sᵏ / k!` has
norm at most `exp((m + N)²) (1 + ‖y‖)^(m + N) |v(y)| (1 + ‖w‖)^(-m)`, for every `n` and `m`. -/
lemma norm_smul_mul_sum_le (N m n : ℕ) (v : fockSpace ε) (y w : ι → ℂ) :
    ‖(1 + ‖w‖) ^ N • (v y * realVac w * realVac y *
        ∑ k ∈ range n, (Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w) ^ k /
          k.factorial)‖ ≤
      rexp ((m + N : ℕ) ^ 2) * ((1 + ‖y‖ₑ) ^ (m + N) * ‖v y‖ₑ).toReal *
        (1 + ‖w‖) ^ (-(m : ℝ)) := by
  set s : ℂ := Star.star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε w with hs_def
  have h_series : ‖∑ k ∈ range n, s ^ k / k.factorial‖ ≤ rexp ‖s‖ := by
    grw [norm_sum_le, ← sum_le_exp_of_nonneg (norm_nonneg _) n]
    simp
  calc
    _ ≤ (1 + ‖w‖) ^ N * (‖v y‖ * ‖realVac w‖ * ‖realVac y‖ * rexp ‖s‖) := by
      grw [norm_smul_of_nonneg (by positivity), norm_mul, h_series, norm_mul, norm_mul]
    _ = (1 + ‖w‖) ^ (m + N) * (‖realVac w‖ * ‖realVac y‖ * rexp ‖s‖) * ‖v y‖ /
        (1 + ‖w‖) ^ m := by field
    _ ≤ _ := by
      grw [hs_def, pow_mul_realVac_mul_realVac_mul_exp_le]
      simp [ENNReal.toReal_add, div_eq_mul_inv, ← mul_assoc]

/-- For a Fock vector `v` all of whose moments are finite, there is a single sequence of polynomials
`P n` such that `fockMoment N (v - polyVector ε (P n))` tends to 0 for every `N`. Here
`fockMoment N c` = ∫ (1 + ‖y‖)^N |c(y)| dy in [0, ∞], with ‖y‖ the sup norm on ℂ^ι and dy Lebesgue
measure divided by π^|ι|. `polyVector ε P` is the Fock vector x ↦ P(ζ(x)) exp(−|x|²/2), where ζ(x)ᵢ
is x̄ᵢ if `ε i = 1` and xᵢ if `ε i = -1`. -/
lemma exists_tendsto_fockMoment (hv : Exchange.IsSchwartzVector v) :
    ∃ P : ℕ → MvPolynomial ι ℂ, ∀ N : ℕ,
      Tendsto (fun n : ℕ ↦ fockMoment N (v - polyVector ε (P n))) atTop (nhds 0) := by
  -- The operator `partialKernelOp ε n` is the sum, over `k < n` and `p : Fin k → ι`, of `1 / k!`
  -- times the rank-one operator of the monomial `prodX p`. Its value at `v` is a polynomial
  -- vector, and `1 - partialKernelOp ε n` has as kernel two Gaussians times the tail of the
  -- exponential series, which tends to `0` dominatedly.
  -- `fun_prop` uses `h_cont` for the measurability of the integrands below.
  have h_cont : Continuous (realVac : (ι → ℂ) → ℂ) := (isVacuum_realVac (ε := ε)).cont
  let P (n : ℕ) : MvPolynomial ι ℂ := ∑ k ∈ range n, ∑ p : Fin k → ι,
    ((k.factorial⁻¹ : ℂ) * fockInner (polyVector ε (prodX p)) v) • prodX p
  have hP_eq (n : ℕ) : polyVector ε (P n) = partialKernelOp ε n v := by
    simp [P, partialKernelOp, smul_smul]
  refine ⟨P, fun N ↦ ?_⟩
  -- `G n` is the weighted integrand for the `n`-th partial sum of the series, `g` its limit.
  let s (p : (ι → ℂ) × (ι → ℂ)) : ℂ := Star.star (holomorphicCoord ε p.1) ⬝ᵥ holomorphicCoord ε p.2
  let G (n : ℕ) (p : (ι → ℂ) × (ι → ℂ)) : ℂ :=
    (1 + ‖p.2‖) ^ N • (v p.1 * realVac p.2 * realVac p.1 * ∑ k ∈ range n, s p ^ k / k.factorial)
  let g (p : (ι → ℂ) × (ι → ℂ)) : ℂ :=
    (1 + ‖p.2‖) ^ N • (v p.1 * realVac p.2 * realVac p.1 * NormedSpace.exp (s p))
  have h_le (n : ℕ) : fockMoment N (v - polyVector ε (P n)) ≤
      ∫⁻ p, .ofReal ‖G n p - g p‖ ∂(normalizedVolume ι).prod (normalizedVolume ι) :=
    calc
      _ = fockMoment N
          (∫ y, v y • (1 - partialKernelOp ε n) (realHeisenbergOp y vacVector)
            ∂normalizedVolume ι) := by
        rw [← map_eq_integral, hP_eq, _root_.sub_apply, one_apply_eq_self]
      _ ≤ ∫⁻ y, fockMoment N (v y • (1 - partialKernelOp ε n) (realHeisenbergOp y vacVector))
          ∂normalizedVolume ι :=
        fockMoment_integral_le N
      _ = ∫⁻ y, ∫⁻ w, .ofReal ((1 + ‖w‖) ^ N * ‖v y * realVac w * realVac y *
            (NormedSpace.exp (s (y, w)) - ∑ k ∈ range n, s (y, w) ^ k / k.factorial)‖)
            ∂normalizedVolume ι ∂normalizedVolume ι := by
        simp only [fockMoment_eq, smul_one_sub_partialKernelOp_apply, s]
      _ = _ := by
        rw [lintegral_prod _ (by fun_prop)]
        simp (disch := positivity) only [G, g, ← smul_sub, ← mul_sub, norm_smul, norm_mul,
          norm_sub_rev (NormedSpace.exp _), norm_of_nonneg]
  -- Dominated convergence for `G n → g`. With `m = (normalizedVolume ι).integrablePower` the weight
  -- `(1 + ‖p.2‖) ^ (-m)` is integrable.
  set m : ℕ := (normalizedVolume ι).integrablePower
  let bound (p : (ι → ℂ) × (ι → ℂ)) : ℝ :=
    rexp ((m + N : ℕ) ^ 2) * ((1 + ‖p.1‖ₑ) ^ (m + N) * ‖v p.1‖ₑ).toReal * (1 + ‖p.2‖) ^ (-(m : ℝ))
  have h_int_weight : Integrable (fun y : ι → ℂ ↦ ((1 + ‖y‖ₑ) ^ (m + N) * ‖v y‖ₑ).toReal)
      (normalizedVolume ι) :=
    integrable_toReal_of_lintegral_ne_top (by fun_prop) (hv (m + N))
  have h_int : Integrable bound ((normalizedVolume ι).prod (normalizedVolume ι)) :=
    (h_int_weight.const_mul _).mul_prod (normalizedVolume ι).integrable_pow_neg_integrablePower
  have h_dom (n : ℕ) (p : (ι → ℂ) × (ι → ℂ)) : ‖G n p‖ ≤ bound p :=
    norm_smul_mul_sum_le N m n v p.1 p.2
  have h_lim (p : (ι → ℂ) × (ι → ℂ)) : Tendsto (G · p) atTop (nhds (g p)) :=
    ((NormedSpace.expSeries_div_hasSum_exp (s p)).tendsto_sum_nat.const_mul _).const_smul _
  have h_tendsto : Tendsto
      (fun n : ℕ ↦ ∫⁻ p, .ofReal ‖G n p - g p‖ ∂(normalizedVolume ι).prod (normalizedVolume ι))
      atTop (nhds 0) :=
    tendsto_lintegral_norm_of_dominated_convergence (fun n ↦ by fun_prop) h_int.hasFiniteIntegral
      (fun n ↦ .of_forall (h_dom n)) (.of_forall h_lim)
  exact tendsto_nhds_bot_mono' h_tendsto h_le

/-! ### The Weil representation -/

end New.Fock

/-!
## Bounds for functionals controlled by short differences

The hypothesis: ℓ is a bounded functional whose values are controlled by its differences under
Heisenberg translations `New.Fock.realHeisenbergOp` of size at most t.
-/
end GRHReadable
end


