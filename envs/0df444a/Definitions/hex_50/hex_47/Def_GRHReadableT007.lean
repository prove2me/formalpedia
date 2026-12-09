-- Prove2me | Definitions.hex_50.hex_47.Def_GRHReadableT007
-- name    : GRHReadableT007
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:16:58.201457+00:00
-- url     : https://prove2.me/theorems/5047b0d5-ad60-5604-b2d1-588ae0be5bff
-- title:
--   Definitions bundle GRHReadableT007 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 179 declarations of that development: 28 definitions, 1 inductive type or structure, 41 instances and 109 theorems. The definitions and types are `GRHReadable.New.Lift.Chart`, `GRHReadable.New.Lift.Chart.E`, `GRHReadable.New.Lift.Chart.S`, `GRHReadable.New.Lift.Chart.seriesEquiv`, `GRHReadable.New.Lift.Chart.z`, `GRHReadable.New.Lift.WittFq`, `GRHReadable.New.Lift.flatFq`, `GRHReadable.New.Lift.thetaPhiInv`, `GRHReadable.New.Period.Amax`, `GRHReadable.New.Period.Amax.xiDivP`, `GRHReadable.New.Period.BPlus`, `GRHReadable.New.Period.BdR`, `GRHReadable.New.Period.BdRPlus`, `GRHReadable.New.Period.Bmax`, `GRHReadable.New.Period.OC.toPadicIntAlgHom`, `GRHReadable.New.Period.OFlat.iterateSeq`, `GRHReadable.New.Period.amaxImage`, `GRHReadable.New.Period.thetaAmax`, `GRHReadable.New.Period.thetaBPlus`, `GRHReadable.New.Period.thetaBdR`, `GRHReadable.New.Period.thetaEquiv`, `GRHReadable.New.Period.toWittResidue`, `GRHReadable.New.QuadField.betaK`, `GRHReadable.New.adicMap`, `GRHReadable.New.cyclotomicChar`, `GRHReadable.New.cyclotomicCharMod`, `GRHReadable.New.cyclotomicGp`, `GRHReadable.New.extendAction`, `GRHReadable.New.locAction`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.Places.DecompositionCyclotomic`, `Lib.ClassField.Places.GaloisDefs`, `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.NumberTheory.ImaginaryQuadraticField`, `Lib.PadicHodge.Kisin.Charts`, `Lib.PadicHodge.PeriodRings.Ainf`, `Lib.PadicHodge.PeriodRings.AxTheorem`, `Lib.PadicHodge.PeriodRings.CrystallineRings`, `Lib.PadicHodge.PeriodRings.DeRhamPeriods`.
--
--   **Imports.** It imports the bundles `GRHReadableT000` and `GRHReadableT001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT014`, `GRHReadableT015`, `GRHReadableT016`, `GRHReadableT017`, `GRHReadableT018`, `GRHReadableT019`, `GRHReadableT020` and `GRHReadableT021`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000
import Definitions.hex_df.hex_e9.Def_GRHReadableT001

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vocabulary of Galois theory: places, decomposition, Frobenius elements and inertia

This file sets up the vocabulary of Galois theory used by the cohomology files. A Galois group is an
abstract group `Γ` acting on a field `Ω`, and a place of `Ω` is a valuation subring `A`.
`New.IsFrob A q σ` says that `σ` stabilises `A` and that `σ • x - x ^ q` lies in the maximal ideal
for every `x` in `A`. Inertia is the case `q = 1`.

* `New.IsProGalois`, `New.IsLocalGalois`: `Γ` is the profinite Galois group of `Ω / K`; in the local
  case `Ω` is moreover algebraically closed of characteristic `0`, `Γ` stabilises `A`, and `A ∩ K`
  (`New.valRingBelow`) is a discrete valuation ring with finite residue field.
* `New.decompGroup`, `New.inertiaGroup`, `New.IsFrob`, `New.IsPlaceOver`: decomposition group,
  inertia group, Frobenius elements, and places over a nonzero prime of the ring of integers
  `𝓞 K` of a field `K`.
* `New.IsComplexConj`, `New.cyclotomicChar`, `New.cyclotomicCharIn`: complex conjugations and the
  `l`-adic cyclotomic character.

Notions from Mathlib used in the statements:
* `A : ValuationSubring Ω`: a subring that contains `x` or `x⁻¹` for every nonzero `x`, with its
  valuation `A.valuation`; `A.valuation x ≤ 1` means `x ∈ A`, and `< 1` means `x` lies in the
  maximal ideal.
* `IsGaloisGroup Γ K Ω`: `Γ` acts faithfully on `Ω`, fixing `K`, and the elements of `Ω` fixed by
  `Γ` are those of `K`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

open _root_.NumberField _root_.Pointwise _root_.MulAction _root_.Units _root_.NumberField.Units _root_.MulSemiringAction _root_.ValuationSubring _root_.SetLike

namespace New

variable (O Γ : Type*)
  (K Ω : outParam Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]

instance instTopologicalSpaceDiscreteUnits : TopologicalSpace (DiscreteUnits Ω) := ⊥

/-! ### Profinite and local Galois groups -/

/-! ### Frobenius elements, places and inertia -/

end New

namespace New

variable (O : Type*) {Γ : Type*} {K Ω : outParam Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]
  {A : ValuationSubring Ω} {q : ℕ} {σ τ g : Γ}
  {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω']
  {φ : Γ' → Γ} {j : Ω →+* Ω'} {A' : ValuationSubring Ω'} {q' : ℕ}

/-! ### The calculus of Frobenius elements -/

variable (Ω)

/-- The `l`-adic cyclotomic character Γ → ℤ_l^× of a group Γ acting on the field Ω by ring
automorphisms. -/
def cyclotomicChar : Γ →* ℤ_[l]ˣ := (cyclotomicCharacter Ω l).comp (toRingAut Γ Ω)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

variable {Γ K Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω) [TopologicalSpace Γ]

variable (Ω)

/-- The cyclotomic character modulo `N`: the homomorphism `Γ →* (ZMod N)ˣ` giving the action of `Γ`
on the `N`-th roots of unity in `Ω`. -/
def cyclotomicCharMod (N : ℕ) [NeZero N] [HasEnoughRootsOfUnity Ω N] : Γ →* (ZMod N)ˣ :=
  (modularCyclotomicCharacter Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N)).comp
    (MulSemiringAction.toRingAut Γ Ω)

/-! ### Characters as homomorphisms -/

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
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCyclotomic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

variable {Γ Ω : Type*}
  [Group Γ]
  [Field Ω]
  [MulSemiringAction Γ Ω]
  {N q : ℕ}
  {σ g : Γ}
  {A : ValuationSubring Ω}
  (hN : A N = 1)
  {ζ : Ω}

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

/-- `g` acts on an `N`-th root of unity `ζ` as the power of `ζ` given by the character modulo
`N`. -/
lemma smul_eq_pow_cyclotomicCharMod (g : Γ) (hζ : ζ ^ N = 1) :
    g • ζ = ζ ^ (cyclotomicCharMod Ω N g : ZMod N).val :=
  modularCyclotomicCharacter.spec Ω _ (MulSemiringAction.toRingAut Γ Ω g) (mkOfPowEq ζ hζ).property

/-- If `g • ζ = ζ ^ a` for a primitive `N`-th root of unity `ζ`, then the character modulo `N`
takes the value `a` at `g`. -/
lemma cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ N) (hg : g • ζ = ζ ^ a) :
    (cyclotomicCharMod Ω N g).val = a := by
  -- both values are exponents below `N` that give `g • ζ`, and `ζ` is primitive
  apply val_injective N
  have h_pow : ζ ^ (cyclotomicCharMod Ω N g : ZMod N).val = ζ ^ (a : ZMod N).val := by
    rw [← smul_eq_pow_cyclotomicCharMod g hζ.pow_eq_one, hg, val_natCast,
      ← pow_eq_pow_mod a hζ.pow_eq_one]
  exact hζ.pow_inj (val_lt _) (val_lt _) h_pow

/-- Let `Ω` be algebraically closed of characteristic zero and `N ≠ 0`. The character modulo `N`
takes the value `a` at `g` if and only if `g • ζ = ζ ^ a` for every `N`-th root of unity `ζ`. -/
lemma cyclotomicCharMod_eq_iff :
    (cyclotomicCharMod Ω N g).val = a ↔ ∀ ζ : Ω, ζ ^ N = 1 → g • ζ = ζ ^ a := by
  refine ⟨fun h_val ζ hζ ↦ ?_, fun h_all ↦ ?_⟩
  · rw [smul_eq_pow_cyclotomicCharMod g hζ, h_val, val_natCast, ← pow_eq_pow_mod a hζ]
  · -- test on a primitive `N`-th root of unity
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := prim
    exact cyclotomicCharMod_eq_of_isPrimitiveRoot hζ (h_all ζ hζ.pow_eq_one)

/-- A residue modulo `N` is the cast of its natural representative. -/
lemma zmod_eq_natCast_val {g : ZMod N} : g = g.val := by simp

/-! ### The `l`-adic character -/

open _root_.IntermediateField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.IsCyclotomicExtension

/-! ### Roots of unity and the cyclotomic field -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.AbsIntegrallyClosed
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Absolutely integrally closed rings and their stability properties; Frobenius powers

* `New.Variety.frobPow`: the ring endomorphism `x ↦ x ^ p ^ f`, for a prime `p` with `p = 0` in
  the ring.
* `New.Variety.IsAbsIntegrallyClosed`: every monic polynomial of positive degree has a root (the
  ring need not be a domain).
* The property passes to subrings that are integrally closed in the ring
  (`New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn`), to quotients
  (`New.Variety.IsAbsIntegrallyClosed.of_surjective`) and to localisations
  (`New.Variety.IsAbsIntegrallyClosed.of_isLocalization`). For a field it means algebraically
  closed: algebraically closed fields have it by an instance, and
  `New.Variety.IsAbsIntegrallyClosed.isAlgClosed` gives the converse.
* `New.Variety.IsAbsIntegrallyClosed.exists_root_map_eq`,
  `New.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`: for `f : A →+* B` from an
  absolutely integrally closed ring into a domain, roots in `B` of monic polynomials over `A` lift
  to roots in `A`, so integral elements lie in the image.
-/

open _root_.Polynomial _root_.IsLocalization

namespace New.Variety

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

/-- An algebraically closed field is absolutely integrally closed. -/
instance instIsAbsIntegrallyClosedOfIsAlgClosed [IsAlgClosed K] : IsAbsIntegrallyClosed K where
  exists_root P _ h_deg := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 h_deg).ne'

namespace IsAbsIntegrallyClosed

/-- A field that is absolutely integrally closed is algebraically closed. -/
lemma isAlgClosed (hK : IsAbsIntegrallyClosed K) : IsAlgClosed K :=
  .of_exists_root K fun P hP h_irr ↦ hK.exists_root P hP h_irr.natDegree_pos

/-- If `A` is absolutely integrally closed and `f : B →+* A` is a ring map, then every monic
polynomial over `B` of positive degree has a root in `A` along `f`. -/
lemma exists_eval₂_eq_zero [hA : IsAbsIntegrallyClosed A] (f : B →+* A) {P : B[X]} (hP : Monic P)
    (h_deg : 0 < P.natDegree) : ∃ x : A, P.eval₂ f x = 0 := by
  nontriviality A
  simpa [eval_map] using hA.exists_root (P.map f) (hP.map f) (by rwa [hP.natDegree_map f])

variable (A) in
/-- If `A` is absolutely integrally closed and `B` is integrally closed in the `B`-algebra `A`
(in particular `B → A` is injective), then `B` is absolutely integrally closed. -/
lemma of_isIntegrallyClosedIn [hA : IsAbsIntegrallyClosed A] [Algebra B A]
    [h_closed : IsIntegrallyClosedIn B A] : IsAbsIntegrallyClosed B := by
  refine ⟨fun P hP h_deg ↦ ?_⟩
  obtain ⟨h_inj, h_range⟩ := isIntegrallyClosedIn_iff.1 h_closed
  obtain ⟨x, hx⟩ := hA.exists_eval₂_eq_zero (algebraMap B A) hP h_deg
  -- The root `x` is integral over `B`, so it comes from `B`; and `B → A` is injective.
  obtain ⟨b, rfl⟩ : ∃ b : B, algebraMap B A b = x := h_range ⟨P, hP, hx⟩
  exact ⟨b, h_inj (by simpa using hx)⟩

/-- Let `A` be absolutely integrally closed and `f : A →+* B` a ring map. A monic polynomial over
`B` of positive degree whose coefficients lie in the image of `f` has a root in `B`. -/
lemma exists_root_of_coeffs_subset_range [hA : IsAbsIntegrallyClosed A] {f : A →+* B} {P : B[X]}
    (h_coeffs : (P.coeffs : Set B) ⊆ Set.range f) (hP : P.Monic) (h_deg : 0 < P.natDegree) :
    ∃ x : B, P.IsRoot x := by
  -- `P` is the image of a monic `Q` of the same degree, and `f` maps a root of `Q` to one of `P`.
  obtain ⟨Q, rfl, hQ_deg, hQ⟩ :=
    lifts_and_natDegree_eq_and_monic ((lifts_iff_coeffs_subset_range P).2 h_coeffs) hP
  obtain ⟨x, hx⟩ := hA.exists_root Q hQ (by lia)
  exact ⟨f x, hx.map⟩

/-- In an absolutely integrally closed ring, every element has an `n`-th root for `n ≠ 0`. -/
lemma exists_pow_eq [hA : IsAbsIntegrallyClosed A] (n : ℕ) [hn : NeZero n] (a : A) :
    ∃ x : A, x ^ n = a := by
  nontriviality A
  simpa [sub_eq_zero] using
    hA.exists_root (X ^ n - C a) (monic_X_pow_sub_C a hn.ne) (by simpa using hn.pos)

/-- If `A` is absolutely integrally closed and `f : A →+* B` is a surjective ring map, then `B` is
absolutely integrally closed. -/
lemma of_surjective [hA : IsAbsIntegrallyClosed A] {f : A →+* B} (hf : Function.Surjective f) :
    IsAbsIntegrallyClosed B :=
  ⟨fun _ ↦ hA.exists_root_of_coeffs_subset_range fun b _ ↦ hf b⟩

/-- A localization `B` of an absolutely integrally closed ring `A` at a submonoid is absolutely
integrally closed. -/
lemma of_isLocalization [hA : IsAbsIntegrallyClosed A] (S : Submonoid A) [Algebra A B]
    [IsLocalization S B] : IsAbsIntegrallyClosed B := by
  -- Scaling the roots of `P` by a common denominator `d` of its coefficients gives a monic
  -- polynomial with coefficients from `A`; it has a root `x`, and `x / d` is a root of `P`.
  refine ⟨fun P hP h_deg ↦ ?_⟩
  let d : B := algebraMap A B (commonDenom S P.support P.coeff)
  have hd : IsUnit d := map_units B _
  have h_mem : P.scaleRoots d ∈ lifts (algebraMap A B) :=
    scaleRoots_commonDenom_mem_lifts S P ⟨1, by simp [hP.leadingCoeff]⟩
  obtain ⟨x, hx⟩ : ∃ x : B, (P.scaleRoots d).IsRoot x := hA.exists_root_of_coeffs_subset_range
    ((lifts_iff_coeffs_subset_range _).1 h_mem) ((monic_scaleRoots_iff d).2 hP) (by simpa)
  obtain ⟨y, rfl⟩ : d ∣ x := hd.dvd
  have h_eval : d ^ P.natDegree * P.eval y = 0 := by rwa [← scaleRoots_eval_mul]
  exact ⟨y, (hd.pow _).mul_right_eq_zero.1 h_eval⟩

/-! ### Maps to a domain -/

/-- Let `A` be absolutely integrally closed, `f : A →+* B` a ring map to a domain, and `P` a monic
polynomial over `A`. Every root `x` in `B` of the image of `P` is `f a` for some root `a` of `P`
in `A`. -/
lemma exists_root_map_eq [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    {P : A[X]} (hP : Monic P) (hx : P.eval₂ f x = 0) : ∃ a : A, P.IsRoot a ∧ f a = x := by
  -- Induction on the degree: split off a linear factor `X - C a`; as `B` is a domain, `x` is
  -- `f a` or a root of the image of the cofactor.
  induction h_deg : P.natDegree generalizing P with
  | zero => simp [hP.natDegree_eq_zero.1 h_deg] at hx
  | succ n ih =>
    have : Nontrivial A := f.domain_nontrivial
    obtain ⟨a, ha⟩ := hA.exists_root P hP (by lia)
    obtain ⟨Q, rfl⟩ : X - C a ∣ P := dvd_iff_isRoot.2 ha
    have hQ : Q.Monic := (monic_X_sub_C a).of_mul_monic_left hP
    rw [(monic_X_sub_C a).natDegree_mul hQ, natDegree_X_sub_C] at h_deg
    obtain rfl | hx_root : x = f a ∨ Q.eval₂ f x = 0 := by simpa [sub_eq_zero] using hx
    · exact ⟨a, ha, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := ih hQ hx_root (by lia)
      exact ⟨b, root_mul_left_of_isRoot _ hb, rfl⟩

/-- If `A` is absolutely integrally closed and `f : A →+* B` is a ring map to a domain, then every
element of `B` that is integral along `f` lies in the image of `f`. -/
lemma mem_range_of_isIntegralElem [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    (hx : f.IsIntegralElem x) : x ∈ f.range := by
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨a, -, rfl⟩ := hA.exists_root_map_eq hP hPx
  exact ⟨a, rfl⟩

end IsAbsIntegrallyClosed

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.AdicCompletion
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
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

variable {R : Type*} (N : Type*) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R}
  {p n : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [PadicField F p] {S : Type*} [CommRing S]

instance instIsFractionRingSubtypePadicComplexMemSubringValRingCp : IsFractionRing (valRingCp p) ℂ_[p] :=
  inferInstanceAs (IsFractionRing (NormedField.valuation (K := ℂ_[p])).integer ℂ_[p])

instance instIsIntegrallyClosedSubtypePadicComplexMemSubringValRingCp : IsIntegrallyClosed (valRingCp p) :=
  inferInstanceAs (IsIntegrallyClosed (NormedField.valuation (K := ℂ_[p])).integer)

/-! ### Divisibility by powers and adic completeness -/

/-- Let T map a commutative ring R to a commutative ring S with T(πa) = ϖT(a) for all a. Let ϖ be a
non-zero-divisor, and let ϖ ∣ T(a) imply π ∣ a for all a. Then ϖ^n ∣ T(x) implies π^n ∣ x. -/
lemma pow_dvd_of_map {ϖ : S} {T : R → S} (hT : ∀ a : R, T (π * a) = ϖ * T a)
    (hϖ : ϖ ∈ nonZeroDivisors S) (h_one : ∀ a : R, ϖ ∣ T a → π ∣ a) (h_pow : ϖ ^ n ∣ T x) :
    π ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    -- `x = π * b`, and `ϖ` cancels in `ϖ ^ (n + 1) ∣ T x = ϖ * T b`
    obtain ⟨b, rfl⟩ : π ∣ x := h_one x ((dvd_pow_self ϖ n.succ_ne_zero).trans h_pow)
    rw [hT, pow_succ', dvd_cancel_left_mem_nonZeroDivisors hϖ] at h_pow
    simpa [pow_succ'] using mul_dvd_mul_left π (ih h_pow)

/-- In a ring that is complete for `(π)`, an element congruent to a unit modulo `π` is a unit. -/
lemma isUnit_of_dvd_sub [IsAdicComplete (span {π}) R] (hy : IsUnit y) (h_dvd : π ∣ x - y) :
    IsUnit x := by
  -- `x - y` lies in the Jacobson radical, so `(x - y) * y⁻¹ + 1 = x * y⁻¹` is a unit
  have h_jac : x - y ∈ jacobson ⊥ :=
    IsAdicComplete.le_jacobson_bot (span {π}) (mem_span_singleton.2 h_dvd)
  simpa [sub_mul] using mem_jacobson_bot.1 h_jac ↑hy.unit⁻¹

omit [Fact p.Prime] in
/-- An `S`-algebra that is `p`-adically complete as a ring is `p`-adically complete as an
`S`-module. -/
lemma isAdicComplete_over_base [Algebra S R] (h_complete : IsAdicComplete (span {(p : R)}) R) :
    IsAdicComplete (span {(p : S)}) R :=
  (IsAdicComplete.map_algebraMap_iff (S := R) (span {(p : S)}) R).1
    (by simpa [map_span] using h_complete)

/-- Let R be a commutative ring with elements x and y. Write `shiftDiff R π` for the operator
(a_j) ↦ (a_j − π a_{j+1}) on sequences in R. If it is surjective for π = x and for π = y, then R
is precomplete for the ideal (x, y): every (x, y)-adic Cauchy sequence has a limit. -/
lemma isPrecomplete_of_shiftDiff_surjective (hx : (shiftDiff R x).Surjective)
    (hy : (shiftDiff R y).Surjective) : IsPrecomplete (span {x, y}) R := by
  -- For a Cauchy sequence `f`, write `f (2n) - f (2n+2) = u n * x ^ n + v n * y ^ n` and solve
  -- `shiftDiff x U = u`, `shiftDiff y V = v`. Then `f (2n) - U n * x ^ n - V n * y ^ n` does not
  -- depend on `n`, and this constant is the limit.
  refine ⟨fun f hf ↦ ?_⟩
  simp only [SModEq.sub_mem, smul_eq_mul, mul_top] at hf ⊢
  -- `(x, y) ^ (n + n)` is contained in `(x ^ n, y ^ n)`
  have h_step (n : ℕ) : ∃ u v : R, u * x ^ n + v * y ^ n = f (n + n) - f (n + n + 2) := by
    have h_mem : f (n + n) - f (n + n + 2) ∈ (span {x} ⊔ span {y}) ^ (n + n) := by
      simp [← span_insert, hf]
    simpa [span_singleton_pow, ← span_insert, mem_span_pair] using sup_pow_add_le_pow_sup_pow h_mem
  choose u v huv using h_step
  obtain ⟨U, hU⟩ : ∃ U : ℕ → R, shiftDiff R x U = u := hx u
  obtain ⟨V, hV⟩ : ∃ V : ℕ → R, shiftDiff R y V = v := hy v
  have h_const (n : ℕ) : f 0 - U 0 - V 0 = f (n + n) - U n * x ^ n - V n * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      -- the sums telescope: `u n * x ^ n = U n * x ^ n - U (n + 1) * x ^ (n + 1)`, and likewise
      -- for `y`
      have hu : u n = U n - x * U (n + 1) := by simp [← hU, shiftDiff_apply]
      have hv : v n = V n - y * V (n + 1) := by simp [← hV, shiftDiff_apply]
      grind
  refine ⟨f 0 - U 0 - V 0, fun n ↦ ?_⟩
  rw [show f n - (f 0 - U 0 - V 0) = f n - f (n + n) + U n * x ^ n + V n * y ^ n by grind]
  have h_mem {a b : R} (ha : a ∈ ({x, y} : Set R)) : b * a ^ n ∈ span {x, y} ^ n :=
    mul_mem_left _ _ (pow_mem_pow (subset_span ha) n)
  exact add_mem (add_mem (hf (by simp)) (h_mem (by simp))) (h_mem (by simp))

end New

/-! ## Ring maps to a p-adically separated ring that agree on a dense set -/

namespace New

/-!
## Maps of adic completions and monoid actions by ring endomorphisms

* `New.PrincipalCompletion R π`: the `π`-adic completion of a ring `R`.
* `New.Adic.pow_dvd_iff_evalₐ_eq_zero`, `New.Adic.exists_approx`, `New.Adic.pow_dvd_iff`,
  `New.Adic.eq_zero_of_forall_pow_dvd`: the `π`-adic completion of `R` in terms of divisibility by
  powers of `π`.
* `New.actionOfHoms`, `New.extendAction`, `New.locAction`, `New.wittAction`: an action of a monoid
  `M` by ring endomorphisms, from a multiplicative family, and its extension along a ring map, to a
  localisation and to Witt vectors.
-/

section RingActions

open _root_.GRHReadable.Ideal _root_.Ideal _root_.MulSemiringAction _root_.AdicCompletion _root_.IsLocalization _root_.Algebra _root_.Ideal.Algebra _root_.algebraMap

variable (M : Type*) {R : Type*} {S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R]
  [CommRing S] {I : Ideal R} {J : Ideal S} (f : R →+* S) {π : R}

/-- For a ring homomorphism f: R → S carrying the ideal I into J, the induced ring homomorphism
from the I-adic completion of R to the J-adic completion of S. -/
@[irreducible]
def adicMap (h : I ≤ comap f J) : AdicCompletion I R →+* AdicCompletion J S :=
  -- the component in `S / J ^ n` is the image of the component in `R / I ^ n`
  liftRingHom J (fun n ↦ (quotientMap (J ^ n) f (by grw [← le_comap_pow, ← h])).comp (evalₐ I n))
    fun {m n} hmn ↦ by
      -- these components are compatible because those of `x` are
      ext x
      obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
      have h_sub : a n - a m ∈ I ^ m := by simpa using SModEq.sub_mem.1 (a.2 hmn).symm
      simpa [Quotient.factorPow, Ideal.Quotient.eq] using
        le_comap_pow f m (pow_right_mono h m h_sub)

/-- For a ring map `f : R → S` carrying the ideal `I` into `J`, the component of `adicMap f h x` in
`S / J ^ n` is the image of the component of `x` in `R / I ^ n`. -/
@[simp]
lemma evalₐ_adicMap (h : I ≤ comap f J) (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (adicMap f h x) = quotientMap (J ^ n) f (by grw [h, le_comap_pow]) (evalₐ I n x) := by
  rw [adicMap]
  generalize_proofs
  exact evalₐ_liftRingHom _ _ (by assumption) n x

/-- For a ring map `f : R → S` carrying `I` into `J`, the induced map `adicMap f h` of adic
completions sends the image of `x : R` to the image of `f x`. -/
@[simp]
lemma adicMap_algebraMap (h : I ≤ comap f J) (x : R) :
    adicMap f h (x : AdicCompletion I R) = (f x : AdicCompletion J S) :=
  ext_evalₐ (by simp)

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A R]
  (i : R →+* B) (f : M → B →+* B) (m : M)

/-! ### Actions of a monoid by ring endomorphisms -/

@[simp]
lemma smul_natCast' (n : ℕ) : m • (n : R) = n := smul_algebraMap m n

/-- The M-action on B given by endomorphisms f(m) compatible with the action on R along i: R →
B, when endomorphisms of B are determined on the image of i. -/
abbrev extendAction (hf : ∀ (m : M) (a : R), f m (i a) = i (m • a))
    (h_ext : ∀ {F G : B →+* B}, (∀ a : R, F (i a) = G (i a)) → F = G) :
    MulSemiringAction M B :=
  actionOfHoms M f (h_ext (by simp [hf])) fun a b ↦ h_ext (by simp [hf, mul_smul])

/-- The action of M on the localisation B of R away from x extending the action on R, given that
each m sends x to an element invertible in B. -/
abbrev locAction (x : R) [Algebra R B] [Away x B]
    (h_unit : ∀ m : M, IsUnit ((algebraMap R B).comp (toRingHom M R m) x)) :
    MulSemiringAction M B :=
  extendAction M (algebraMap R B) (fun m ↦ Away.lift x (h_unit m)) (by simp) fun h_eq ↦
    ringHom_ext (Submonoid.powers x) (RingHom.ext h_eq)

variable {M} [SMul M A]

/-- In a tower `A → B → R` with actions of `M`, if the actions on `A` and `B` are compatible and
the map `B → R` is equivariant, then the actions on `A` and `R` are compatible. -/
lemma smulDistribClass_of_tower [Algebra A B] [Algebra B R] [IsScalarTower A B R]
    [MulSemiringAction M B] [SMulDistribClass M A B]
    (h_equiv : ∀ {m : M} (b : B), m • (b : R) = ↑(m • b)) :
    SMulDistribClass M A R where
  smul_distrib_smul m a r := by
    simp [smul_def, IsScalarTower.algebraMap_apply A B R, h_equiv]

namespace Adic

variable (x : PrincipalCompletion R π)

/-! ### The completion at a principal ideal -/

/-- For an element `π` of a commutative ring `R`, an element `x` of the `π`-adic completion
(`PrincipalCompletion R π`, that is `AdicCompletion (span {π}) R`) is divisible by the image of
`π ^ n` if and only if its image in `R / π ^ n` is zero. -/
@[local simp]
lemma pow_dvd_iff_evalₐ_eq_zero (n : ℕ) :
    (π : AdicCompletion (span {π}) R) ^ n ∣ x ↔ evalₐ (span {π}) n x = 0 := by
  -- Mathlib: for a finitely generated ideal `I`, the kernel of the `n`-th component is `I ^ n • ⊤`.
  have h_ker : span {π} ^ n • (⊤ : Submodule R (AdicCompletion (span {π}) R)) =
      LinearMap.ker (eval (span {π}) R n) := pow_smul_top_eq_ker_eval ⟨{π}, by simp⟩
  simpa [evalₐ, -quotientEquivAlgOfEq_coe_eq_factorₐ, span_singleton_pow, map_span,
    mem_span_singleton] using! SetLike.ext_iff.1 h_ker x

/-- Every element of the `π`-adic completion is congruent modulo `π ^ n` to an element of `R`. -/
lemma exists_approx (n : ℕ) : ∃ y : R, (π : AdicCompletion (span {π}) R) ^ n ∣ x - y :=
  ⟨(evalₐ (span {π}) n x).out, by simp⟩

variable {x} {X : Type*} [AddCommGroup X] [Module R X]

/-- For elements `π` and `y` of a commutative ring `R`, the image of `y` in the `π`-adic completion
`PrincipalCompletion R π` is divisible by the image of `π ^ n` if and only if `π ^ n ∣ y` in
`R`. -/
lemma pow_dvd_iff {n : ℕ} {y : R} :
    (π : PrincipalCompletion R π) ^ n ∣ (y : PrincipalCompletion R π) ↔ π ^ n ∣ y := by
  simp [Quotient.eq_zero_iff_mem, span_singleton_pow, mem_span_singleton]

lemma eq_zero_of_forall_pow_dvd (h_dvd : ∀ n : ℕ, (π : AdicCompletion (span {π}) R) ^ n ∣ x) :
    x = 0 :=
  ext_evalₐ fun n ↦ by simpa using (pow_dvd_iff_evalₐ_eq_zero x n).1 (h_dvd n)

lemma isAdicComplete :
    IsAdicComplete (span {(π : PrincipalCompletion R π)}) (PrincipalCompletion R π) := by
  simpa [map_span] using isAdicComplete_self (span {π}) ⟨{π}, by simp⟩

/-- Let `X` be a module over a commutative ring `R`. If a natural number `n` acts injectively on
`X`, then it acts injectively on the `n`-adic completion of `X`. -/
lemma isSMulRegular_completion {n : ℕ} (h_reg : IsSMulRegular X n) :
    IsSMulRegular (AdicCompletion (span {(n : R)}) X) n := by
  -- Multiplication by `n` is an isomorphism `e` of `X` onto `n X`. On completions it becomes
  -- the isomorphism induced by `e` followed by the injection of the completion of `n X`.
  let J : Ideal R := span {(n : R)}
  have h_range : LinearMap.range (n : Module.End R X) = J ^ 1 • ⊤ := by
    ext
    simp [J, Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def,
      Nat.cast_smul_eq_nsmul]
  let e : X ≃ₗ[R] ↥(J ^ 1 • (⊤ : Submodule R X)) :=
    .ofInjective (n : Module.End R X) h_reg ≪≫ₗ .ofEq _ _ h_range
  -- both sides are determined by their effect on Cauchy sequences, where they agree termwise
  have h_comp : ofPowSMul J X 1 ∘ congr J e = fun x ↦ n • x := map_ext _ fun _ ↦ rfl
  rw [IsSMulRegular, ← h_comp]
  exact (ofPowSMul_injective _ 1).comp (congr _ e).injective

end Adic

end RingActions

/-!
## Extension by adic continuity and topological bases over a (p, z)-adic ring

The basis of `New.Lift.exists_adicBasis` lifts a basis of `M / I M`. By
`New.comap_span_pow_smul_le`, used twice, a combination that lies in `(p ^ n, z ^ n) M` has its
coefficients in `(p ^ n, z ^ n)`. This gives continuity.
-/

end New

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

namespace New

open _root_.IsHausdorff _root_.AdicCompletion _root_.Submodule

variable {R R' N M : Type*} [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R' M] {π : R} {π' : R'}

/-- On a `π`-adically separated module, `(x_j) ↦ (x_j - π • x_{j+1})` is injective. -/
instance instFactInjectiveForallNatShiftDiffOfIsHausdorffSpanSingletonSet [IsHausdorff (Ideal.span {π}) N] : Fact (shiftDiff N π).Injective := by
  -- Iterating `step` puts `x m - y m` in `π ^ k N` for every `k`, and `N` is Hausdorff.
  refine ⟨fun x y h ↦ IsHausdorff.funext (.span {π}) fun k m ↦ (Submodule.Quotient.eq _).mpr ?_⟩
  have step (j : ℕ) : x j - y j = π • (x (j + 1) - y (j + 1)) := by
    simpa [shiftDiff, smul_sub, sub_eq_sub_iff_sub_eq_sub] using congrFun h j
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [step m, pow_succ', mul_smul]
    exact smul_mem_smul (mem_span_singleton_self π) (ih (m + 1))

/-- On a `π`-adically complete module, `(x_j) ↦ (x_j - π • x_{j+1})` is surjective. -/
instance instFactSurjectiveForallNatShiftDiffOfIsAdicCompleteSpanSingletonSet [IsAdicComplete (Ideal.span {π}) N] : Fact (shiftDiff N π).Surjective := by
  refine ⟨fun y ↦ ?_⟩
  -- `shiftDiff N π` is the linear map `f`, which is the identity modulo `π`; so `f` is onto after
  -- `π`-adic completion.
  let f : (ℕ → N) →ₗ[R] ℕ → N := 1 - π • .funLeft R N .succ
  have hf : Function.Surjective (AdicCompletion.map (Ideal.span {π}) f) :=
    map_surjective_of_mkQ_comp_surjective <|
      Quot.ind fun z ↦ ⟨z, SModEq.sub_mem.mpr (by simp [f, smul_mem_smul])⟩
  obtain ⟨w, hw⟩ := hf (of (Ideal.span {π}) (ℕ → N) y)
  -- `N` is complete, so each coordinate of the preimage `w` comes from an element of `N`.
  refine ⟨fun j ↦ (ofLinearEquiv (.span {π}) N).symm (pi _ _ w j), funext fun j ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective _ _ w
  apply of_injective (.span {π})
  -- This is the `j`-th coordinate of `hw`, read in the completion of `N`.
  -- `using!`: `pi` and `mk` are computed on representatives by definition
  simpa [shiftDiff, f] using! congrArg (fun z ↦ pi (Ideal.span {π}) (fun _ : ℕ ↦ N) z j) hw

/-- Successive approximation: let `New.shiftDiff`, the operator `(x_j) ↦ (x_j - π • x_{j+1})` on
sequences, be surjective for `π` on `N` and injective for `π'` on `M`. Let `f : N → M` be additive
with `f (π • n) = π' • f n`. If every `g x` has the form `f n + π' • g y`, then every `g x` lies in
the range of `f`. -/
lemma mem_range_of_approx [s : Fact (shiftDiff N π).Surjective]
    [i : Fact (shiftDiff M π').Injective] (f : N →+ M) (hf : ∀ n : N, f (π • n) = π' • f n)
    {X : Type*} (g : X → M) (h : ∀ x : X, ∃ (n : N) (y : X), g x = f n + π' • g y) (x : X) :
    ∃ n : N, f n = g x := by
  -- Iterating `h` along `x, y x, y (y x), …` gives terms `n (y^[j] x)`; surjectivity of
  -- `shiftDiff N π` sums them to a sequence `u`, and injectivity of `shiftDiff M π'` identifies
  -- `f (u j)` with `g (y^[j] x)`.
  choose n y hstep using h
  obtain ⟨u, hu⟩ : ∃ u : ℕ → N, shiftDiff N π u = fun j ↦ n (y^[j] x) := s.out _
  have key : shiftDiff M π' (f ∘ u) = shiftDiff M π' fun j ↦ g (y^[j] x) := by
    ext j
    calc
      shiftDiff M π' (f ∘ u) j = f (u j - π • u (j + 1)) := by simp [shiftDiff, hf]
      _ = f (n (y^[j] x)) := congrArg f (congrFun hu j)
      _ = g (y^[j] x) - π' • g (y^[j + 1] x) := by
        simp [Function.iterate_succ_apply', hstep (y^[j] x)]
  exact ⟨u 0, by simpa using congrFun (i.out key) 0⟩

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.ImaginaryQuadraticField
attribute [-instance] _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast'
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The imaginary quadratic field ℚ(√−d): characters, Frobenius and splitting of primes

This file studies the imaginary quadratic field `K = ℚ(√-d)` (`New.QuadField`) for `d ≡ 3 mod 4`,
realised inside `ℂ`, and the Dirichlet characters attached to it. Throughout, `New.chiK d p` is the
Legendre symbol `(p / d)` of `p` modulo the prime `d`, and `New.QuadField.betaK d` is the algebraic
integer `(1 + √-d) / 2`. A finite place of `K` (`New.FinPlace`) is a nonzero prime of its ring of
integers. Below, `w` is a finite place that contains the rational prime `p`, and `w.q` is its
absolute norm. For a prime `d ≡ 7 mod 8` the file determines the ring of integers and the different
of `K`. For `d ≡ 3 mod 4` it shows how a rational prime `p` decomposes in `K`. It also proves two
consequences of lifting the exponent at `2` for integers, which do not involve `K`.

## Main definitions and results

* `New.chiK`, `New.quadTwist`: the Legendre symbol `(·/d)` as an integer-valued character, and its
  product with a complex character `χ` modulo `N`, a character modulo `N * d`.
* `New.QuadField`: the field. For `d ≡ 3` modulo `4` it is a quadratic CM field
  (the degree is `New.QuadField.finrank_eq_two`). For a prime `d ≡ 3` modulo `4` it embeds in any
  field of characteristic zero with a primitive `d`-th root of unity
  (`New.QuadField.embOfPrimitiveRoot`).
* `New.QuadField.different_eq_span_and_adjoin_betaK`: for a prime `d ≡ 7` modulo `8`, the integers
  of `K` are `ℤ[(1 + √-d) / 2]` and the different is `(√-d)`.
* `New.FinPlace.q_eq_pow_inertiaDeg`, `New.FinPlace.inertiaDeg_dvd_iff_forall_pow_eq`: the norm of
  `w` is `p ^ f` with `f` the residue degree, and `f` is the order of Frobenius;
  `New.FinPlace.exists_q_eq_pow` states both together.
* `New.QuadField.q_eq_iff_chiK_ne_neg_one`: for `d` a prime `≡ 7 mod 8`
  (`New.PrimeSevenModEight`), `w` has degree one iff the Legendre symbol `(p / d)` is not `-1`.
* `New.QuadField.span_eq_or_exists_span_eq_mul`: `p` is inert in `K`, or it is the product of two
  places of degree one; `New.QuadField.prime_inert_or_eq_mul` also lists the places above `p`.
-/

noncomputable section

/-!
## The field ℚ(√−d), its quadratic character and its ring of integers

`star` on `K` and on its integers is complex conjugation.
-/

section QuadField

open _root_.NumberField _root_.Complex _root_.Polynomial _root_.NumberField.InfinitePlace _root_.Module _root_.IntermediateField _root_.GRHReadable.AddChar _root_.AddChar

namespace New

variable (d : ℕ)

/-! ### The field `K = ℚ(√-d)` -/

namespace QuadField

variable [h : Fact (d % 4 = 3)]

open _root_.Subalgebra _root_.Int _root_.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ZMod

instance instIsCMFieldSubtypeComplexMemIntermediateFieldRat : IsCMField (QuadField d) := .ofCMExtension ℚ _

attribute [local simp] _root_.GRHReadable.New.QuadField.sqrtNegD_sq
@[simp]
lemma coe_star_eq_conj (y : QuadField d) : ((star y : QuadField d) : ℂ) = starRingEnd ℂ (y : ℂ) :=
  map_star_complex (QuadField d).val y

@[simp]
lemma star_sqrtNegD : star (sqrtNegD d) = -sqrtNegD d := by
  ext
  simp

/-! ### The ring of integers of `K` -/

/-- For d ≡ 3 mod 4, the algebraic integer (1 + √−d)/2 of K = ℚ(√−d). -/
def betaK : 𝓞 (QuadField d) where
  val := (1 + sqrtNegD d) / 2
  -- a root of the monic integral polynomial `X ^ 2 - X + (d + 1) / 4`, as `sqrtNegD d ^ 2 = -d`
  property := by
    refine ⟨X ^ 2 - X + ((d + 1) / 4).cast, by monicity!, ?_⟩
    simp
    grind [sqrtNegD_sq]

@[simp]
lemma coe_betaK : (betaK d : QuadField d) = (1 + sqrtNegD d) / 2 := rfl

@[simp]
lemma star_betaK : star (betaK d) = 1 - betaK d := by
  suffices (1 + -sqrtNegD d) / 2 = 1 - (1 + sqrtNegD d) / 2 by simpa [RingOfIntegers.ext_iff]
  ring

end QuadField

end New

end QuadField

/-! ## Residue degrees, Frobenius, and 2-adic lifting the exponent -/

/-! ## Decomposition of rational primes in K -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.AxTheorem
attribute [-instance] _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.Period.epsPow_one _root_.GRHReadable.New.Period.frobEnd_algebraMap _root_.GRHReadable.New.Period.frobEnd_tau _root_.GRHReadable.New.Period.frobEnd_teichmuller _root_.GRHReadable.New.Period.not_p_dvd_xi _root_.GRHReadable.New.Period.smul_frobEnd _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tilting, Fontaine's θ, the ring O_C and Ax's theorem on Galois invariants in ℂ_p

This file studies the absolute Galois group `New.Gp` of `ℚ_p`, its action on `ℂ_p`, and its
invariants. For `p`-adically complete rings in which `p` is not a unit, the untilt and Fontaine's
`θ` are natural, and they are onto if the ring is also absolutely integrally closed. Ax's theorem
then describes the elements of `ℂ_p` fixed by a subgroup `J` of `New.Gp` as limits of algebraic
elements fixed by `J`.

## Main definitions and results

* Tilting for a ring `R` in which `p` is not a unit. `New.Variety.tiltMap` makes Mathlib's
  `PreTilt R p` functorial. For `p`-adically complete `R`, the untilt `x ↦ x^♯` and Fontaine's `θ`
  are natural in `R` (`New.Variety.untilt_tiltMap`, `New.Variety.fontaineTheta_map_tiltMap`). Both
  are onto if `R` is absolutely integrally closed
  (`New.Variety.fontaineTheta_surjective_of_isAbsIntegrallyClosed`). The tilt of a `p`-adically
  complete valuation ring is a valuation ring.
* The Galois group `New.Gp` of `ℚ̄_p / ℚ_p` and its cyclotomic character `New.cyclotomicGp`.
* The continuous isometric action of `New.Gp` on `ℂ_p` (`New.completionAction`), which restricts
  to an action by ring automorphisms on the ring of integers `New.OC`.
* `O_C` is `p`-adically complete and absolutely integrally closed, with `O_C[1/p] = ℂ_p`.
* `New.Period.ax_mem_closure_fixedField`: Ax's theorem; an element fixed by a subgroup `J` is a
  limit of algebraic elements fixed by `J`.
* `New.Period.exists_algebraic_of_fixed_near_one`: an element fixed by a neighbourhood of `1` is
  algebraic.

Notions from other files:
* `New.cyclotomicChar`: the ℓ-adic cyclotomic character Γ → ℤ_ℓ^× of a group Γ that acts on a
  field Ω by ring automorphisms; `New.cyclotomicGp` is the case Γ = `New.Gp p`, Ω = ℚ̄_p, ℓ = p.

## Relation to the literature

Known; see `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.TateSen` for sources.
-/

noncomputable section

/-! ## Functorial tilting, Fontaine's θ and the Galois action on ℂ_p -/

section CpIntegers

open _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.Metric _root_.Perfection _root_.PadicComplex _root_.RingHom _root_.Valuation _root_.Valued _root_.ValuationRing

namespace New.Variety

variable {p : ℕ} [Fact p.Prime]
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Fact ¬IsUnit (p : R)]
  [Fact ¬IsUnit (p : R')] [Fact ¬IsUnit (p : R'')]
  (f : R →+* R') (g : R' →+* R'') (x : PreTilt R p)

/-! ### Functoriality of the tilt and of `θ` -/

variable [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : R')}) R']

/-- Let R be a p-adically complete ring in which p is not a unit. If R is absolutely integrally
closed (every monic polynomial of positive degree over R has a root in R), then every element of R
is the untilt x^♯ of an element x of the tilt. -/
lemma untilt_surjective_of_isAbsIntegrallyClosed [h : IsAbsIntegrallyClosed R] :
    (PreTilt.untilt : PreTilt R p → R).Surjective := by
  -- choose successive `p`-th roots of `r`; the untilt of this sequence is its first term `r`
  intro r
  let pthRoot : R → R := Function.surjInv (h.exists_pow_eq p)
  have h_roots (n : ℕ) : pthRoot^[n + 1] r ^ p = pthRoot^[n] r := by
    rw [Function.iterate_succ_apply', Function.surjInv_eq (h.exists_pow_eq p)]
  let seq : Perfection R p := ⟨fun n ↦ pthRoot^[n] r, h_roots⟩
  exact ⟨quotientMulEquiv p (span {(p : R)}) seq, teichmuller₀_mapMonoidHom_idealQuotientMk⟩

/-- Let R be a p-adically complete ring in which p is not a unit. If R is absolutely integrally
closed, then Fontaine's `θ : W(tilt R) → R` is onto. -/
lemma fontaineTheta_surjective_of_isAbsIntegrallyClosed [IsAbsIntegrallyClosed R] :
    (⇑(fontaineTheta R p)).Surjective := by
  -- every `r ∈ R` is an untilt `y^♯`, and `θ` maps the Teichmüller lift `[y]` to `y^♯`
  intro r
  obtain ⟨y, rfl⟩ := untilt_surjective_of_isAbsIntegrallyClosed (p := p) r
  exact ⟨teichmuller p y, fontaineTheta_teichmuller y⟩

end New.Variety namespace New

/-! ### The Galois group of `ℚ_p` and its action on `ℂ_p` -/

variable {p : ℕ} [Fact p.Prime] (g : Gp p)

open _root_.UniformSpace.Completion _root_.GRHReadable.New.Variety _root_.IsLocalization

instance instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) :=
  ⟨fun a ↦ uniformContinuous_const_smul a.val⟩

variable {p : ℕ} [ThePrime p] (g : Gp p) (x : OC)

/-- The p-adic cyclotomic character of the absolute Galois group of Q_p, obtained from its
action on the algebraic closure of Q_p. -/
abbrev cyclotomicGp : Gp p →* ℤ_[p]ˣ := cyclotomicChar (Γ := Gp p) (PadicAlgCl p) p

/-- In `O_C`, a nonzero element `t` divides some power of any non-unit `s`. -/
lemma OC.exists_dvd_pow {s t : OC} (hs_nonunit : ¬IsUnit s) (ht_ne_zero : t ≠ 0) :
    ∃ n : ℕ, t ∣ s ^ n := by
  -- `‖s‖ < 1` and `0 < ‖t‖`, so `‖s‖ ^ n < ‖t‖` for some `n`
  have hs_lt : ‖s.val‖ < 1 := by
    simpa [isUnit_iff_dvd_one, valRingCp.dvd_iff_norm_le] using hs_nonunit
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖s.val‖ ^ n < ‖t.val‖ :=
    exists_pow_lt_of_lt_one (by simpa using ht_ne_zero) hs_lt
  exact ⟨n, by simpa [valRingCp.dvd_iff_norm_le] using hn.le⟩

/-- `ℂ_p` is the localization `O_C[1/p]`. -/
instance instAwayOCCastPadicComplex : Away (p : OC) ℂ_[p] := by
  -- if `‖z‖ < p ^ n` then `z * p ^ n` has norm at most `1`, because `‖p‖ = p⁻¹`
  have hp_one_lt : 1 < (p : ℝ) := by simp [Fact.out]
  refine .mk _ (by simp [NeZero.ne])
    (fun z ↦ (pow_unbounded_of_one_lt ‖z‖ hp_one_lt).imp fun n hz_lt ↦ ?_) (by simp)
  have h_norm_le : ‖z‖ * ((p : ℝ) ^ n)⁻¹ ≤ 1 := (div_le_one (by positivity)).mpr hz_lt.le
  simpa [norm_p_eq_inv] using h_norm_le

/-- `O_C` is absolutely integrally closed: every monic polynomial of positive degree over `O_C`
has a root in `O_C`. -/
instance instIsAbsIntegrallyClosedOC : IsAbsIntegrallyClosed OC := .of_isIntegrallyClosedIn ℂ_[p]

end New

end CpIntegers

/-!
## Ax's theorem on invariants of subgroups of the Galois group

For Ax's theorem one halves a bound on the number of points of a `J`-stable set at each step,
replacing the set by the roots of `∑ t, (X - t) ^ 2 ^ k`, where `t` runs over some of its points.
The losses in distance multiply to at most a factor `16`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.Ainf
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.OFlat end GRHReadable.New.Period.OFlat
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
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

/-- Let `g` be a monic polynomial of degree `d` over `O_C / p`, and let `w`, `b` be in `O^♭`. Then
some `a` in `O^♭` is near `w`, in that `g (w.coeff n)` divides `(w - a).coeff n ^ d`, and either
the `n`-th coordinate of `a` is a root of `g`, or `d = 0` and `a = b`. -/
lemma OFlat.exists_coeff_root_near (n : ℕ) (w : OFlat) {d : ℕ} (b : OFlat) {g : (ModP OC p)[X]}
    (hg : IsMonicOfDegree g d) :
    ∃ a : OFlat, ((d = 0 ∧ a = b) ∨ g.IsRoot (a.coeff n)) ∧
      g.eval (w.coeff n) ∣ (w - a).coeff n ^ d := by
  induction d generalizing b g with
  | zero =>
    -- a monic polynomial of degree `0` is `1`; take `a = b`
    obtain rfl : g = 1 := by simpa using hg
    exact ⟨b, .inl ⟨rfl, rfl⟩, by simp⟩
  | succ d ih =>
    obtain ⟨h_deg, h_monic⟩ := hg
    -- Split off a root: monic polynomials of positive degree over `O_C / p` have roots, so its
    -- Frobenius is onto and every element is the `n`-th coordinate of some `b`.
    have h_aic : IsAbsIntegrallyClosed (OC ⧸ Ideal.span {(p : OC)}) := .of_surjective mk_surjective
    obtain ⟨r, hr⟩ := h_aic.exists_root g h_monic (by omega)
    obtain ⟨b, rfl⟩ : ∃ b : OFlat, b.coeff n = r := coeff_surjective (h_aic.exists_pow_eq p) n r
    obtain ⟨q, rfl⟩ : X - C (b.coeff n) ∣ g := dvd_iff_isRoot.mpr hr
    -- By induction `q` has a root `a` near `w` (or `d = 0` and `a = b`).
    obtain ⟨a, ha, h_dvd⟩ :=
      ih b ((isMonicOfDegree_X_sub_one _).of_mul_left ⟨by omega, h_monic⟩)
    have h_eval :
        ((X - C (b.coeff n)) * q).eval (w.coeff n) ∣ (w - b).coeff n * (w - a).coeff n ^ d := by
      simpa [← map_sub] using mul_dvd_mul_left _ h_dvd
    -- Both `b` and `a` give roots of `(X - b) * q`.
    have h_root_a : ((X - C (b.coeff n)) * q).IsRoot (a.coeff n) := by
      obtain ⟨-, rfl⟩ | h_root := ha
      · simp
      · simp [h_root.eq_zero]
    -- As `OFlat` is a valuation ring, keep whichever of `a`, `b` is nearer to `w`.
    obtain h_near | h_near : w - a ∣ w - b ∨ w - b ∣ w - a := dvd_total (w - a) (w - b)
    · exact ⟨b, .inr (by simp), by grw [h_eval, h_near, pow_succ']⟩
    · exact ⟨a, .inr h_root_a, by grw [h_eval, h_near, pow_succ']⟩

/-- The sequence `s` with `s 0 = 0` and `s (m + 1) = a m (s m)`, for a family of maps `a m` of
`O^♭`. -/
def OFlat.iterateSeq (a : ℕ → OFlat → OFlat) : ℕ → OFlat
  | 0 => 0
  | m + 1 => a m (OFlat.iterateSeq a m)

lemma OFlat.coeff_add_pow_pow (x : OFlat) (m n : ℕ) :
    x.coeff (m + n) ^ p ^ n = x.coeff m := coeffMonoidHom_pow_p_pow' x m n

/-- For a polynomial `f` over `O^♭`, the `n`-th coordinate of `f (x)` depends only on the `n`-th
coordinate of `x`. -/
lemma OFlat.coeff_eval_eq_of_coeff_eq {f : OFlat[X]} {x y : OFlat} {n : ℕ}
    (h_coeff : x.coeff n = y.coeff n) : (f.eval x).coeff n = (f.eval y).coeff n := by
  rw [← eval₂_hom, h_coeff, eval₂_hom]

/-- The tilt O^♭ is absolutely integrally closed: every monic polynomial of positive degree over
it has a root. The root is built coordinate by coordinate from roots modulo `p`. -/
lemma OFlat.isAbsIntegrallyClosed : IsAbsIntegrallyClosed OFlat := by
  refine ⟨fun f hf h_deg ↦ ?_⟩
  -- Choose `s (m + 1)` near `s m` such that `f (s (m + 1))` has `m`-th coordinate `0`. The root has
  -- as its `n`-th coordinate that of `s (n + d + 1)`, where `d` is the degree of `f`.
  set d : ℕ := f.natDegree
  have key (n : ℕ) (w : OFlat) :
      ∃ a : OFlat, (f.eval a).coeff n = 0 ∧ (f.eval w).coeff n ∣ (w - a).coeff n ^ d := by
    simpa [hf.natDegree_map, d, h_deg.ne'] using
      exists_coeff_root_near n w 0 ⟨rfl, hf.map (coeff n)⟩
  choose a h_root h_near using key
  let s : ℕ → OFlat := OFlat.iterateSeq a
  have h_s_succ (m : ℕ) : s (m + 1) = a m (s m) := rfl
  have h_root_s (m : ℕ) : (f.eval (s (m + 1))).coeff m = 0 := by rw [h_s_succ, h_root]
  have h_near_s (m : ℕ) : (f.eval (s m)).coeff m ∣ (s m - s (m + 1)).coeff m ^ d := by
    rw [h_s_succ]
    exact h_near m (s m)
  -- with `m = n + d`, the `(m + 1)`-th coordinate of `s (m + 1) - s (m + 2)` is killed by the power
  -- `d * p`, so by the power `p ^ (d + 1)`, which moves it `d + 1` coordinates down
  have h_stable (n : ℕ) : (s (n + d + 1) - s (n + d + 2)).coeff n = 0 := by
    set δ : OFlat := s (n + d + 1) - s (n + d + 2)
    refine zero_dvd_iff.mp ?_
    calc
      0 = (f.eval (s (n + d + 1))).coeff (n + d + 1) ^ p := by rw [PreTilt.coeff_pow_p, h_root_s]
      _ ∣ (δ.coeff (n + d + 1) ^ d) ^ p := pow_dvd_pow_of_dvd (h_near_s (n + d + 1)) p
      _ ∣ (δ.coeff (n + d + 1) ^ p ^ d) ^ p := by grw [← Nat.lt_pow_self out]
      _ = δ.coeff n := by rw [← pow_mul, ← pow_succ, add_assoc, coeff_add_pow_pow]
  have h_compat (n : ℕ) : (s (n + 1 + d + 1)).coeff (n + 1) ^ p = (s (n + d + 1)).coeff n := by
    rw [PreTilt.coeff_pow_p, add_right_comm n 1, eq_comm, ← sub_eq_zero, ← map_sub, h_stable]
  let root : OFlat := ⟨fun n ↦ (s (n + d + 1)).coeff n, h_compat⟩
  refine ⟨root, ext fun n ↦ ?_⟩
  -- the `n`-th coordinate of the root is that of `s (n + d + 1)`, and the `n`-th coordinate of
  -- `f (s (n + d + 1))` is a power of the `(n + d)`-th one, which is `0`
  calc (f.eval root).coeff n
    _ = (f.eval (s (n + d + 1))).coeff n := coeff_eval_eq_of_coeff_eq rfl
    _ = (f.eval (s (n + d + 1))).coeff (n + d) ^ p ^ d := (coeff_add_pow_pow _ n d).symm
    _ = (0 : OFlat).coeff n := by simp [h_root_s, NeZero.ne p]

variable {A R N S : Type*} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R]
  [CharP R p] [CommRing S] {M : Type*} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

/-! ### Frobenius, the Galois action and the ℤ_p-algebra structures -/

/-- `W(R)` is a `ℤ_p = W(𝔽_p)`-algebra for every ring `R` of characteristic `p`. -/
instance instAlgebraPadicIntWittVector_solutions : Algebra ℤ_[p] (WittVector p R) :=
  ((WittVector.map (castHom dvd_rfl R)).comp (equiv p).symm).toAlgebra

/-- For an `A`-algebra `S`, the Witt vectors `W(S)` are a `W(A)`-algebra through `W` of the
structure map. -/
instance (priority := low) instAlgebraWittVector_solutions [Algebra A S] : Algebra (WittVector p A) (WittVector p S) :=
  (WittVector.map (algebraMap ..)).toAlgebra

@[instance 100]
lemma FrobGal.smulCommClass_gal [SMulCommClass FrobGal N A] : SMulCommClass (Gp p) N A :=
  SMul.comp.smulCommClass _

open _root_.algebraMap

attribute [local simp] _root_.GRHReadable.New.Period.FrobGal.smul_def
/-- For a ring homomorphism f : R → S of rings of characteristic p, the induced map W(f) of Witt
vectors commutes with the maps from ℤ_p. -/
lemma wittVector_map_algebraMap [CharP S p] (f : R →+* S) (a : ℤ_[p]) :
    WittVector.map (p := p) f a = algebraMap ℤ_[p] (WittVector p S) a := by
  -- Both sides are `W` of a ring map `𝔽_p → S` applied to `a` in `W(𝔽_p) = ℤ_p`, and any two ring
  -- maps out of `𝔽_p` agree.
  have h_comp : f.comp (castHom dvd_rfl R) = castHom dvd_rfl S := (f.comp _).ext_zmod _
  change WittVector.map f (WittVector.map (castHom dvd_rfl R) ((equiv p).symm a)) =
    WittVector.map (castHom dvd_rfl S) ((equiv p).symm a)
  ext i
  simp [← h_comp]

instance instSMulCommClassPadicIntWittVector_solutions [MulSemiringAction M R] : SMulCommClass M ℤ_[p] (WittVector p R) :=
  ⟨fun _ ↦ map_smul (AlgHom.mk _ (wittVector_map_algebraMap _))⟩

instance instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf [MulSemiringAction M Ainf] [MulSemiringAction M S] [Algebra ℤ_[p] S] [Algebra Ainf S]
    [IsScalarTower ℤ_[p] Ainf S] [SMulCommClass M ℤ_[p] Ainf] [SMulDistribClass M Ainf S] :
    SMulCommClass M ℤ_[p] S where
  smul_comm := by simp [← algebraMap_smul Ainf, smul_distrib_smul]

variable {G : Type*} [Group G] [MulSemiringAction G OFlat] [MulSemiringAction FrobGal S]

instance instSMulDistribClassGpOfFrobGal [SMul S A] [SMulDistribClass FrobGal S A] : SMulDistribClass (Gp p) S A :=
  ⟨fun g ↦ smul_distrib_smul ((1, g) : FrobGal)⟩

instance instCharPResidueFieldOFlat : CharP (IsLocalRing.ResidueField OFlat) p := .of_ringHom_of_ne_zero (mk _) _ out

instance instIsAlgClosedCFlat : IsAlgClosed CFlat := (OFlat.isAbsIntegrallyClosed.of_isLocalization _⁰).isAlgClosed

end Ainf

/-!
## The kernel of θ on A_inf and divisibility by ξ, μ and τ

The method is successive approximation: a claim is checked modulo `p`, on the constant coefficient
in the valuation ring `O^♭`, and then lifted.
-/

section ThetaKernel

open _root_.WittVector _root_.IsLocalRing _root_.MulSemiringAction _root_.GRHReadable.New.Variety _root_.ZMod _root_.Set

variable {p : ℕ} [ThePrime p]

/-- The ℤ_p-algebra homomorphism A_inf = W(O^♭) → W(k), for k the residue field of O^♭, that
applies the residue map O^♭ → k to each Witt coordinate. -/
noncomputable def toWittResidue : Ainf →ₐ[ℤ_[p]] WittVector p (ResidueField OFlat) :=
  ⟨map (residue OFlat), wittVector_map_algebraMap (residue OFlat)⟩

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

/-! ### Witt vectors over a perfect ring: lifting from the reduction modulo `p` -/

omit [PerfectRing k p] in
/-- A Witt vector `a` in W(k), for `k` of characteristic `p`, is a unit if and only if its zeroth
coordinate is a unit in k. -/
lemma Ainf.isUnit_iff_isUnit_constantCoeff : IsUnit a ↔ IsUnit (constantCoeff a) :=
  ⟨fun h ↦ h.map constantCoeff, fun h ↦ ⟨mkUnit h.unit_spec.symm, rfl⟩⟩

/-- Let `F`, `G` be ring endomorphisms of a perfect ring `k` of characteristic `p` and `s₀` the
reduction of `s ∈ W(k)` modulo `p`. If `x ↦ F x - s₀ * G x` is onto `k`, then
`b ↦ W(F) b - s * W(G) b` is onto `W(k)`. -/
lemma Witt.exists_map_sub_mul_map_eq (F G : k →+* k) (s : WittVector p k)
    (h_surj : Function.Surjective fun x : k ↦ F x - constantCoeff s * G x) :
    ∃ b : WittVector p k, map F b - s * map G b = a := by
  -- Successive approximation modulo powers of `p` for the additive map
  -- `Φ b = map F b - s * map G b`, which commutes with multiplication by `p`: by
  -- `mem_range_of_approx` it is enough to write each `x` as `Φ b + p * y`.
  let Φ : WittVector p k →+ WittVector p k :=
    (map F).toAddMonoidHom - (AddMonoidHom.mulLeft s).comp (map G).toAddMonoidHom
  refine mem_range_of_approx (π := (p : WittVector p k)) (π' := (p : WittVector p k)) Φ
    (map_natCast_smul Φ _ _ p) id (fun x ↦ ?_) a
  -- modulo `p` the equation is solved by `h_surj`; lift the solution by Teichmüller
  obtain ⟨t, ht⟩ := h_surj (constantCoeff x)
  obtain ⟨y, hy⟩ : ↑p ∣ x - Φ (teichmuller p t) := by
    simpa [Φ, p_dvd_iff, map_sub, map_mul, sub_eq_zero] using ht.symm
  exact ⟨teichmuller p t, y, sub_eq_iff_eq_add'.1 hy⟩

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period.Witt _root_.Function _root_.RingHom _root_.PadicComplex _root_.Pi _root_.GRHReadable.New.Period.OFlat _root_.NeZero _root_.Fact _root_.SModEq _root_.IsUltrametricDist

/-- In W(k), `a` lies in the ideal (p, c) if and only if the zeroth coordinate of `c` divides that
of `a`. -/
lemma Witt.mem_span_pair_iff : a ∈ span {↑p, c} ↔ constantCoeff c ∣ constantCoeff a := by
  simp [span_insert, ← ker_constantCoeff, sup_comm, map_span, mem_span_singleton,
    ← comap_map_of_surjective', constantCoeff_surjective]

/-- Let I be an ideal of W(k), k perfect of characteristic p, such that px ∈ I implies x ∈ I. If
c ∈ I and its zeroth Witt coordinate divides that of every element of I, then c generates I. -/
lemma Witt.dvd_of_mem_of_constantCoeff_dvd {I : Ideal (WittVector p k)} (hc : c ∈ I)
    (h_sat : ∀ x : WittVector p k, (p : WittVector p k) * x ∈ I → x ∈ I)
    (h_mod_p : ∀ a ∈ I, constantCoeff c ∣ constantCoeff a) :
    ∀ a ∈ I, c ∣ a := by
  -- Successive approximation: each `x ∈ I` is `c * b + p * y` with `y` again in `I`.
  have step (x : I) :
      ∃ (b : WittVector p k) (y : I), (x : WittVector p k) = c * b + p * (y : WittVector p k) := by
    obtain ⟨x, hx⟩ := x
    -- modulo `p` the element `c` divides `x`
    obtain ⟨y, b, hx_eq⟩ : ∃ y b : WittVector p k, y * p + b * c = x :=
      mem_span_pair.mp (mem_span_pair_iff.mpr (h_mod_p x hx))
    -- `p * y = x - b * c` lies in `I`, so `y` does
    have h_py : (p : WittVector p k) * y = x - b * c := by linear_combination hx_eq
    have hy : y ∈ I := h_sat y (by simpa [h_py] using I.sub_mem hx (I.mul_mem_left b hc))
    exact ⟨b, ⟨y, hy⟩, by linear_combination -hx_eq⟩
  intro a ha
  obtain ⟨b, hb⟩ := mem_range_of_approx (AddMonoidHom.mulLeft c)
    (mul_smul_comm (p : WittVector p k) c) I.subtype step ⟨a, ha⟩
  exact ⟨b, hb.symm⟩

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

/-! ### The actions of Frobenius and Galois, units, and generators of the kernel of `θ` -/

lemma constantCoeff_iterate_frobEnd (n : ℕ) :
    constantCoeff (frobEnd^[n] a) = constantCoeff a ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', constantCoeff_frobEnd, ih, ← pow_mul, ← pow_succ]

variable {c a δ y : Ainf}

open _root_.GRHReadable.New.Period.Ainf _root_.Multiplicative

/-- Let c ∈ A_inf with θ(c) = 0, and let c₀ ∈ O^♭ be its reduction modulo p. If c₀^♯ divides p
in the integers of C_p, then c generates the kernel of θ. -/
lemma theta_eq_zero_iff_dvd_of_untilt_dvd {c a : Ainf} (hc : theta c = 0)
    (hc_dvd : (constantCoeff c).untilt ∣ (p : OC)) :
    theta a = 0 ↔ c ∣ a := by
  refine ⟨fun ha ↦ ?_, fun ⟨b, hb⟩ ↦ by simp [hb, hc]⟩
  -- Apply `dvd_of_mem_of_constantCoeff_dvd` to the ideal `ker θ`, saturated for `p` as `p ≠ 0` in
  -- the domain `OC`.
  have h_sat : ∀ x : Ainf, (p : Ainf) * x ∈ ker theta → x ∈ ker theta := by simp [ne p]
  refine dvd_of_mem_of_constantCoeff_dvd (I := ker theta) (mem_ker.mpr hc) h_sat
    (fun x hx ↦ ?_) a ha
  -- modulo `p`, `θ x` is the untilt of the reduction of `x`, and `θ x = 0`
  have h_dvd : ↑p ∣ (constantCoeff x).untilt := by
    simp [← Quotient.eq_zero_iff_dvd, ← mk_fontaineTheta, mem_ker.mp hx]
  -- divisibility in `O^♭` can be read on the untilts
  exact untilt_dvd_iff.mp (hc_dvd.trans h_dvd)

/-- The Frobenius `φ` is bijective on `A_inf`, because `O^♭` is a perfect ring. -/
lemma frobEnd_bijective : Bijective (frobEnd : Ainf → Ainf) := by
  rw [funext frobEnd_eq_frobenius]
  exact frobenius_bijective p OFlat

/-! ### The elements `ξ`, `μ`, `τ` under `φ`, `θ` and reduction, and the kernel of `θ` -/

/-- Fontaine's `θ : A_inf → O_C` is onto, because `O_C` is absolutely integrally closed. -/
lemma theta_surjective : Surjective theta := fontaineTheta_surjective_of_isAbsIntegrallyClosed

/-- `τ` reduces to zero in the Witt vectors of the residue field of `O^♭`. -/
lemma toWittResidue_tau : toWittResidue tau = 0 := by
  -- `τ` is not a unit: otherwise `μ = φ τ` and `θ μ` are units, but `θ μ = 0`.
  have h_tau : ¬IsUnit tau := by
    intro h_unit
    have h_mu : IsUnit mu := by simpa using h_unit.map frobEnd
    exact (h_mu.map theta).ne_zero theta_mu
  -- so the constant coefficient `ε^{1/p} - 1` of `τ` is not a unit, and `ε^{1/p}` has residue `1`
  have h_coeff : ¬IsUnit (constantCoeff tau) := mt isUnit_iff_isUnit_constantCoeff.mpr h_tau
  rw [tau, map_sub, map_one, constantCoeff_apply, teichmuller_coeff_zero] at h_coeff
  have h_res : residue OFlat epsRoot = 1 := by
    have h_zero : residue OFlat (epsRoot - 1) = 0 := by
      rwa [← residue_ne_zero_iff_isUnit, not_not] at h_coeff
    rwa [map_sub, map_one, sub_eq_zero] at h_zero
  have h_teich : toWittResidue (teichmuller p epsRoot) = teichmuller p (residue OFlat epsRoot) :=
    map_teichmuller p (residue OFlat) epsRoot
  simp [tau, h_teich, h_res]

/-- `ξ - [ξ₀]` is `p` times a unit, where `ξ₀` is the constant coefficient of `ξ`. -/
lemma associated_p_xi_sub_teichmuller : Associated ↑p (xi - teichmuller p (constantCoeff xi)) := by
  -- The difference vanishes modulo `p`, so it is `p * u`; we show that `toWittResidue u = 1`.
  obtain ⟨u, hu⟩ : ↑p ∣ xi - teichmuller p (constantCoeff xi) := by
    rw [p_dvd_iff, map_sub]
    simp
  -- `toWittResidue` kills `τ`, so it sends `[ε^{1/p}]`, and each of the `p` terms of the sum `ξ`,
  -- to `1`
  have h_teich : toWittResidue (teichmuller p epsRoot) = 1 := by
    simpa [tau, sub_eq_zero] using toWittResidue_tau
  have h_xi : toWittResidue xi = p := by simp [xi, h_teich]
  -- hence the reduction of `ξ` modulo `p` lies in the maximal ideal of `O^♭`
  have h_res : residue OFlat (xi.coeff 0) = 0 := by
    simpa [CharP.cast_eq_zero, toWittResidue] using congrArg constantCoeff h_xi
  -- so the reduction of `hu` reads `p = p * toWittResidue u`
  have h_red : (p : WittVector p (ResidueField OFlat)) = p * toWittResidue u := by
    simpa [h_res, ← h_xi, toWittResidue] using congrArg toWittResidue hu
  have h_one : toWittResidue u = 1 := (left_eq_mul₀ (p_nonzero p _)).mp h_red
  -- so `u` has a unit as reduction, and is a unit
  have h_unit : IsUnit (toWittResidue u) := by simp [h_one]
  have h_u : IsUnit u := isUnit_iff_isUnit_constantCoeff.mpr
    ((isUnit_map_iff (residue OFlat) (constantCoeff u)).mp (h_unit.map constantCoeff))
  exact ⟨h_u.unit, hu.symm⟩

/-- The untilt of the constant coefficient of `ξ` divides `p`. This follows by applying `θ` to
`associated_p_xi_sub_teichmuller` and using `θ ξ = 0`. -/
lemma untilt_constantCoeff_xi_dvd_p : xi.constantCoeff.untilt ∣ p := by
  have h_dvd : theta (xi - teichmuller p (constantCoeff xi)) ∣ theta p :=
    (associated_p_xi_sub_teichmuller.map theta).dvd'
  -- `θ (ξ - [ξ₀]) = -ξ₀^♯`, since `θ ξ = 0`

  simpa using h_dvd

variable {t g}

/-- Fontaine's description of the kernel of `θ : A_inf → O_C`: for `a ∈ A_inf`, `θ a = 0` if and
only if `ξ` divides `a`. -/
lemma theta_eq_zero_iff_xi_dvd : theta a = 0 ↔ xi ∣ a :=
  theta_eq_zero_iff_dvd_of_untilt_dvd theta_xi untilt_constantCoeff_xi_dvd_p

/-- In `O^♭` every non-zero element divides a power of any given non-unit. -/
lemma OFlat.exists_dvd_pow {u : OFlat} (hu : ¬IsUnit u) (ht : t ≠ 0) : ∃ n : ℕ, t ∣ u ^ n := by
  -- Units, zero and divisibility in `OFlat` can be read on the untilts in `OC`.
  simp_all [OFlat, ← zero_dvd_iff, ← untilt_dvd_iff, OC.exists_dvd_pow, ← theta_teichmuller,
    isUnit_iff_dvd_one]

/-! ### Adic separation of `O^♭` and divisibility by `μ` and `τ` -/

/-- If `r` is nilpotent, then `shiftDiff R r` is bijective on sequences in `R`: it is `1` minus the
nilpotent operator `r • shift`. -/
lemma existsUnique_shiftDiff_eq_of_pow_eq_zero {R : Type} [CommRing R] {r : R} {N : ℕ}
    (hr : r ^ N = 0) (b : ℕ → R) :
    ∃! a : ℕ → R, shiftDiff R r a = b := by
  have h_nil : IsNilpotent (r • LinearMap.funLeft R R Nat.succ : Module.End R (ℕ → R)) :=
    ⟨N, by simp [smul_pow, hr]⟩
  -- `shiftDiff R r` is the unit `1 - r • shift` of `Module.End R (ℕ → R)`
  exact ((Module.End.isUnit_iff _).mp h_nil.isUnit_one_sub).existsUnique b

set_option synthInstance.maxHeartbeats 200000 in
/-- If `t ∈ O^♭` is not a unit, then each coordinate `PreTilt.coeff k t` of `t` in `O_C / p` is
nilpotent. -/
lemma OFlat.exists_pow_coeff_eq_zero (h : ¬IsUnit t) (k : ℕ) :
    ∃ N : ℕ, PreTilt.coeff k t ^ N = 0 := by
  -- With `μ₀` the constant coefficient of `μ = ξ * τ`, some `t ^ N` is divisible by `μ₀ ^ p ^ k`,
  -- whose `k`-th coordinate is the zeroth one of `μ₀`, that is `θ μ` modulo `p`; and `θ ξ = 0`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, constantCoeff mu ^ p ^ k ∣ t ^ N :=
    exists_dvd_pow h (pow_ne_zero _ constantCoeff_mu_ne_zero)
  rw [← xi_mul_tau] at hN
  -- `theta_xi` in the unfolded form that the simplifier meets
  have h_xi : fontaineTheta OC p xi = 0 := theta_xi
  refine ⟨N, ?_⟩
  simpa [OFlat, ← iterate_frobenius, PreTilt.coeff_iterate_frobenius', h_xi,
    ← mk_fontaineTheta] using map_dvd (PreTilt.coeff k) hN

/-- If `t ∈ O^♭` is not a unit, then the map `(x_j) ↦ (x_j - t x_{j+1})` on sequences in `O^♭` is
surjective. -/
lemma OFlat.shiftDiff_surjective_of_not_isUnit (h : ¬IsUnit t) :
    Surjective (shiftDiff OFlat t) := by
  -- Solve the equation in each coordinate, where `t` is nilpotent; by uniqueness the solutions
  -- are compatible under Frobenius, so they form a sequence in `O^♭`.
  intro b
  choose N hN using exists_pow_coeff_eq_zero h
  have h_exists (k : ℕ) : ∃! u : ℕ → ModP OC p,
      shiftDiff (ModP OC p) (PreTilt.coeff k t) u = fun n ↦ PreTilt.coeff k (b n) :=
    existsUnique_shiftDiff_eq_of_pow_eq_zero (hN k) _
  choose u hu h_unique using h_exists
  have h_frob (k : ℕ) : u (k + 1) ^ p = u k := by
    apply h_unique k
    -- raise the equation for `k + 1` to the power `p`
    simpa [funext_iff, shiftDiff, sub_pow_char, mul_pow] using congrArg (· ^ p) (hu (k + 1))
  -- for each `n`, the coordinates `u k n` form an element of the tilt
  let y : ℕ → OFlat := fun n ↦ ⟨fun k ↦ u k n, fun k ↦ congrFun (h_frob k) n⟩
  exact ⟨y, funext fun n ↦ Perfection.ext fun k ↦ congrFun (hu k) n⟩

/-! ### Primes and adic completeness of `A_inf` -/

/-- `p` is a prime element of `A_inf`, because `A_inf / p = O^♭` is a domain. -/
lemma Ainf.prime_p : Prime (p : Ainf) := by
  -- `p ∣ x` means that the constant coefficient of `x` in the domain `O^♭` is zero
  refine ⟨p_nonzero p OFlat, fun h_unit ↦ ?_,
    fun x y h_dvd ↦ by simpa [p_dvd_iff, -constantCoeff_apply] using h_dvd⟩
  -- `p` does not divide `1`, whose constant coefficient is not zero
  simpa [p_dvd_iff] using isUnit_iff_dvd_one.mp h_unit

/-- If `p` does not divide `δ`, every non-unit of `A_inf` lies in the radical of `(p, δ)`. -/
lemma Ainf.mem_radical_of_not_isUnit (h : ¬IsUnit a) (hδ : ¬↑p ∣ δ) :
    a ∈ radical (span {↑p, δ}) := by
  -- The constant coefficient `a₀` of `a` is a non-unit of `O^♭` and that of `δ` is not zero, so
  -- `δ₀ ∣ a₀ ^ n` for some `n`, which says `a ^ n ∈ (p, δ)`.
  have h_a0 : ¬IsUnit (constantCoeff a) := mt isUnit_iff_isUnit_constantCoeff.mpr h
  have h_δ0 : constantCoeff δ ≠ 0 := mt p_dvd_iff.mpr hδ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, constantCoeff δ ∣ constantCoeff a ^ n := OFlat.exists_dvd_pow h_a0 h_δ0
  exact ⟨n, by rwa [mem_span_pair_iff, map_pow]⟩

/-- Let a, c be non-units of A_inf and δ, y ∈ A_inf with δ not divisible by p. If for every m
there is x with y − δx ∈ (a, c)^m, then δ divides y. -/
lemma dvd_of_forall_exists_sub_mem_span_pow (ha : ¬IsUnit a) (hc : ¬IsUnit c) (hδ : ¬↑p ∣ δ)
    (h_approx : ∀ m : ℕ, ∃ x : Ainf, y - δ * x ∈ span {a, c} ^ m) :
    δ ∣ y := by
  -- Apply `dvd_of_mem_of_constantCoeff_dvd` to the ideal `I = ⋂ m, (p ^ m, δ)`, which contains `δ`.
  refine dvd_of_mem_of_constantCoeff_dvd (I := ⨅ m : ℕ, span {↑(p ^ m), δ}) (by aesop) ?_ ?_ y
    (mem_iInf.mpr fun m ↦ ?_)
  · -- `p * x ∈ I → x ∈ I`, since `p` is a prime that does not divide `δ`; membership of `x` in
    -- `(p ^ m, δ)` is written `∃ b, δ ∣ x + b * p ^ m`
    simp only [mem_iInf, mem_span_insert', mem_span_singleton, Nat.cast_pow]
    intro x hx m
    obtain ⟨b, hb⟩ : ∃ b : Ainf, δ ∣ ↑p * x + b * ↑p ^ (m + 1) := hx (m + 1)
    have h_eq : ↑p * x + b * ↑p ^ (m + 1) = ↑p * (x + b * ↑p ^ m) := by ring
    rw [h_eq] at hb
    exact ⟨b, (prime_p.left_dvd_or_dvd_right_of_dvd_mul hb).resolve_left hδ⟩
  · -- `I ⊆ (p, δ)`: take `m = 1`
    intro x hx
    simpa [mem_span_pair_iff] using mem_iInf.mp hx 1
  · -- `y ∈ (p ^ m, δ)`: the non-units `a`, `c` lie in the radical of `(p, δ)`, which is contained
    -- in the radical of `(p ^ m, δ)`; so a power of `(a, c)` lies in `(p ^ m, δ)`
    have hp_mem_rad : (p : Ainf) ∈ radical (span {↑(p ^ m), δ}) :=
      mem_radical_iff.mpr ⟨m, subset_span (by simp)⟩
    have hδ_mem_rad : δ ∈ radical (span {↑(p ^ m), δ}) :=
      mem_radical_iff.mpr ⟨1, subset_span (by simp)⟩
    have h_rad : radical (span {↑p, δ}) ≤ radical (span {↑(p ^ m), δ}) :=
      radical_le_radical_iff.mpr (span_le.mpr (pair_subset hp_mem_rad hδ_mem_rad))
    have h_ac : span {a, c} ≤ radical (span {↑(p ^ m), δ}) := span_le.mpr <| pair_subset
      (h_rad (mem_radical_of_not_isUnit ha hδ)) (h_rad (mem_radical_of_not_isUnit hc hδ))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, span {a, c} ^ N ≤ span {↑(p ^ m), δ} :=
      exists_pow_le_of_le_radical_of_fg h_ac (Submodule.fg_span (by simp))
    obtain ⟨x, hx⟩ := h_approx N
    have h_δx : δ * x ∈ span {↑(p ^ m), δ} := mul_mem_right x _ (subset_span (by simp))
    exact (Submodule.sub_mem_iff_left _ h_δx).mp (hN hx)

/-- For a non-unit `a`, the map `(x j) ↦ (x j - a * x (j + 1))` on sequences in `A_inf` is onto. -/
lemma Ainf.shiftDiff_surjective (h : ¬IsUnit a) : Surjective (shiftDiff Ainf a) := by
  -- View sequences in `Ainf` as Witt vectors over `ℕ → OFlat` and apply
  -- `Witt.exists_map_sub_mul_map_eq` with the identity and the shift: modulo `p` the equation is
  -- the one solved in `OFlat.shiftDiff_surjective_of_not_isUnit`.
  intro b
  have h_perfect : PerfectRing (ℕ → OFlat) p := ⟨(bijective_frobenius _ p).comp_left⟩
  let shift : (ℕ → OFlat) →+* (ℕ → OFlat) := .pi fun n ↦ evalRingHom _ (n + 1)
  have h_mod_p : Surjective (shiftDiff OFlat (constantCoeff a)) :=
    OFlat.shiftDiff_surjective_of_not_isUnit (mt isUnit_iff_isUnit_constantCoeff.mpr h)
  -- the Witt vector over `ℕ → O^♭` whose `i`-th coordinate is `n ↦ (b n).coeff i`
  let B : WittVector p (ℕ → OFlat) := ⟨fun i n ↦ (b n).coeff i⟩
  obtain ⟨y, hy⟩ := exists_map_sub_mul_map_eq (a := B) 1 shift
    (algebraMap Ainf (WittVector p (ℕ → OFlat)) a) h_mod_p
  -- the components of the solution `y` form the required sequence
  refine ⟨fun n ↦ y.map (evalRingHom _ n), funext fun n ↦ ?_⟩
  -- the `n`-th component of `hy` is the `n`-th equation `y n - a * y (n + 1) = b n`; the two sides
  -- agree only after unfolding `WittVector.map` coordinatewise, hence `using!`
  simpa [B] using! congrArg (WittVector.map (evalRingHom _ n)) hy

/-- `ξ` is a prime element of `A_inf`: it generates the kernel of `θ`, whose target `O_C` is a
domain. -/
lemma Ainf.prime_xi : Prime xi := by
  refine ⟨fun h_zero ↦ not_p_dvd_xi (by simp [h_zero]),
    fun h_unit ↦ (h_unit.map theta).ne_zero theta_xi, fun x y h_dvd ↦ ?_⟩
  · rw [← theta_eq_zero_iff_xi_dvd, map_mul, mul_eq_zero] at h_dvd
    rwa [← theta_eq_zero_iff_xi_dvd, ← theta_eq_zero_iff_xi_dvd]

/-- Every `m = (n, g)` in `FrobGal = ℕ × G_p`, acting as φⁿ g, maps `ξ` into the ideal `(p, ξ)`. -/
lemma smul_xi_mem_span : m • xi ∈ span {↑p, xi} := by
  -- For `m = (n, g)`: `ξ` divides `g • ξ` as `θ` commutes with `G_p`, and `m • ξ = φ ^ n (g • ξ)`,
  -- whose constant coefficient is a power of that of `g • ξ`.
  obtain ⟨n, g⟩ := m
  have h_xi_dvd : xi ∣ g • xi := by rw [← theta_eq_zero_iff_xi_dvd, theta_smul, theta_xi, smul_zero]
  have h_act : (n, g) • xi = frobEnd^[n.toAdd] (g • xi) := FrobGal.smul_def n.toAdd g xi
  rw [mem_span_pair_iff, h_act, constantCoeff_iterate_frobEnd]
  exact dvd_pow (map_dvd constantCoeff h_xi_dvd) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

/-- If a and c are non-units of A_inf, then A_inf is complete and separated for the adic
topology of the ideal (a, c). -/
lemma Ainf.isAdicComplete_span_pair (ha : ¬IsUnit a) (hc : ¬IsUnit c) :
    IsAdicComplete (span {a, c}) Ainf := by
  -- Limits exist because `shiftDiff` is onto for both generators.
  refine { isPrecomplete_of_shiftDiff_surjective
    (shiftDiff_surjective ha) (shiftDiff_surjective hc) with haus' := fun x hx ↦ ?_ }
  -- Separation: write a nonzero `x` in all powers of `(a, c)` as `p ^ n * y` with `p ∤ y`.
  by_contra hx₀
  obtain ⟨n, y, hy, rfl⟩ : ∃ (n : ℕ) (y : Ainf), y.coeff 0 ≠ 0 ∧ x = ↑p ^ n * y :=
    exists_eq_pow_p_mul x hx₀
  have hy_p : ¬↑p ∣ y := by rwa [p_dvd_iff]
  have hδ : ¬↑p ∣ xi * y := prime_p.not_dvd_mul not_p_dvd_xi hy_p
  -- `0` approximates `x` to every order, so any `δ` with `p ∤ δ` divides `x`; take `δ = ξ * y`
  have h_mem (m : ℕ) : ↑p ^ n * y - xi * y * 0 ∈ span {a, c} ^ m := by simpa [zero] using hx m
  have h_dvd : xi * y ∣ ↑p ^ n * y := dvd_of_forall_exists_sub_mem_span_pow ha hc hδ fun m ↦
    ⟨0, h_mem m⟩
  -- cancelling `y` gives `ξ ∣ p ^ n`, that is `θ (p ^ n) = 0`, which is false
  have h_xi : xi ∣ ↑p ^ n := (mul_dvd_mul_iff_right (right_ne_zero_of_mul hx₀)).mp h_dvd
  have h_theta : theta (↑p ^ n) = 0 := theta_eq_zero_iff_xi_dvd.mpr h_xi
  exact pow_ne_zero n (NeZero.ne (p : OC)) (by simpa using h_theta)

/-- `A_inf` is complete and separated for the `(p, ξ)`-adic topology. -/
instance instIsAdicCompleteAinfSpanInsertSetSingletonXi : IsAdicComplete (span {↑p, xi}) Ainf :=
  Ainf.isAdicComplete_span_pair prime_p.not_isUnit prime_xi.not_isUnit

end ThetaKernel

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.CrystallineRings
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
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

variable {p : ℕ} [ThePrime p] (m : FrobGal) (a : Ainf)
  {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-! ### The rings -/

/-- The period ring A (Colmez's A_max): the p-adic completion of A_inf[X]/(pX − ξ). -/
def Amax : Type := PrincipalCompletion (AdjoinRoot (C p.cast * X - C xi)) p
deriving CommRing, Algebra Ainf, Algebra ℤ_[p], IsScalarTower ℤ_[p] Ainf

/-- The period ring B^+ = A[1/p], where A is `New.Period.Amax`. -/
def BPlus : Type := Away (p : Amax)
  deriving CommRing, Algebra Ainf, Algebra ℤ_[p], Algebra Amax, IsScalarTower ℤ_[p] Ainf,
  IsScalarTower Ainf Amax, IsScalarTower ℤ_[p] Amax

/-- The period ring B = B^+[1/μ] (Colmez's B_max), over which crystalline representations are
defined here. It is used in place of Fontaine's B_cris. The two rings are known to give the same
crystalline representations; that comparison is neither proved nor used here. -/
def Bmax : Type := Away (algebraMap Ainf BPlus mu)

/-! ### The ring `B_dR⁺` -/

/-- The ring B_dR^+, defined as the completion of B^+ with respect to the ideal generated by the
image of ξ. -/
def BdRPlus : Type := PrincipalCompletion BPlus (algebraMap Ainf BPlus xi)

variable [Algebra R BPlus] [Algebra S BPlus] [IsScalarTower R S BPlus] in
deriving instance CommRing, Algebra R, IsScalarTower R S for @Bmax p _, @BdRPlus p _

-- These instances apply to every ring `R` that `New.Period.BPlus` is an algebra over, so they are
-- tried late.
attribute [instance 50] instAlgebraBmaxOfBPlus instAlgebraBdRPlusOfBPlus

/-- The period ring A is `p`-adically complete, for the ideal generated by `p` in any ring `R` over
which it is an algebra. -/
instance instIsAdicCompleteSpanSingletonSetCastAmax [Algebra R Amax] : IsAdicComplete (span {(p : R)}) Amax :=
  isAdicComplete_over_base isAdicComplete

/-- The image of the period ring A in B^+ = A[1/p], as an A_inf-subalgebra. -/
def amaxImage : Subalgebra Ainf BPlus := (toAlgHom Ainf Amax BPlus).range

/-- The element X = ξ/p of the period ring A: the image of the variable of A_inf[X]/(pX − ξ). -/
def Amax.xiDivP : Amax := .of _ _ (root _)

open _root_.GRHReadable.New.Period.Amax _root_.IsLocalization _root_.Localization.Away _root_.IsLocalization.Away _root_.Function _root_.MulSemiringAction

/-- B⁺ is the localization of the period ring A at the powers of p. -/
instance isLocalizationAway_p_bPlus : IsLocalization.Away (p : Amax) BPlus := isLocalization

@[simp]
lemma BPlus.isUnit_p : IsUnit (p : BPlus) := mod_cast algebraMap_isUnit (p : Amax)

/-- For a commutative Z_p-algebra R and a ring homomorphism f: R → O_C, the composite of f with
the inclusion O_C ⊂ C_p, as a Z_p-algebra homomorphism R → C_p. -/
abbrev OC.toPadicIntAlgHom [Algebra ℤ_[p] R] (f : R →+* OC) : R →ₐ[ℤ_[p]] ℂ_[p] :=
  ⟨(valRingCp p).subtype.comp f, fun a ↦ by
    -- The canonical map `ℤ_[p] → ℂ_[p]` has values of norm at most one, so it lands in `OC`.
    have h_mem (b : ℤ_[p]) : algebraMap ℤ_[p] ℂ_[p] b ∈ valRingCp p := by
      have h_norm : ‖algebraMap ℤ_[p] ℂ_[p] b‖ ≤ 1 :=
        (norm_algebraMap' ℂ_[p] (b : ℚ_[p])).trans_le b.2
      simpa
    -- It agrees with `f` on the natural numbers, which approximate any `b` modulo `p ^ n`.
    have h_eq :
        f.comp (algebraMap ℤ_[p] R) =
          RingHom.codRestrict (algebraMap ℤ_[p] ℂ_[p]) (valRingCp p) h_mem :=
      ringHom_ext_of_approx fun b n ↦ ⟨b.appr n, by simp, mem_span_singleton.1 (b.appr_spec n)⟩
    exact congr(($h_eq a).1)⟩

@[simp ←]
lemma p_mul_X : p * Amax.xiDivP = xi :=
  -- the root of `p X - ξ` satisfies `p X = ξ` in `A_inf[X] / (p X - ξ)`; map it to the completion
  congr(.of _ _ $(sub_eq_zero.mp mk_self))

/-- The prime p is not a zero divisor in the period ring A, so A is p-torsion free. -/
lemma Amax.p_mem_nonZeroDivisors : ↑p ∈ Amax⁰ := by
  -- The ring obtained by adjoining a root of `p X - ξ` has no `p`-torsion, and this passes to its
  -- `p`-adic completion.
  have h_reg : IsSMulRegular (AdjoinRoot (C (p : Ainf) * .X - C xi)) p := by
    refine .of_right_eq_zero_of_smul fun y hy ↦ ?_
    obtain ⟨f, rfl⟩ := mk_surjective y
    have h_dvd : C (p : Ainf) * .X - C xi ∣ C (p : Ainf) * f :=
      mk_eq_zero.mp ((nsmul_eq_mul p _).symm.trans hy)
    -- `p` is prime in the polynomial ring: it divides `p X - ξ`, or `p X - ξ` divides `f`
    rcases (prime_C_iff.mpr Ainf.prime_p).left_dvd_or_dvd_right_of_dvd_mul h_dvd with
      hp_dvd | h_dvd_f
    · -- impossible: on constant coefficients, `p` would divide `ξ`
      have h_const : (p : Ainf) ∣ xi := by simpa using map_dvd constantCoeff hp_dvd
      exact absurd h_const not_p_dvd_xi
    · exact mk_eq_zero.mpr h_dvd_f
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ?_
  exact (isSMulRegular_completion h_reg).right_eq_zero_of_smul ((nsmul_eq_mul p x).trans hx)

/-- The universal property of `A`: a ring map `f` from `A_inf` to a `p`-adically complete ring, with
an `x` such that `p x = f ξ`, extends to `A` with `X ↦ x`. -/
lemma Amax.exists_lift [IsAdicComplete (span {(p : R)}) R] (f : Ainf →+* R) (x : R)
    (h_xi : f xi = p * x) :
    ∃ F : Amax →+* R, (∀ a : Ainf, F ↑a = f a) ∧ F xiDivP = x := by
  -- Send the root of `p X - ξ` to `x`, pass to the `p`-adic completions, and use that `R` is
  -- complete.
  have h_root : (C (p : Ainf) * .X - C xi).eval₂ f x = 0 := by simp [h_xi]
  let F₀ : AdjoinRoot (C (p : Ainf) * .X - C xi) →+* R := AdjoinRoot.lift f x h_root
  let e : R ≃ₐ[R] AdicCompletion (span {(p : R)}) R := AdicCompletion.ofAlgEquiv (span {(p : R)})
  refine ⟨e.symm.toRingHom.comp (adicMap F₀ (by simp)), fun a ↦ ?_, ?_⟩
  -- `erw`: the composite is typed through `Amax`, which is the completion only by definition, so a
  -- plain `rw` finds no type-correct motive.
  all_goals
    erw [RingHom.comp_apply, adicMap_algebraMap]
    simp [F₀, e]

/-- The image in `A` of an element of `(p, ξ) ^ n` is divisible by `p ^ n`. -/
lemma Amax.p_pow_dvd_of_mem_pow {n : ℕ} {a : Ainf} (h_mem : a ∈ span {↑p, xi} ^ n) :
    (p : Amax) ^ n ∣ a := by
  -- In `Amax` both `p` and `ξ = p X` are multiples of `p`.
  have h_le : span {(p : Ainf), xi} ≤ (span {(p : Amax)}).comap (algebraMap _ Amax) := by
    simp [span_insert, mul_mem_right, ← p_mul_X]
  simpa [span_singleton_pow, mem_span_singleton] using
    le_comap_pow _ n (pow_right_mono h_le n h_mem)

/-- Every element of `A` is congruent modulo `p ^ n` to a polynomial in `X = ξ / p` with
coefficients in `A_inf`. -/
lemma Amax.exists_p_pow_dvd_sub_aeval (a : Amax) (n : ℕ) :
    ∃ P : Ainf[X], (p : Amax) ^ n ∣ a - aeval xiDivP P := by
  -- `a` is congruent modulo `p ^ n` to an element `P(X)` of `A_inf[X] / (p X - ξ)`
  obtain ⟨y, hy⟩ := Adic.exists_approx a n
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
  refine ⟨P, ?_⟩
  -- `A` is that completion, and `X` the image of the root, by definition
  simp only [← AdjoinRoot.aeval_eq, ← aeval_algebraMap_apply] at hy
  exact hy

/-- For every `y` in the period ring A and every `n`, some `p ^ d (y - p ^ n w)`, with `w` in A, is
the image of an element of `A_inf`. -/
lemma Amax.exists_algebraMap_eq_p_pow_mul_sub (y : Amax) (n : ℕ) :
    ∃ d : ℕ, ∃ a : Ainf, ∃ w : Amax, (a : Amax) = p ^ d * (y - p ^ n * w) := by
  -- Approximate `y` modulo `p ^ n` by a polynomial `f` in `X`. As `p * X = xi`, the product
  -- `p ^ f.natDegree * f X` is the value of `f.scaleRoots p` at `xi`, which lies in `Ainf`.
  obtain ⟨f, c, hc⟩ : ∃ (f : Ainf[X]) (c : Amax), y - aeval xiDivP f = p ^ n * c :=
    y.exists_p_pow_dvd_sub_aeval n
  have h_scale :
      algebraMap _ Amax ((f.scaleRoots p).eval xi) = p ^ f.natDegree * aeval xiDivP f := by
    -- `eval₂` of `f.scaleRoots p` at `p X = ξ` is `p ^ deg f * f(X)`
    have h_eval := scaleRoots_eval₂_mul (p := f) (algebraMap Ainf Amax) xiDivP (p : Ainf)
    rwa [map_natCast, p_mul_X, eval₂_at_apply, ← aeval_def] at h_eval
  exact ⟨f.natDegree, (f.scaleRoots p).eval xi, c, by rwa [← hc, sub_sub_cancel]⟩

/-! ### The action of Frobenius and of the Galois group -/

/-- Frobenius and `G_p` act on `A`. -/
instance actAmax : MulSemiringAction FrobGal Amax := by
  -- Each `m : FrobGal` acts by the endomorphism given by `exists_lift`: it extends the action of
  -- `m` on `Ainf` and sends `X = ξ / p` to `(m • ξ) / p`. The quotient exists since `m • ξ` lies in
  -- the ideal `(p, ξ)`.
  refine extendAction FrobGal (algebraMap Ainf Amax) _
    (fun _ ↦
      (exists_lift ((algebraMap Ainf Amax).comp (toRingHom FrobGal Ainf _)) _
        (pow_one (p : Amax) ▸ p_pow_dvd_of_mem_pow (by simp
          [smul_xi_mem_span])).choose_spec).choose_spec.1)
    fun {F G} h ↦ ringHom_ext_of_approx (p := p) fun y n ↦ ?_
  -- Endomorphisms that agree on `Ainf` are equal: `y` is congruent modulo `p ^ n` to an element
  -- `a / p ^ d` with `a` in `Ainf`, where they agree as `p` is not a zero divisor.
  obtain ⟨d, a, w, ha⟩ := exists_algebraMap_eq_p_pow_mul_sub y n
  refine ⟨y - p ^ n * w, ?_, w, sub_sub_cancel ..⟩
  simpa [ha, pow_mem, mul_cancel_left_mem_nonZeroDivisors, p_mem_nonZeroDivisors] using h a

/-- The action on A extends the action on `A_inf`. -/
instance instSMulDistribClassFrobGalAinfAmax : SMulDistribClass FrobGal Ainf Amax :=
  smulDistribClass_of_tower <| by
    -- the endomorphisms chosen in `actAmax` extend the action on `Ainf`
    delta actAmax
    generalize_proofs
    tauto

/-- Frobenius and `G_p` act on `B⁺`. -/
instance actBPlus : MulSemiringAction FrobGal BPlus := locAction _ (p : Amax) (by simp)

/-- The action on B⁺ extends the action on `A_inf`. -/
instance instSMulDistribClassFrobGalAinfBPlus : SMulDistribClass FrobGal Ainf BPlus := smulDistribClass_of_tower (lift_eq _)

/-- B⁺ is a `ℚ_p`-algebra, since `p` is a unit of B⁺. -/
instance instAlgebraPadicBPlus : Algebra ℚ_[p] BPlus :=
  (lift (g := algebraMap ℤ_[p] BPlus) fun y : ℤ_[p]⁰ ↦ by
    -- `y` is a unit times a power of `p`, and `p` is a unit of `BPlus`
    rw [PadicInt.unitCoeff_spec (coe_ne_zero y)]
    simp [IsUnit.map, IsUnit.pow]).toAlgebra

/-- The `ℤ_p`-algebra structure of B⁺ factors through `ℚ_p`. -/
instance instIsScalarTowerPadicIntPadicBPlus : IsScalarTower ℤ_[p] ℚ_[p] BPlus := of_algHom ⟨_, lift_eq _⟩

/-! ### The map `θ` -/

/-- The ring homomorphism from the period ring A to the integers of C_p that extends Fontaine's
θ on A_inf and sends X = ξ/p to 0. -/
def thetaAmax : Amax →+* OC := (exists_lift theta 0 (by simp)).choose

/-- The ring homomorphism θ: B^+ = A[1/p] → C_p extending `New.Period.thetaAmax`. -/
def thetaBPlus : BPlus →ₐ[ℚ_[p]] ℂ_[p] :=
  (Away.liftAlgHom (p : Amax) (f := OC.toPadicIntAlgHom thetaAmax)
      (by simp [NeZero.ne])).extendScalarsOfIsLocalization ℚ_[p] ℤ_[p]⁰

/-- On `A_inf`, `θ` of the period ring A is Fontaine's `θ`. -/
@[simp]
lemma thetaAmax_algebraMap : thetaAmax a = theta a := by grind [thetaAmax]

/-- On A, `θ` of B⁺ is `θ` of A followed by the inclusion of `O_C` into `ℂ_p`. -/
@[simp]
lemma thetaBPlus_algebraMap_Amax (a : Amax) : thetaBPlus a = (thetaAmax a).val := lift_eq _ a

/-- On `A_inf`, `θ` of B⁺ is Fontaine's `θ` followed by the inclusion of `O_C` into `ℂ_p`. -/
@[simp]
lemma thetaBPlus_ainf : thetaBPlus a = (theta a).val :=
  (thetaBPlus_algebraMap_Amax _).trans (by simp)

/-- The map `thetaBPlus` : B⁺ → ℂ_p is onto. It is Fontaine's θ on the period ring B⁺ = A[1/p],
where A is `Amax`, and it extends θ on `Amax`. -/
lemma thetaBPlus_surjective : Surjective thetaBPlus := by
  -- Write `x = a / p ^ n` with `a` in `OC` and lift `a` to `b` along `theta`; then `b / p ^ n` maps
  -- to `x`.
  refine (lift_surjective_iff _).2 fun x ↦ ?_
  obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : OC),
      x * algebraMap OC ℂ_[p] (p : OC) ^ n = algebraMap OC ℂ_[p] a :=
    surj (p : OC) x
  obtain ⟨b, rfl⟩ : ∃ b : Ainf, theta b = a := theta_surjective a
  let d : Submonoid.powers (p : Amax) := ⟨p ^ n, n, rfl⟩
  have h_frac : x * OC.toPadicIntAlgHom thetaAmax d = OC.toPadicIntAlgHom thetaAmax b := by
    simpa [d] using ha
  exact ⟨((b : Amax), d), h_frac⟩

end New.Period

end PeriodRings

/-!
## Structure of A: reduction modulo p and divisibility by powers of p

* `New.Period.Amax.exists_reduction_mod_p`: modulo `p` the ring A is the polynomial ring over
  `A_inf / (p, ξ)`.
* `New.Period.Amax.mem_span_pow_of_p_pow_dvd`: divisibility by `p ^ m` in A, of an element of
  `A_inf`, means membership in `(p, ξ) ^ m`.
-/

namespace New.Period.Amax

open _root_.algebraMap _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.Polynomial _root_.Set

variable {p : ℕ} [ThePrime p] {f : Ainf[X]}

/-- Let A (`Amax`) be the p-adic completion of A_inf[X]/(pX − ξ), and write `X` also for the image
of the variable in A, so that p·X = ξ. There is a ring homomorphism from A to (A_inf/(p, ξ))[X] with
kernel pA that sends P(X) to the reduction of P for every polynomial P over A_inf; so
A/p = (A_inf/(p, ξ))[X]. -/
lemma exists_reduction_mod_p :
    ∃ F : Amax →+* (Ainf ⧸ span {(p : Ainf), xi})[X],
      (∀ P : Ainf[X], F (aeval xiDivP P) = P.map (mk (span {↑p, xi}))) ∧
      ∀ y : Amax, ↑p ∣ y ↔ F y = 0 := by
  let R : Type := (Ainf ⧸ span {(p : Ainf), xi})[X]
  -- `p` and `ξ` vanish in `A_inf / (p, ξ)`, hence in `R`
  have h_zero {c : Ainf} (hc : c ∈ span {(p : Ainf), xi}) : algebraMap Ainf R c = 0 := by
    rw [Polynomial.algebraMap_apply, Quotient.algebraMap_eq, eq_zero_iff_mem.mpr hc, map_zero]
  have h_p_zero : (p : R) = 0 := by
    rw [← map_natCast (algebraMap Ainf R) p, h_zero (subset_span (by simp))]
  have h_xi : algebraMap Ainf R xi = p * .X := by
    rw [h_zero (subset_span (by simp)), h_p_zero, zero_mul]
  -- `R` is killed by `p`, so it is `p`-adically complete, and the universal property of `A` applies
  have h_complete : IsAdicComplete (span {(p : R)}) R := by
    rw [h_p_zero, Set.singleton_zero, span_zero]
    infer_instance
  obtain ⟨F, hF_alg, hF_X⟩ :
      ∃ F : Amax →+* R, (∀ c : Ainf, F c = algebraMap Ainf R c) ∧ F xiDivP = .X :=
    exists_lift (algebraMap Ainf R) .X h_xi
  have hF (P : Ainf[X]) : F (aeval xiDivP P) = P.map (mk (span {↑p, xi})) := by
    simp [R, hF_alg, hF_X, aeval_def, eval₂, sum, Polynomial.map]
  refine ⟨F, hF, fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_natCast, h_p_zero, zero_mul]
  -- write `y = P(X) + p c`; if `F y = 0` then the reduction of `P` vanishes
  obtain ⟨P, c, hc⟩ : ∃ (P : Ainf[X]) (c : Amax), y - aeval xiDivP P = p ^ 1 * c :=
    exists_p_pow_dvd_sub_aeval y 1
  obtain rfl : y = aeval xiDivP P + p * c := by linear_combination hc
  have h_map_zero : P.map (mk (span {↑p, xi})) = 0 := by
    rwa [map_add, map_mul, map_natCast, h_p_zero, zero_mul, add_zero, hF] at hy
  -- so every coefficient of `P` lies in `(p, ξ)`
  have hP_map : P ∈ (span {(p : Ainf), xi}).map C :=
    mem_map_C_iff.mpr fun i ↦ eq_zero_iff_mem.mp (by rw [← coeff_map, h_map_zero, coeff_zero])
  have hP_mem : P ∈ span {↑p, C xi} := by rwa [map_span, image_pair, map_natCast] at hP_map
  obtain ⟨a, b, rfl⟩ : ∃ a b : Ainf[X], a * p + b * C xi = P := mem_span_pair.mp hP_mem
  -- and `ξ = p X` is divisible by `p` in `Amax`
  refine ⟨aeval xiDivP a + aeval xiDivP b * xiDivP + c, ?_⟩
  rw [map_add, map_mul, map_mul, map_natCast, aeval_C]
  linear_combination -aeval xiDivP b * p_mul_X (p := p)

/-- Let `f` be a monic polynomial over `A_inf` and `X = ξ / p` (`xiDivP`). If `p ^ m` divides
`f(X) y` in the period ring A, then it divides `y`. -/
lemma p_pow_dvd_of_dvd_aeval_mul (hf_monic : f.Monic) (y : Amax) (m : ℕ)
    (h_dvd : (p : Amax) ^ m ∣ aeval xiDivP f * y) : (p : Amax) ^ m ∣ y := by
  -- it suffices to treat one factor `p`, which is a non-zero-divisor
  suffices h_one : ∀ z : Amax, (p : Amax) ∣ aeval xiDivP f * z → (p : Amax) ∣ z from
    pow_dvd_of_map (mul_left_comm _ _) p_mem_nonZeroDivisors h_one h_dvd
  -- modulo `p` we are in a polynomial ring, where the monic image of `f` is regular
  obtain ⟨F, hF, h_ker⟩ := exists_reduction_mod_p (p := p)
  simp [hF, h_ker, (hf_monic.map _).isRegular]

/-- Let `Amax` be the period ring A, the p-adic completion of A_inf[X]/(pX − ξ), and let `ν ∈ A_inf`
with `ξ` in the ideal `(p, ν)`, that is, `ν ∣ ξ - p b` for some `b ∈ A_inf`. For every `n` and every
`y` in A there are `a ∈ A_inf` and `z` in A with `p ^ n y = a + ν ^ n z`. -/
lemma exists_p_pow_mul_eq_add {ν : Ainf} (h_xi : ∃ b : Ainf, ν ∣ xi - p * b) (n : ℕ) (y : Amax) :
    ∃ (a : Ainf) (z : Amax), p ^ n * y = a + ν ^ n * z := by
  -- With `ξ - p b = ν g` we have `p (X - b) = ν g`. Divide by `X - b` with remainder in `Ainf`,
  -- so that each factor `p` yields a factor `ν`, up to an element of `Ainf`.
  obtain ⟨b, g, hξ⟩ := h_xi
  -- Every `z` is `c + (X - b) w` with `c` in `Ainf`. By `mem_range_of_approx` it suffices to show
  -- this modulo `p`, given that `shiftDiff` is onto for the source `Ainf × Amax`.
  have h_surj : Fact (shiftDiff (Ainf × Amax) (p : Ainf)).Surjective := ⟨fun u ↦ by
    obtain ⟨a, ha⟩ := (Fact.out : (shiftDiff Ainf (p : Ainf)).Surjective) fun j ↦ (u j).fst
    obtain ⟨z, hz⟩ := (Fact.out : (shiftDiff Amax (p : Ainf)).Surjective) fun j ↦ (u j).snd
    exact ⟨fun j ↦ (a j, z j), funext fun j ↦ Prod.ext (congrFun ha j) (congrFun hz j)⟩⟩
  let f : Ainf × Amax →+ Amax := (algebraMap Ainf Amax).toAddMonoidHom.coprod
    (.mulLeft (xiDivP - b))
  have h_div (z : Amax) : ∃ c : Ainf × Amax, f c = z := by
    refine mem_range_of_approx f (map_natCast_smul _ Ainf ℤ p) id (fun x ↦ ?_) z
    -- modulo `p` an element is a polynomial in `X`: divide that by `X - b`
    obtain ⟨P, y, hP⟩ := exists_p_pow_dvd_sub_aeval x 1
    -- `P = P(b) + (X - b) (P /ₘ (X - b))`, evaluated at `X`
    have h_divmod :
        aeval xiDivP P = ((P.eval b : Ainf) : Amax) + (xiDivP - b) * aeval xiDivP
          (P /ₘ (.X - C b)) := by
      simpa [modByMonic_X_sub_C_eq_C_eval] using
        congrArg (aeval xiDivP) (P.modByMonic_add_div (.X - C b)).symm
    have hx : x = aeval xiDivP P + p * y := by linear_combination hP
    refine ⟨(P.eval b, aeval xiDivP (P /ₘ (.X - C b))), y, ?_⟩
    simp [hx, h_divmod, f]
  have h_pX : (p : Amax) * (xiDivP - b) = ν * g := by
    simpa [mul_sub] using congrArg (algebraMap Ainf Amax) hξ
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, z, hy⟩ := ih
    obtain ⟨⟨c, w⟩, rfl⟩ := h_div z
    -- multiply `a + ν ^ n (c + (X - b) w)` by `p` and use `h_pX`
    refine ⟨p * (a + ν ^ n * c), g * w, ?_⟩
    have h_f : f (c, w) = (c : Amax) + (xiDivP - b) * w := rfl
    calc (p : Amax) ^ (n + 1) * y = p * (p ^ n * y) := by ring
      _ = p * (a + ν ^ n * c) + ν ^ n * (p * (xiDivP - b)) * w := by
        rw [hy, h_f]
        ring
      _ = ((p * (a + ν ^ n * c) : Ainf) : Amax) + ν ^ (n + 1) * (g * w) := by
        rw [h_pX]
        push_cast
        ring

/-- If the image in the period ring A of an element `a` of `A_inf` is divisible by `p ^ m`, then `a`
lies in the ideal `(p, ξ) ^ m` of `A_inf`. -/
lemma mem_span_pow_of_p_pow_dvd {a : Ainf} {m : ℕ} (h_dvd : (p : Amax) ^ m ∣ a) :
    a ∈ span {↑p, xi} ^ m := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    -- `θ a` is divisible by `p ^ (m + 1)`, so `a = ξ w + p ^ (m + 1) c`
    obtain ⟨c, hc⟩ :
        ∃ c : Ainf, thetaAmax (a : Amax) = thetaAmax ((p : Amax) ^ (m + 1)) * theta c :=
      theta_surjective.exists.mp (map_dvd thetaAmax h_dvd)
    have h_theta : theta (a - p ^ (m + 1) * c) = 0 := by aesop
    obtain ⟨w, hw⟩ : xi ∣ a - p ^ (m + 1) * c := theta_eq_zero_iff_xi_dvd.mp h_theta
    obtain rfl : a = xi * w + p * (p ^ m * c) := by linear_combination hw
    -- as `ξ = p X` and `p` is regular, `p ^ m` divides `X w`, hence `w`
    have h_Xw : (p : Amax) ^ m ∣ xiDivP * w := by
      simpa [pow_succ', mul_assoc, dvd_add_left,
        dvd_cancel_left_mem_nonZeroDivisors p_mem_nonZeroDivisors, -isUnit_map_iff] using h_dvd
    have hw_mem : w ∈ span {↑p, xi} ^ m :=
      ih (p_pow_dvd_of_dvd_aeval_mul monic_X w m (by rwa [aeval_X]))
    have hc_mem : p ^ m * c ∈ span {↑p, xi} ^ m := ih (by simp)
    rw [pow_succ']
    exact add_mem (mul_mem_mul (subset_span (by simp)) hw_mem)
      (mul_mem_mul (subset_span (by simp)) hc_mem)

end New.Period.Amax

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

/-- The natural map from the period ring `Amax` (Colmez's `A_max`, the p-adic completion of
`A_inf[X]/(pX − ξ)`) to `B⁺ = Amax[1/p]` is injective, since `p` is not a zero divisor in `Amax`. -/
lemma injective_Amax_BPlus : Injective ((↑) : Amax → BPlus) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr p_mem_nonZeroDivisors)

/-! ### The ring `B⁺` -/

/-- For every `y` in `B⁺ = A[1/p]` there is a power `p ^ m` such that `p ^ m * y` is the image of
an element `b` of the period ring `A`. -/
lemma BPlus.exists_p_pow_mul_eq_amax : ∃ (m : ℕ) (b : Amax), p ^ m * y = (b : BPlus) := by
  obtain ⟨m, b, hb⟩ : ∃ (m : ℕ) (b : Amax),
      y * algebraMap Amax BPlus (p : Amax) ^ m = algebraMap Amax BPlus b :=
    surj (p : Amax) y
  refine ⟨m, b, ?_⟩
  rw [mul_comm, ← map_natCast (algebraMap Amax BPlus) p]
  exact hb

/-- `τ = [ε^(1/p)] - 1` divides `ξ - p`: each of the `p` terms `[ε^(1/p)] ^ i` of `ξ` is congruent
to `1` modulo `τ`. -/
lemma tau_dvd_xi_sub_p : tau ∣ xi - p := by
  have h_sum : xi - p = ∑ i ∈ Finset.range p, (WittVector.teichmuller p epsRoot ^ i - 1) := by
    simp [xi]
  rw [h_sum, tau]
  exact Finset.dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one _ i

/-- `τ` divides `ξ - p * b` for some `b` in `A_inf` (namely `b = 1`): `ξ` lies in the ideal
`(p, τ)`. -/
lemma exists_tau_dvd_xi_sub_p_mul : ∃ b : Ainf, tau ∣ xi - p * b :=
  ⟨1, by simpa using tau_dvd_xi_sub_p⟩

/-! ### `A_inf ∩ y B⁺ = y A_inf`: reduction modulo `(y, p ^ n)` extends to `Amax` -/

/-! ### Approximation by `A_inf` and the kernel of `θ` on `B⁺` -/

/-- Let `p` be a prime (`ThePrime p`) and `B⁺ = A[1/p]`, where `A` is the period ring `Amax`. For
`y` in `B⁺` and natural numbers `k`, `n` there are `m`, an element `a` of `A_inf` and an element `w`
of the image `amaxImage` of `A` in `B⁺` with `p ^ m * y = a + p ^ (m + k) * μ ^ n * w`, where
`μ = [ε] - 1`. -/
lemma BPlus.exists_Ainf_approx (y : BPlus) (k n : ℕ) :
    ∃ (m : ℕ) (a : Ainf), ∃ w ∈ amaxImage, p ^ m * y = (a : BPlus) + p ^ (m + k) * mu ^ n * w := by
  obtain ⟨m, b, hb⟩ : ∃ (m : ℕ) (b : Amax), p ^ m * y = (b : BPlus) := y.exists_p_pow_mul_eq_amax
  obtain ⟨d, c, w, hw⟩ : ∃ (d : ℕ) (c : Ainf) (w : Amax),
      (c : Amax) = p ^ d * (b - p ^ (m + k + n + n) * w) :=
    b.exists_algebraMap_eq_p_pow_mul_sub (m + k + n + n)
  -- Split the error term twice, to gain the factor `τⁿ ξⁿ = μⁿ` at the price of `p²ⁿ`.
  obtain ⟨a, z, hz⟩ : ∃ (a : Ainf) (z : Amax), p ^ n * w = a + tau ^ n * z :=
    w.exists_p_pow_mul_eq_add exists_tau_dvd_xi_sub_p_mul n
  obtain ⟨a', z', hz'⟩ : ∃ (a' : Ainf) (z' : Amax), p ^ n * z = a' + xi ^ n * z' :=
    z.exists_p_pow_mul_eq_add ⟨0, by simp⟩ n
  have h_mu : (mu : Amax) = xi * tau := by rw [← xi_mul_tau, algebraMap.coe_mul]
  have h_w : p ^ (n + n) * w = p ^ n * a + tau ^ n * a' + mu ^ n * z' :=
    calc p ^ (n + n) * w = p ^ n * (p ^ n * w) := by ring
      _ = p ^ n * a + tau ^ n * (p ^ n * z) := by
        rw [hz]
        ring
      _ = p ^ n * a + tau ^ n * a' + mu ^ n * z' := by
        rw [hz', h_mu]
        ring
  -- Substitute this into `pᵈ b = c + p ^ (d + m + k) * (p²ⁿ w)` and map to `BPlus`.
  have h_b : p ^ d * b =
      c + p ^ (d + m + k) * (p ^ n * a + tau ^ n * a') + p ^ (d + m + k) * mu ^ n * z' := by
    linear_combination -hw + (p : Amax) ^ (d + m + k) * h_w
  refine ⟨d + m, c + p ^ (d + m + k) * (p ^ n * a + tau ^ n * a'), (z' : BPlus), ⟨z', rfl⟩, ?_⟩
  rw [pow_add, mul_assoc, hb]
  simpa [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap Amax BPlus) h_b

/-- For `a` in `A_inf` and every `j`, applying the Frobenius `φ` (`frobEnd`) `j` times to the image
of `a` in the period ring `B⁺ = Amax[1/p]` gives the image of `φ^j a`. Here `Amax` is Colmez's
`A_max`, the p-adic completion of `A_inf[X]/(pX − ξ)`, and `A_inf` maps to `B⁺` through `Amax`. -/
@[simp]
lemma BPlus.iterate_frobEnd_algebraMap (j : ℕ) : frobEnd^[j] (a : BPlus) = frobEnd^[j] a := by
  induction j generalizing a with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply, iterate_succ_apply, frobEnd_algebraMap, ih]

/-- Let `ν` be in `A_inf` and `s : ℕ → ℕ`, and suppose `ν` divides every `a` in `A_inf` with
`θ (φ^[s j] a) = 0` for all `j`, where `φ` is the Frobenius. Then `ν` divides in `B⁺` every `y`
with `θ (φ^[s j] y) = 0` for all `j`. -/
lemma BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero (y : BPlus) {ν : Ainf} {s : ℕ → ℕ}
    (hν : ∀ {a : Ainf}, (∀ j : ℕ, theta (frobEnd^[s j] a) = 0) → ν ∣ a)
    (hθ : ∀ j : ℕ, thetaBPlus (frobEnd^[s j] y) = 0) :
    ↑ν ∣ y := by
  -- Write `pⁿ y = a + pⁿ μ z`. All `θ φ^(s j)` kill `μ`, so `a` passes the same test as `y`.
  obtain ⟨n, a, z, -, hy⟩ :
      ∃ (n : ℕ) (a : Ainf), ∃ z ∈ amaxImage, p ^ n * y = a + p ^ n * mu * z := by
    simpa using y.exists_Ainf_approx 0 1
  have hθ_mu : ∀ j : ℕ, theta (frobEnd^[s j] mu) = 0 := by simp
  have hμ : ν ∣ mu := hν hθ_mu
  have ha : ν ∣ a := by
    refine hν fun j ↦ ?_
    have h_eq : thetaBPlus (frobEnd^[s j] (a + p ^ n * mu * z : BPlus)) =
        thetaBPlus (frobEnd^[s j] (p ^ n * y)) := by
      rw [hy]
    simpa [hθ, iterate_frobEnd_algebraMap] using h_eq
  have h_dvd_p_pow_mul : (ν : BPlus) ∣ p ^ n * y := by
    rw [hy]
    exact dvd_add (map_dvd (algebraMap Ainf BPlus) ha)
      (((map_dvd (algebraMap Ainf BPlus) hμ).mul_left _).mul_right _)
  -- `p` is a unit of `BPlus`.
  have hp_unit : IsUnit ((p : BPlus) ^ n) := BPlus.isUnit_p.pow n
  rwa [hp_unit.dvd_mul_left] at h_dvd_p_pow_mul

/-- For `y` in `B⁺`, `θ y = 0` if and only if `ξ` divides `y` in `B⁺`; that is, the kernel of
`θ : B⁺ → ℂ_p` is `ξ B⁺`. -/
@[local simp ←]
lemma thetaBPlus_eq_zero_iff : thetaBPlus y = 0 ↔ ↑xi ∣ y := by
  constructor
  · intro hy
    -- On `A_inf` the kernel of `θ` is generated by `ξ`. This passes to `B⁺` by
    -- `dvd_of_thetaBPlus_frobEnd_eq_zero` with no Frobenius twist, that is, for `s = 0`.
    refine y.dvd_of_thetaBPlus_frobEnd_eq_zero (s := 0) (fun {a} ha ↦ ?_) fun _ ↦ hy
    have h_theta : theta a = 0 := ha 0
    exact theta_eq_zero_iff_xi_dvd.mp h_theta
  · rintro ⟨c, rfl⟩
    simp [theta_xi]

/-- Let `a ∈ A_inf`. An element `y` of `B⁺` divisible by `(ξ - p a) ^ n` for every `n` is zero. -/
lemma BPlus.eq_zero_of_forall_pow_dvd (a : Ainf)
    (h_pow_dvd : ∀ n : ℕ, algebraMap Ainf BPlus (xi - p * a) ^ n ∣ y) :
    y = 0 := by
  -- Write `p ^ n * y = p ^ k * c` with `c` in `A = Amax` not divisible by `p`. As
  -- `ξ - p a = p (X - a)`, all powers of `X - a` divide `c`, hence its nonzero image in the
  -- polynomial ring `A / p`: absurd.
  by_contra hy
  obtain ⟨n, b, hb⟩ := y.exists_p_pow_mul_eq_amax
  have hb_ne : b ≠ 0 := by
    rintro rfl
    have h_zero : (p : BPlus) ^ n * y = 0 := by rwa [algebraMap.coe_zero] at hb
    exact hy ((BPlus.isUnit_p.pow n).mul_right_eq_zero.mp h_zero)
  have h_not_dvd : ¬∀ m : ℕ, (p : Amax) ^ m ∣ b := mt Adic.eq_zero_of_forall_pow_dvd hb_ne
  obtain ⟨k, c, rfl, hc⟩ := exists_eq_pow_mul_of_not_forall_dvd _ b h_not_dvd
  -- `F : A → (A_inf / (p, ξ))[X]` has kernel `p A` and sends `P (ξ / p)` to the reduction of `P`
  obtain ⟨F, hF, hF_ker⟩ := Amax.exists_reduction_mod_p (p := p)
  -- divisibility holds in `BPlus`, where `p` is a unit
  have h_loc (m : ℕ) : algebraMap Amax BPlus (aeval Amax.xiDivP ((.X - C a) ^ m)) ∣ ↑c := by
    have h_dvd : algebraMap Ainf BPlus (xi - p * a) ^ m ∣ y := h_pow_dvd m
    grw [algebraMap_apply _ Amax, Dvd.intro_left _ hb] at h_dvd
    simpa [← mul_sub, mul_pow, IsUnit.pow] using h_dvd
  -- the quotient lies in `A`, since `(X - a) ^ m` is monic (`Amax.p_pow_dvd_of_dvd_aeval_mul`)
  have h_int (m : ℕ) : aeval Amax.xiDivP ((.X - C a) ^ m) ∣ c := by
    -- `hw : c = (X - a) ^ m * w` in `B⁺`
    obtain ⟨w, hw⟩ := h_loc m
    obtain ⟨l, d, hd⟩ := w.exists_p_pow_mul_eq_amax
    have h_mul_eq : aeval Amax.xiDivP ((.X - C a) ^ m) * d = p.cast ^ l * c := by
      apply injective_Amax_BPlus
      calc ((aeval Amax.xiDivP ((.X - C a) ^ m) * d : Amax) : BPlus)
          = algebraMap Amax BPlus (aeval Amax.xiDivP ((.X - C a) ^ m)) * (p ^ l * w) := by
            rw [algebraMap.coe_mul, ← hd]
        _ = p ^ l * c := by
            rw [hw]
            ring
        _ = ((p.cast ^ l * c : Amax) : BPlus) := by
            push_cast
            rfl
    obtain ⟨e, he⟩ : (p : Amax) ^ l ∣ d :=
      d.p_pow_dvd_of_dvd_aeval_mul ((monic_X_sub_C a).pow m) l ⟨c, h_mul_eq⟩
    have hw_eq : w = (e : BPlus) := by
      have h_mul : (p : BPlus) ^ l * w = (p : BPlus) ^ l * e := by
        rw [hd, he]
        push_cast
        rfl
      exact (BPlus.isUnit_p.pow l).mul_left_cancel h_mul
    refine ⟨e, injective_Amax_BPlus ?_⟩
    show (c : BPlus) = ((aeval Amax.xiDivP ((.X - C a) ^ m) * e : Amax) : BPlus)
    rw [hw, hw_eq, algebraMap.coe_mul]
  -- a nonzero polynomial is not divisible by `X - a` to its root multiplicity plus one
  have hFc_ne : F c ≠ 0 := fun h_zero ↦ hc ((hF_ker c).mpr h_zero)
  set r : ℕ := rootMultiplicity (Ideal.Quotient.mk (span {(p : Ainf), xi}) a) (F c) + 1
  have h_map : F (aeval Amax.xiDivP ((.X - C a) ^ r)) ∣ F c := map_dvd F (h_int r)
  rw [hF] at h_map
  have h_dvd_F : (Polynomial.X - C (Ideal.Quotient.mk (span {(p : Ainf), xi}) a)) ^ r ∣ F c := by
    simpa using h_map
  exact pow_rootMultiplicity_not_dvd hFc_ne _ h_dvd_F

-- The module `Ainf` is given explicitly in `IsHausdorff.eq_iff_smodEq`, so that the separatedness
-- used is that of `Ainf`, not of `Amax`.
open scoped _root_.Classical in
instance instFaithfulSMulAinfBPlus : FaithfulSMul Ainf BPlus := by
  refine .of_injective (ofId Ainf BPlus) (injective_Amax_BPlus.comp ?_)
  -- elements with the same image in `Amax` agree modulo every `(p, ξ) ^ m`
  -- (`mem_span_pow_of_p_pow_dvd`), and `Ainf` is `(p, ξ)`-adically separated
  simp_all [Injective, IsHausdorff.eq_iff_smodEq (I := span {↑p, xi}) (M := Ainf),
    mem_span_pow_of_p_pow_dvd, SModEq.sub_mem]

open scoped _root_.Classical in
/-- The isomorphism of `ℚ_p`-algebras `B⁺ ⧸ span {ξ} ≃ₐ[ℚ_[p]] ℂ_[p]` induced by the surjective
map `θ : B⁺ → ℂ_p`, whose kernel is generated by `ξ`. -/
def thetaEquiv :=
  (quotientEquivAlgOfEq ℚ_[p] (by aesop (add simp mem_span_singleton) : span {↑xi} = _)).trans
    (quotientKerAlgEquivOfSurjective thetaBPlus_surjective)

/-- The ring homomorphism `θ` from `B_dR⁺` to `ℂ_p`: the projection to `B⁺ / ξ B⁺` followed by
the isomorphism `thetaEquiv` of that quotient with `ℂ_p`. -/
def thetaBdR : BdRPlus →ₐ[ℚ_[p]] ℂ_[p] :=
  AlgHom.comp thetaEquiv ⟨(AdicCompletion.evalOneₐ (span {(algebraMap Ainf BPlus) xi})).toRingHom,
    by tauto⟩

/-- On `B⁺`, `θ` of `B_dR⁺` is `θ` of `B⁺`. -/
@[simp]
lemma thetaBdR_algebraMap_BPlus : thetaBdR y = thetaBPlus y := (rfl)

/-- On `A_inf`, `θ` of `B_dR⁺` is Fontaine's `θ` followed by the inclusion of `O_C` into `ℂ_p`. -/
@[simp]
lemma thetaBdR_ainf : thetaBdR a = (theta a).val := thetaBPlus_ainf a

/-- For `y` in `B⁺` and a natural number `n`, `ξ ^ n` divides the image of `y` in `B_dR⁺` if and
only if `ξ ^ n` divides `y` in `B⁺`. -/
lemma BdRPlus.xi_pow_dvd_iff {n : ℕ} : (xi : BdRPlus) ^ n ∣ y ↔ (xi : BPlus) ^ n ∣ y :=
  pow_dvd_iff (y := y)

open _root_.GRHReadable.New.Period.BdRPlus

/-- Every element of `B_dR⁺` is congruent modulo `ξ ^ n` to an element of `B⁺`. -/
lemma BdRPlus.exists_xi_pow_dvd_sub (x : BdRPlus) (n : ℕ) :
    ∃ y : BPlus, (xi : BdRPlus) ^ n ∣ x - y :=
  Adic.exists_approx x n

/-- For every `x` in `B_dR⁺` and every natural number `n` there are a natural number `m` and `r`
in `A_inf` such that `ξ ^ n` divides `p ^ m * x - r` in `B_dR⁺`. -/
lemma BdRPlus.exists_Ainf_approx (x : BdRPlus) (n : ℕ) :
    ∃ m : ℕ, ∃ r : Ainf, (xi : BdRPlus) ^ n ∣ p ^ m * x - r := by
  -- approximate `x` by `z ∈ BPlus`, and `p ^ m * z` by `a` modulo `μ ^ n = (ξ τ) ^ n`
  -- `hz : x - z = ξ ^ n * c`
  obtain ⟨z, c, hz⟩ := x.exists_xi_pow_dvd_sub n
  obtain ⟨m, a, v, -, ha⟩ : ∃ (m : ℕ) (a : Ainf), ∃ v ∈ amaxImage,
      p ^ m * z = a + p ^ m * mu ^ n * v := by
    simpa using z.exists_Ainf_approx 0 n
  refine ⟨m, a, ?_⟩
  -- in `B_dR⁺`, `p ^ m z = a + p ^ m ξ ^ n τ ^ n v`, as `μ = ξ τ`
  have h_z : (p : BdRPlus) ^ m * z = a + p ^ m * (xi ^ n * tau ^ n) * v := by
    simpa [← xi_mul_tau, mul_pow, ← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap BPlus BdRPlus) ha
  -- so `p ^ m x - a = p ^ m (x - z) + p ^ m μ ^ n v`, and `ξ ^ n` divides `x - z`
  have h_eq : (p : BdRPlus) ^ m * x - a = xi ^ n * (p ^ m * c + p ^ m * tau ^ n * v) := by
    linear_combination (p : BdRPlus) ^ m * hz + h_z
  rw [h_eq]
  exact dvd_mul_right _ _

/-- For `x` in `B_dR⁺`, `θ x = 0` if and only if `ξ` divides `x`: the kernel of
`θ : B_dR⁺ → ℂ_p` is `ξ B_dR⁺`. -/
@[local simp ←]
lemma thetaBdR_eq_zero_iff : thetaBdR x = 0 ↔ ↑xi ∣ x := by
  -- `x = y + ξ c` with `y ∈ B⁺`; both sides of the statement for `x` are those for `y`, and there
  -- the statement is `thetaBPlus_eq_zero_iff`
  -- `hc : x - y = ξ ^ 1 * c`
  obtain ⟨y, c, hc⟩ := x.exists_xi_pow_dvd_sub 1
  have hx : x = y + xi * c := by linear_combination hc
  have h_theta : thetaBdR x = thetaBPlus y := by simp [hx, theta_xi]
  have h_dvd_y : (xi : BdRPlus) ∣ y ↔ (xi : BPlus) ∣ y := by
    simpa only [pow_one] using xi_pow_dvd_iff (y := y) (n := 1)
  have h_dvd : (xi : BdRPlus) ∣ x ↔ (xi : BPlus) ∣ y := by
    rw [hx, dvd_add_left (dvd_mul_right _ _), h_dvd_y]
  rw [h_theta, h_dvd, thetaBPlus_eq_zero_iff]

/-- An element `x` of `B_dR⁺` is a unit if and only if `θ x ≠ 0`. -/
@[simp]
lemma BdRPlus.isUnit_iff : IsUnit x ↔ thetaBdR x ≠ 0 := by
  constructor
  · intro hx_unit
    exact (hx_unit.map thetaBdR).ne_zero
  · intro hx
    -- if `θ b = (θ x)⁻¹`, then `x * b ≡ 1` modulo `ξ`; by `ξ`-adic completeness `x * b` is a unit
    obtain ⟨b, hb⟩ : ∃ b : BPlus, thetaBPlus b = (thetaBdR x)⁻¹ := thetaBPlus_surjective _
    have h_theta : thetaBdR (x * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, thetaBdR_algebraMap_BPlus, hb, mul_inv_cancel₀ hx, sub_self]
    have h_dvd : (xi : BdRPlus) ∣ x * b - 1 := thetaBdR_eq_zero_iff.mp h_theta
    -- The `ξ`-adic completeness of `B_dR⁺` is given explicitly.
    have h_unit : IsUnit (x * b) :=
      @isUnit_of_dvd_sub _ _ _ _ _ isAdicComplete isUnit_one h_dvd
    exact isUnit_of_mul_isUnit_left h_unit

/-- Every nonzero element of `B_dR⁺` is a power of `ξ` times a unit. -/
lemma BdRPlus.exists_associated_xi_pow (hx : x ≠ 0) : ∃ n : ℕ, Associated (xi ^ n : BdRPlus) x := by
  -- `x = ξ ^ n * u` with `ξ ∤ u`, that is, `θ u ≠ 0`: so `u` is a unit
  have h_not_dvd : ¬∀ m : ℕ, (xi : BdRPlus) ^ m ∣ x :=
    fun h_all ↦ hx (Adic.eq_zero_of_forall_pow_dvd h_all)
  obtain ⟨n, u, rfl, hu⟩ := exists_eq_pow_mul_of_not_forall_dvd (xi : BdRPlus) x h_not_dvd
  have hu_unit : IsUnit u := by
    rw [isUnit_iff, Ne, thetaBdR_eq_zero_iff]
    exact hu
  exact ⟨n, associated_mul_unit_right _ _ hu_unit⟩

open scoped _root_.Classical in
instance instFaithfulSMulBdRPlusOfBPlus [FaithfulSMul R BPlus] : FaithfulSMul R BdRPlus := by
  -- an element of `BPlus` that vanishes in `BdRPlus` is divisible by all powers of `ξ`
  refine .of_injective (toAlgHom R BPlus BdRPlus) ((injective_iff_map_eq_zero _).2 fun y hy ↦ ?_)
  apply BPlus.eq_zero_of_forall_pow_dvd 0
  intro n
  have hy_zero : (y : BdRPlus) = 0 := by simpa using hy
  have h_dvd : (xi : BdRPlus) ^ n ∣ y := by
    rw [hy_zero]
    exact dvd_zero _
  simpa using xi_pow_dvd_iff.mp h_dvd

/-! ### `B_dR⁺` is a discrete valuation ring; the period rings are domains -/

/-- The element `ξ` is prime in `B_dR⁺`. -/
lemma BdRPlus.prime_xi : Prime (xi : BdRPlus) := by
  simp [Prime, Ainf.prime_xi.ne_zero, -isUnit_map_iff]

instance instIsDomainBdRPlus : IsDomain BdRPlus := by
  have h_nontrivial : Nontrivial BdRPlus := ⟨xi, 0, prime_xi.ne_zero⟩
  -- nonzero `x`, `y` are associated to powers of `ξ`, so `x * y` is too, and `ξ` is not nilpotent
  have h_noZeroDivisors : NoZeroDivisors BdRPlus := by
    refine ⟨?_⟩
    by_contra! ⟨x, y, hxy, hx, hy⟩
    obtain ⟨m, hm⟩ := exists_associated_xi_pow hx
    obtain ⟨n, hn⟩ := exists_associated_xi_pow hy
    have h_assoc : Associated ((xi : BdRPlus) ^ m * xi ^ n) (x * y) := hm.mul_mul hn
    -- `A_inf → B_dR⁺` is injective, and `ξ ≠ 0` in the domain `A_inf`
    simp [hxy, ← map_pow, ← map_mul, Ainf.prime_xi.ne_zero] at h_assoc
  exact NoZeroDivisors.to_isDomain _

end New.Period

end BdRPlus

/-! ## The contraction lemma -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.DeRhamPeriods
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The cyclotomic action on μ, the period t, and the de Rham field B_dR

This file studies the Galois and Frobenius actions on Fontaine's period rings for `ℂ_[p]`. We write
A_inf = `New.Period.Ainf` (Witt vectors of `OFlat`, the tilt of the integers of `ℂ_[p]`),
ε = `New.Period.epsTilt` (a compatible system of `p`-power roots of unity in the tilt), μ = [ε] − 1,
ξ for the generator of the kernel of θ, φ for Frobenius (`New.Period.frobEnd`) and χ for the
cyclotomic character `New.cyclotomicGp`. Let B_dR⁺ = `New.Period.BdRPlus`, the ξ-adic completion of
B⁺ = `New.Period.BPlus`. The fraction field B_dR of B_dR⁺ contains B = B⁺[1/μ] and Q̄_p
equivariantly.

## Main definitions and results

* `New.Lift.mu_sq_dvd_smul_mu_sub`: in `New.Period.Ainf`, the Witt vectors of the tilt of the
  integers of `ℂ_[p]`, an element `g` of the Galois group `New.Gp p` sends `μ = [ε] - 1` to `χ(g) μ`
  modulo `μ ^ 2`. Here `ε` is `New.Period.epsTilt` and `χ` is the cyclotomic character. The
  divisibility `μ ^ 2 ∣ g μ - χ(g) μ` holds in `A_inf` itself; the proof checks it modulo every
  power of the ideal `(p, ξ)`, where `ξ` generates the kernel of Fontaine's map `θ`.
* `New.Period.exists_tPeriod`: some unit multiple `t` of `p μ` has `φ t = p t` and `g t = χ(g) t`.
* `New.Period.BdR`: the fraction field of B_dR⁺; G_p acts on it and B embeds in it equivariantly.
* An embedding of Q̄_p in B_dR⁺, got by lifting along θ since Q̄_p is formally étale over ℚ_p;
  `New.Period.thetaBdR_algebraMap_padicAlgCl` says it is a section of θ,
  `New.Period.BdR.smul_algebraMap_padicAlgCl` that it is G_p-equivariant.
* `New.Period.Bmax.fundamental_sequence_surjective`: (φ − 1, inclusion) maps B onto
  B × B_dR / B_dR⁺, the surjectivity in the fundamental exact sequence.

Notions from other files:
* `New.Period.Amax`: The ring A, the p-adic completion of A_inf[ξ/p]; B⁺ = A[1/p].
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = Σ_{0 ≤ i < p} [ε^{1/p}]^i of A_inf; ξτ = μ and φ(τ) = μ.

## Relation to the literature

Known result: Fontaine's period rings and the fundamental exact sequence. Here Colmez's B_max
replaces B_cris and the period t is built without logarithms. The part of Fontaine's regularity that
is used, namely that the invariants of the fraction field of B already lie in B, is proved in
`Lib.PadicHodge.Crystalline.Regularity` (`New.Period.fontaine_regularity`). Source: P. Colmez,
Théorie d'Iwasawa des représentations de de Rham d'un corps local, Ann. of Math. 148 (1998),
III.2-III.3; J.-M. Fontaine, Le corps des périodes p-adiques, Astérisque 223 (1994); X. Caruso, An
introduction to p-adic period rings (2019), §3.
-/

noncomputable section

/-! ## The action of G_p on μ modulo μ² -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.SModEq _root_.GRHReadable.New.Period.Ainf

variable {p : ℕ} [ThePrime p]

@[simp]
lemma iterate_frobEnd_teichmuller (x : OFlat) (n : ℕ) :
    frobEnd^[n] (teichmuller p x) = teichmuller p x ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ, pow_mul]

/-- If `ξ` divides `x - y` in `A_inf`, then `x ^ p ^ m - y ^ p ^ m` lies in the `m`-th power of the
ideal `(p, ξ)`. -/
lemma pow_p_pow_sub_mem_of_xi_dvd {x y : Ainf} (h_xi_dvd : xi ∣ x - y) (m : ℕ) :
    x ^ p ^ m - y ^ p ^ m ∈ span {↑p, xi} ^ m := by
  have h_mod : x ≡ y [SMOD span {(p : Ainf), xi}] :=
    SModEq.sub_mem.mpr (mem_of_dvd _ h_xi_dvd (subset_span (by simp)))
  have h_pow : x ^ p ^ m ≡ y ^ p ^ m [SMOD span {↑p, xi} ^ (m + 1)] :=
    pow_pow_add_one (subset_span (by simp)) h_mod m
  exact Ideal.pow_le_pow_right m.le_succ (SModEq.sub_mem.mp h_pow)

end New.Lift

namespace New.Period

/-!
## The period t with φt = pt and gt = χ(g)t

The period is constructed without logarithms, in `New.Period.Amax`, the `p`-adic completion of
`A_inf[ξ / p]`.
-/

/-!
## The field B_dR, the embedding of Q̄_p, and the fundamental sequence

The de Rham period field and its relation to the crystalline ring. Notation:
B⁺ = `New.Period.BPlus`, B = B⁺[1/μ] = `New.Period.Bmax`, B_dR⁺ = `New.Period.BdRPlus` (the ξ-adic
completion of B⁺), with θ : B_dR⁺ → ℂ_p (`New.Period.thetaBdR`) and the Frobenius φ on B
(`New.Period.frobEnd`).
-/

section BdR

open _root_.GRHReadable.Ideal _root_.Ideal _root_.MulSemiringAction _root_.nonZeroDivisors _root_.AdicCompletion _root_.IsLocalization _root_.IsLocalization.Away _root_.GRHReadable.New.Period.BdRPlus _root_.GRHReadable.New.Period.Amax _root_.Algebra _root_.Ideal.Algebra _root_.Algebra.FormallySmooth _root_.IsScalarTower _root_.GRHReadable.New.Period.BPlus _root_.NeZero _root_.IsFractionRing _root_.Ideal.IsFractionRing _root_.algebraMap

variable {p : ℕ} [ThePrime p]
  {R : Type*} [CommRing R] [SMul (Gp p) R] [Algebra R BPlus] [SMulDistribClass (Gp p) R BPlus]
  {S : Type*} [CommRing S] [SMul R S]

/-! ### The Galois action on B_dR⁺ and the field B_dR -/

/-- `G_p` acts on `B_dR⁺`. -/
instance actBdRPlus : MulSemiringAction (Gp p) BdRPlus := by
  -- `g` keeps the ideal `(ξ) = ker θ` of `BPlus`, so it extends to the completion.
  apply actionOfHoms _ fun g ↦
    adicMap (toRingHom _ _ g) (by simp [mem_span_singleton, ↓← thetaBPlus_eq_zero_iff])
  -- The two laws are checked on classes of Cauchy sequences, modulo each power of `ξ`.
  · exact DFunLike.ext' (map_ext _ fun x ↦ ext_evalₐ (by simp))
  · exact fun a b ↦ DFunLike.ext' (map_ext _ fun x ↦ ext_evalₐ (by simp [mul_smul]))

instance instSMulDistribClassGpBdRPlus : SMulDistribClass (Gp p) R BdRPlus :=
  smulDistribClass_of_tower fun _ : BPlus ↦ by apply adicMap_algebraMap

/-- The de Rham period field B_dR, defined as the fraction field of the ring B_dR⁺. -/
@[instance_reducible]
def BdR : Type := FractionRing BdRPlus
  deriving Field

variable [Algebra R BdRPlus] [Algebra S BdRPlus] [IsScalarTower R S BdRPlus]
  [FaithfulSMul R BdRPlus] in
deriving instance Algebra R, IsScalarTower R S, IsFractionRing BdRPlus, FaithfulSMul R for @BdR p _

/-- `G_p` acts on `B_dR`. -/
instance actBdR : MulSemiringAction (Gp p) BdR := mulSemiringAction _ BdRPlus _

instance instSMulDistribClassGpBdR : SMulDistribClass (Gp p) R BdR := smulDistribClass_of_tower fun _ : BdRPlus ↦ by simp

attribute [local instance] FormallyEtale.of_isSeparable

/-- The embedding of `Q̄_p` in `B_dR⁺`: `Q̄_p` is formally étale over `ℚ_p`, so its map to
`B⁺/ξ ≃ ℂ_p` lifts to the `ξ`-adic completion `B_dR⁺`. -/
instance instAlgebraPadicAlgClBdRPlus : Algebra (PadicAlgCl p) BdRPlus :=
  (Exists.choose
    (exists_adicCompletionEvalOneₐ_comp_eq (thetaEquiv.symm.toAlgHom.comp (algHom ..))) :
    _ →ₐ[ℚ_[p]] BdRPlus).toAlgebra

/-! ### θ, the embedding of Q̄_p, and the fundamental sequence -/

/-- For x in Q̄_p, the map θ: B_dR⁺ → ℂ_p sends the image of x in B_dR⁺ to x itself, viewed in
ℂ_p. -/
@[simp]
lemma thetaBdR_algebraMap_padicAlgCl (x : PadicAlgCl p) : thetaBdR x = .coe' x :=
  thetaEquiv.eq_symm_apply.mp
    (AlgHom.congr_fun (exists_adicCompletionEvalOneₐ_comp_eq _).choose_spec x)

@[simp]
lemma thetaBdR_smul (g : Gp p) (x : BdRPlus) : thetaBdR (g • x) = g • thetaBdR x := by
  -- Modulo `xi`, which `thetaBdR` kills, `p ^ n * x` is an element `r` of `Ainf`, and on `Ainf` the
  -- map is equivariant. So both sides agree after multiplying by `p ^ n`.
  obtain ⟨n, r, c, h_approx⟩ := x.exists_Ainf_approx 1
  have h_left : p ^ n * thetaBdR (g • x) = g • thetaBdR r := by
    simpa [smul_sub, sub_eq_zero] using congrArg (fun y : BdRPlus ↦ thetaBdR (g • y)) h_approx
  have h_right : p ^ n * g • thetaBdR x = g • thetaBdR r := by
    simpa [smul_sub, sub_eq_zero] using congrArg (fun y : BdRPlus ↦ g • thetaBdR y) h_approx
  simpa [ne] using h_left.trans h_right.symm

/-- The embedding of Q̄_p in B_dR is G_p-equivariant: g applied to the image of x is the image of
g(x).

This is the G_p-equivariance of the embedding of Q̄_p in B_dR^+ (Caruso; Brinon–Conrad), stated
after passing to the field B_dR. -/
@[simp]
lemma BdR.smul_algebraMap_padicAlgCl (g : Gp p) (x : PadicAlgCl p) : g • (x : BdR) = g x := by
  -- The action of `g` on `BdR` is a `ℚ_[p]`-algebra map, so it restricts to some endomorphism `σ`
  -- of the normal extension `PadicAlgCl p`.
  let act : BdR (p := p) →ₐ[ℚ_[p]] BdR :=
    (toAlgHom ℤ_[p] BdR g).extendScalarsOfIsLocalization ℚ_[p] ℤ_[p]⁰
  let σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p := act.restrictNormal (PadicAlgCl p)
  have hσ : (σ x : BdR) = g • (x : BdR) := act.restrictNormal_commutes _ x
  -- This holds already in `BdRPlus`; applying the equivariant map `thetaBdR` gives `σ x = g x`.
  have h_tower : g • ((x : BdRPlus) : BdR) = ((g • (x : BdRPlus) : BdRPlus) : BdR) :=
    smul_algebraMap_eq_algebraMap_smul g (x : BdRPlus)
  have hσ_plus : (σ x : BdRPlus) = g • (x : BdRPlus) := coe_inj.mp (hσ.trans h_tower)
  have hσ_eq : σ x = g x := by simpa using congrArg thetaBdR hσ_plus
  rw [← hσ, hσ_eq]

end BdR

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Charts
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.OC end GRHReadable.New.OC
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.OC end GRHReadable.New.Period.OC
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

/-- The subring of the x with x^{p^f} = x in O^♭ = `OFlat`, the tilt of the integers of ℂ_p; it is
a field with p^f elements. -/
def flatFq : Subring OFlat := (iterateFrobenius OFlat p f).eqLocus (RingHom.id OFlat)

/-- The subring `flatFq f` of the x in `OFlat` (O^♭, the tilt of the integers of ℂ_p) with
x^{p^f} = x has p^f elements. -/
@[simp]
lemma card_flatFq : Nat.card (flatFq f) = p ^ f.val := open _root_.GRHReadable.Polynomial _root_.Polynomial in by
  -- The elements of `flatFq f` are the roots of the separable polynomial `X ^ p ^ f - X`, which
  -- splits over `OFlat`: its roots in the algebraically closed fraction field `CFlat` are integral
  -- over `OFlat`, hence lie in `OFlat` (`OFlat.isAbsIntegrallyClosed`).
  let P : Polynomial OFlat := Polynomial.X ^ p ^ f.val - Polynomial.X
  have h_monic : P.IsMonicOfDegree (p ^ f.val) :=
    (isMonicOfDegree_X_pow OFlat (p ^ f.val)).sub (by simp [elim])
  have h_nodup : P.roots.Nodup := nodup_roots (galois_poly_separable p _ (by simp))
  have h_inj : Function.Injective (algebraMap OFlat CFlat) := IsFractionRing.injective OFlat CFlat
  have h_integral (x : CFlat) (hx : x ∈ (P.map (algebraMap OFlat CFlat)).roots) :
      IsIntegral OFlat x :=
    ⟨P, h_monic.monic, (mem_roots_map_of_injective h_inj h_monic.ne_zero).mp hx⟩
  have h_splits : P.Splits := (IsAlgClosed.splits _).of_splits_map_of_injective h_inj
    fun x hx ↦ OFlat.isAbsIntegrallyClosed.mem_range_of_isIntegralElem (h_integral x hx)
  have h_mem (x : OFlat) : x ∈ P.roots ↔ x ∈ flatFq f := by
    aesop (add simp [h_monic.ne_zero, sub_eq_zero, P])
  calc Nat.card (flatFq f) = P.roots.card := Nat.subtype_card ⟨P.roots, h_nodup⟩ h_mem
    _ = P.natDegree := h_splits.natDegree_eq_card_roots.symm
    _ = p ^ f.val := h_monic.natDegree_eq

instance instFiniteSubtypeOFlatMemSubringFlatFq : Finite (flatFq f) := Nat.finite_of_card_ne_zero (by simp [NeZero.ne])

instance instFieldSubtypeOFlatMemSubringFlatFq : Field (flatFq f) := (Finite.isField_of_domain _).toField

/-- The ring Λ = W(k) of p-typical Witt vectors over the field k of elements x of O^♭ with
x^{p^f} = x. -/
@[reducible]
def WittFq : Type := WittVector p (flatFq f)
  deriving CommRing

instance instAlgebraWittFqAinf : Algebra (WittFq f) Ainf := inferInstance

/-! ### Charts and their existence -/

/-- A chart is a Λ-algebra map Λ[[X]] → A_inf, with Λ = W(F_{p^f}) = `WittFq f`. It sends X to a
non-unit Teichmüller lift z = [ϖ^♭], where ϖ^♭ is the field `varpiFlat`, and it sends a series
X^e A + p, with A a unit, to ξ times a unit. -/
structure Chart where
  /-- The positive integer `f`: the constants are `Λ = WittFq f`, the Witt vectors of the field
  with `p ^ f` elements. -/
  f : ℕ+
  /-- The map of `Λ`-algebras `Λ⟦X⟧ → A_inf`, `Λ = WittFq f`; the image of `X` is called
  `z`. -/
  seriesMap : (WittFq f)⟦X⟧ →ₐ[WittFq f] Ainf
  /-- The unit power series `A` that multiplies `X ^ e` in `X ^ e * A + p`. -/
  unitSeries : (WittFq f)⟦X⟧ˣ
  /-- `z` is not a unit of `A_inf`. -/
  not_isUnit_z : ¬IsUnit (seriesMap X)
  /-- The element `ϖ^♭` of `O^♭` whose Teichmüller lift is `z`. -/
  varpiFlat : OFlat
  /-- The exponent `e` of `X` in `X ^ e * A + p`. -/
  e : ℕ
  /-- The series `X ^ e * A + p` is sent to `ξ` times a unit of `A_inf`. -/
  associated_xi : Associated (seriesMap (X ^ e * Units.val unitSeries + p.cast)) xi
  /-- `z = [ϖ^♭]`. -/
  seriesMap_X : seriesMap X = teichmuller p varpiFlat

variable (c : Chart) {Γ : Type} [Group Γ]

/-- Reduction of the coordinates from `flatFq f` to the residue field of `OFlat` is injective on
Witt vectors. -/
lemma wittFq_map_residue_injective {f : ℕ+} :
    (WittVector.map ((residue OFlat).comp (flatFq f).subtype) :
      WittFq f → WittVector p (ResidueField OFlat)).Injective :=
  map_injective _ (RingHom.injective _)

namespace Chart

/-! ### The ring of a chart: a complete local Noetherian ring -/

/-- For a chart, the Λ-subalgebra S of A_inf that is the image of the chart's map Λ[[X]] →
A_inf. -/
def S : Subalgebra (WittFq c.f) Ainf := c.seriesMap.range

/-- For a chart, the image z of the variable X, as an element of S. -/
def z : c.S := ⟨c.seriesMap X, X, rfl⟩

/-- The exponent `e` of a chart is not zero. -/
instance instNeZeroNatE : NeZero c.e := by
  -- If `e = 0` then `A + p` evaluates to a unit, and so the prime `ξ` would be one.
  refine ⟨fun h_e_zero ↦ prime_xi.not_isUnit (c.associated_xi.isUnit ?_)⟩
  -- Without `-constantCoeff_apply`, simp turns `constantCoeff` into `coeff 0` and stops there.
  simp [h_e_zero, p_dvd_iff.mp, -constantCoeff_apply, isUnit_iff_isUnit_constantCoeff, IsUnit.map]

/-- For a chart there is `b` in A_inf with `z ∣ ξ - p * b`; so ξ lies in the ideal of A_inf
generated by p and z. -/
lemma exists_z_dvd_xi_sub_p_mul : ∃ b : Ainf, c.z.val ∣ xi - p * b := by
  -- `xi` is `(z ^ e * A + p) * b` for a unit `b`, and `e ≠ 0`.
  obtain ⟨b, hb⟩ := c.associated_xi
  exact ⟨b, by simp [← hb, add_mul, z, IsUnit.map, NeZero.ne]⟩

lemma not_p_dvd_z : ¬↑p ∣ c.z.val := by
  -- Otherwise `p` would divide `ξ - p * b`, hence `ξ`.
  intro h_dvd
  obtain ⟨b, hb⟩ := c.exists_z_dvd_xi_sub_p_mul
  simpa [dvd_sub_left] using h_dvd.trans hb

/-- The map Λ[[X]] → A_inf of a chart is injective. -/
lemma seriesMap_injective : Function.Injective c.seriesMap := by
  -- Write `F = X ^ n * G` with `n` the order of `F`. Then `G` evaluates to `0`. The reduction
  -- `toWittResidue` to the Witt vectors of the residue field of `OFlat` kills `z` and is injective
  -- on constants, so the constant term of `G` vanishes; hence `F = 0`.
  refine (injective_iff_map_eq_zero _).mpr fun F hF ↦ ?_
  have z_ne : c.seriesMap X ≠ 0 := fun h_zero ↦ c.not_p_dvd_z (by simp [z, h_zero])
  have hG : c.seriesMap F.divXPowOrder = 0 := by
    simpa [z_ne, hF] using congrArg c.seriesMap F.X_pow_order_mul_divXPowOrder
  have red_z : toWittResidue (c.seriesMap X) = 0 := by
    have h_nonunit : ¬IsUnit (c.seriesMap X) := c.not_isUnit_z
    ext (_ | n)
    · -- The first coordinate is the residue of `ϖ^♭`, which is not a unit.
      simp_all [seriesMap_X, toWittResidue, (residue_eq_zero_iff _).mpr,
        isUnit_iff_isUnit_constantCoeff]
    · -- The higher coordinates of a Teichmüller lift are zero.
      simp [seriesMap_X, toWittResidue]
  have red_const : toWittResidue
      (algebraMap (WittFq c.f) Ainf (PowerSeries.constantCoeff F.divXPowOrder)) = 0 := by
    simpa [hG, red_z, C_eq_algebraMap] using
      (congrArg (toWittResidue ∘ c.seriesMap) F.divXPowOrder.eq_X_mul_shift_add_const).symm
  exact constantCoeff_divXPowOrder_eq_zero_iff.mp
    (wittFq_map_residue_injective (red_const.trans (map_zero _).symm))

/-- For a chart, the Λ-algebra isomorphism from Λ[[X]] onto S given by the chart's map, which is
injective. -/
def seriesEquiv : (WittFq c.f)⟦X⟧ ≃ₐ[WittFq c.f] c.S :=
  AlgEquiv.ofInjective c.seriesMap c.seriesMap_injective

/-- For a chart, the image E in S of the series X^e A + p; it equals ξ times a unit of A_inf. -/
@[irreducible, local simp]
def E : c.S := c.z ^ c.e * c.seriesEquiv c.unitSeries + p

@[simp]
lemma seriesEquiv_symm_z : c.seriesEquiv.symm c.z = X := c.seriesEquiv.left_inv X

/-! ### Coordinates of `Ainf` over the ring of a chart -/

/-! ### Frobenius, the Galois action and Weierstrass division -/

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

open _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.RingEquiv _root_.PreTilt _root_.Set _root_.NeZero _root_.GRHReadable.New.OC _root_.GRHReadable.New.Period.OC _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.Algebra _root_.Ideal.Algebra _root_.RingHom _root_.Algebra.RingHom _root_.nonZeroDivisors

variable {p : ℕ} [ThePrime p] (c : Chart) (n : ℕ)

/-- For n ≥ 0, the ring homomorphism θ ∘ φ^{−n} from A_inf to O_C, with φ the Frobenius of A_inf
and θ Fontaine's map. -/
def thetaPhiInv : Ainf →+* OC :=
  theta.comp ((ofBijective frobEnd frobEnd_bijective)⁻¹ ^ n).toRingHom

/-- θ ∘ φ^{−(n+1)} of φ a is θ ∘ φ^{−n} of a. -/
@[simp]
lemma thetaPhiInv_succ (a : Ainf) : thetaPhiInv (n + 1) (frobEnd a) = thetaPhiInv n a :=
  congrArg (thetaPhiInv n) (symm_apply_apply (ofBijective frobEnd frobEnd_bijective) a)

/-- The map θ ∘ φ^{-n} commutes with the action of G_p. -/
@[simp]
lemma thetaPhiInv_smul (g : Gp p) : ∀ a : Ainf, thetaPhiInv n (g • a) = g • thetaPhiInv n a := by
  induction n with
  | zero => exact theta_smul g
  | succ n ih =>
    -- Write `a = φ b`; the action commutes with `φ`.
    intro a
    obtain ⟨b, rfl⟩ : ∃ b : Ainf, frobEnd b = a := frobEnd_bijective.surjective a
    rw [smul_frobEnd, thetaPhiInv_succ, thetaPhiInv_succ, ih b]

end ChartFixedPoints

end New.Lift

end
end GRHReadable
end


