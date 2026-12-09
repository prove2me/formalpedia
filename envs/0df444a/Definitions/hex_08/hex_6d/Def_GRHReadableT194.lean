-- Prove2me | Definitions.hex_08.hex_6d.Def_GRHReadableT194
-- name    : GRHReadableT194
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:17:36.132929+00:00
-- url     : https://prove2.me/theorems/086d3280-6a50-5c08-a6db-a19362687bdf
-- title:
--   Definitions bundle GRHReadableT194 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 40 declarations of that development: 10 definitions, 2 instances and 28 theorems. The definitions and types are `GRHReadable.New.DiscreteModule.H0`, `GRHReadable.New.DiscreteModule.H2`, `GRHReadable.New.DiscreteModule.Hom.mapH2`, `GRHReadable.New.DiscreteModule.const`, `GRHReadable.New.DiscreteModule.resH2`, `GRHReadable.New.DiscreteModule.restrictAlong`, `GRHReadable.New.DiscreteModule.restrictTo`, `GRHReadable.New.pairMapH2`, `GRHReadable.New.specOver.map`, `GRHReadable.New.subgroupIncl`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.GLn.SchurModule.Basic`, `Lib.GLn.SchurModule.MinorBasis`, `Lib.GLn.SchurModule.SchurMatrix`, `Lib.General.Geometry.PointsOfProperSchemes`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.Shimura.AbelianScheme.IsogenyFlatness`.
--
--   **Imports.** It imports the bundles `GRHReadableT000`, `GRHReadableT001` and `GRHReadableT002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT008`, `GRHReadableT218`, `GRHReadableT219`, `GRHReadableT223` and `GRHReadableT224`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000
import Definitions.hex_df.hex_e9.Def_GRHReadableT001
import Definitions.hex_bb.hex_fc.Def_GRHReadableT002

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

/-- The linear map `H²(G, M) → H²(H, N)` induced by a continuous homomorphism `φ : H →ₜ* G` and an
`R`-linear `u : M → N` with `u (ρ (φ g) m) = ρ' g (u m)` (the hypothesis `h`, proved by
`bound` when it is not given): the class of `f` goes to the class of
`(g, g') ↦ u (f (φ g, φ g'))`. -/
def pairMapH2 : H2 ρ →ₗ[R] H2 ρ' :=
  mapQ (comap (Z2 ρ).subtype (B2 ρ)) (comap (Z2 ρ').subtype (B2 ρ'))
    { toFun f :=
        ⟨fun p ↦ u (f.1 (p.map φ φ)), by have := f.2.1; fun_prop, fun g g' g'' ↦ by simp [f.2.2, h]⟩
      map_add' f f' := Subtype.ext (funext (by simp))
      map_smul' a f := Subtype.ext (funext (by simp)) }
    -- The coboundary of `c` goes to the coboundary of `u ∘ c ∘ φ`.
    fun f ⟨c, hc, hf⟩ ↦ ⟨u ∘ c ∘ φ, by fun_prop, by simp_all⟩

/-! ### Representations given by a homomorphism -/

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

section DiscreteModule

variable (R Γ : Type)
  {G : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]

/-- The inclusion of a subgroup U in G, as a continuous homomorphism. -/
def New.subgroupIncl (U : Subgroup G) : U →ₜ* G := ContinuousMonoidHom.mk U.subtype

end DiscreteModule

namespace New.DiscreteModule

variable {R Γ : Type} {G : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G]
  [TopologicalSpace G] (M A : DiscreteModule R Γ)

/-! ### Morphisms, cohomology and restriction -/

variable {M} {N P : DiscreteModule R Γ} (ι : M.Hom N) (π : N.Hom P) (φ : G →ₜ* Γ)

/-- The R-submodule of elements of a discrete Γ-module A fixed by all of Γ. -/
abbrev H0 : Submodule R A.V := A.ρ.invariants

/-- The continuous cohomology H²(Γ,A) of a discrete Γ-module A. -/
abbrev H2 : Type := New.H2 A.ρ

/-- For a continuous homomorphism φ: G → Γ, the discrete Γ-module A viewed as a discrete
G-module through φ. -/
abbrev restrictAlong : DiscreteModule R G := of (A.ρ.comp φ.toMonoidHom)

/-- For a subgroup U of Γ, the discrete Γ-module A viewed as a discrete U-module. -/
abbrev restrictTo (U : Subgroup Γ) : DiscreteModule R U := A.restrictAlong (subgroupIncl U)

/-- For a subgroup U of Γ, the restriction map H²(Γ,A) → H²(U,A). -/
abbrev resH2 (U : Subgroup Γ) : A.H2 →ₗ[R] (A.restrictTo U).H2 :=
  pairMapH2 (subgroupIncl U) LinearMap.id

/-- The linear map H²(Γ,M) → H²(Γ,N) induced by composing cocycles with a Γ-equivariant linear
map M → N. -/
abbrev Hom.mapH2 : New.H2 M.ρ →ₗ[R] New.H2 N.ρ :=
  pairMapH2 (ContinuousMonoidHom.id Γ) ι.toLinearMap ι.isIntertwining

/-! ### Short exact sequences -/

end New.DiscreteModule

namespace New.DiscreteModule

/-! ### Functions on a finite quotient `Γ ⧸ U` -/

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (A : DiscreteModule R Γ)
  [IsTopologicalGroup Γ] (U : Subgroup Γ) [Finite (Γ ⧸ U)] [DiscreteTopology (Γ ⧸ U)]

/-- The Γ-equivariant linear map from A to A-valued functions on Γ/U sending m to the constant
function with value m. -/
def const : A.Hom (A.funModule U) := ⟨LinearMap.const, fun _ : Γ ↦ rfl⟩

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
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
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

namespace New.Cohomology

/-! ### The centre of a valuation subring -/

/-- For a tower `K ⊆ k ⊆ Ω`, the valuation of `A` on `k` extends the one on `K` (here
`algebraMap K _` is the map from `K` to `Ω`). -/
instance instHasExtensionValueGroupComapAlgebraMapValuation_solutions {k : Type*} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] :
    (A.valuation.comap <| algebraMap K _).HasExtension (A.valuation.comap (algebraMap k Ω)) := by
  constructor
  rw [algebraMap_eq K k Ω]
  exact Valuation.IsEquiv.refl

end New.Cohomology

end Places

/-!
## The prime induced by a p-adic embedding and its extension to finite adeles

Conventions: `New.FinPlace E` is the type of nonzero primes of `𝓞 E`, `New.LocField w` the
completion at `w` with valuation `v`, and `New.Ô E` the ring of integral finite adeles. The field
`F` is a normed field over `ℚ_p` (`New.PadicField F p`) whose norm is ultrametric.
-/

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
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schur modules: semi-invariants, minors, Fock pairing, Schur and Gram matrices

This file sets up a polynomial model of the representations of products of general linear groups
over any commutative ring `R`. The variables `X (a, i)` of `New.MatrixPoly m R` form an array with
rows `a : m` and columns `i : ℕ`. A colour map `c` assigns each row a place `τ`, and a weight `κ`
gives the number `κ τ h` of columns of height `h` at `τ`. `New.nabla R c l` consists of the `f` with
`f(y b) = ∏ b(τ, i, i) ^ l(τ, i) · f(y)` for upper triangular `b`, one matrix for each colour, and a
chosen set of products of minors is taken as its basis. The Weyl module is the dual module, written
in the dual basis as `New.WeylIndexFamily n κ → R`; `Lib.GLn.SchurModule.TensorModel` embeds it into
a tensor product of exterior powers. Left substitution `f ↦ f(z y)` and the Fock pairing
`⟨p, q⟩ = p(∂) q (0)` are the main tools. The rows of the Schur matrix expand the substituted basis
elements, so it acts on the Weyl module, and the Gram matrix is the coefficient matrix of the kernel
`New.weylKernel` in the basis.

## Main definitions and results

* `New.jet`, `New.fockPairing`: the pairing `P(∂) F` at `0`, with power series and with polynomials;
  `New.fockPairing_linSubst` computes adjoints of linear substitutions.
* `New.nabla`, `New.nablaFamily`: the semi-invariants under upper triangular matrices acting on
  columns.
* `New.tableauPoly`, `New.IsTableauBasis`, `New.nablaBasis`: products of minors, and a chosen basis
  among them.
* `New.schur`, `New.weylGram`, `New.weylEval`: the matrix of `f ↦ f(z y)`, the Gram matrix and the
  evaluation vectors in that basis.
* `New.mem_nabla`, `New.minor_mem_nabla`, `New.rowSubst_mem_nabla`: membership as an identity over
  all algebras; minors are members; left substitution `f ↦ f(z y)` (`New.rowSubst`) keeps the
  weight.
* `New.fockPairing_comm`, `New.fockPairing_rowSubst`, `New.fockPairing_star_self_pos`: the pairing
  `⟨p, q⟩ = p(∂) q (0)` is symmetric, the adjoint of `New.rowSubst z` is substitution by the
  transposes, and `⟨p̄, p⟩ > 0` for `p ≠ 0`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.MinorBasis` for sources.
-/

noncomputable section

/-!
## The polynomial model and its basic objects

Bases are chosen by `Classical.epsilon`. Coordinates in `schur` and `weylGram` are chosen by
`Function.invFun`.
-/

section Defs

open _root_.MvPolynomial _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Sigma _root_.Finsupp _root_.Fintype _root_.Function

namespace New

variable {σ Φ m R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  (n n' : Φ → Type) [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] (c : m → Φ) (N e : Φ → ℕ)
  (κ : Φ → ℕ → ℕ) (τ : Φ)

variable (m R)

/-! ### Polynomial arrays, the Fock pairing, minors, semi-invariants and fillings -/

variable {m} {h N : ℕ} {k : ℕ → ℕ}

/-- A set `s` of fillings is a standard set if, over every commutative ring, its minor products are
linearly independent and span all minor products, and it satisfies the Weyl character formula. -/
lemma IsTableauBasis.of_linearIndepOn_of_mem_span_of_character {s : Finset (Tableau m N k)}
    (h_indep : ∀ (R : Type) [CommRing R],
      LinearIndepOn R (tableauPoly R id) (s : Set (Tableau m N k)))
    (h_span : ∀ (R : Type) [CommRing R] (T : Tableau m N k),
      tableauPoly R id T ∈ Submodule.span R (tableauPoly R id '' (s : Set (Tableau m N k))))
    (h_char : ∀ (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ),
      (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) *
          GL.alternant (x ∘ e) 0 =
        GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h) :
    IsTableauBasis s :=
  ⟨fun R _ ↦ ⟨h_indep R, h_span R⟩, h_char⟩

variable {R n n'} (y : (Σ τ : Φ, n τ) × ℕ → R) (α : σ →₀ ℕ) (a : R) (f g : MvPolynomial σ R) (i : σ)
  (F : MvPowerSeries σ R)

/-! ### Substitutions and evaluations -/

/-- In the notation of `schur` (`n τ`, `n' τ` the finite row types and `κ τ h` the column counts at
the place `τ`): if `b'_i(z y)` is a linear combination of the products
`b_j(y) * ∏ τ, det(y_τ) ^ d τ`, then row `i` of the Schur matrix gives the coefficients of such a
combination. -/
lemma sum_schur_smul_eq_rowSubst_of_exists (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (i : WeylIndexFamily n' κ)
    (h_coords : ∃ w : WeylIndexFamily n κ → R,
      ∑ j : WeylIndexFamily n κ, w j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        rowSubst z (nablaBasis R n' κ i)) :
    ∑ j : WeylIndexFamily n κ, schur κ z i j •
      (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
      rowSubst z (nablaBasis R n' κ i) :=
  invFun_eq (f := Fintype.linearCombination R
    fun j ↦ nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) h_coords

/-! ### Linear substitutions, symmetric powers and polynomials from coefficients -/

end New

end Defs

/-!
## Semi-invariants, substitution, the Fock pairing and change of coefficients

* `New.diagramWeight_apply`: the weight in closed form.
* The pairings and the polynomials `New.nablaBasis`, `New.highestPoly`, `New.detPow` commute with
  change of the coefficient ring.
-/

section Nabla

open _root_.GRHReadable.Finset _root_.Finset _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.Sigma _root_.SetLike

namespace New

variable {σ : Type} {Φ m : Type} {R S : Type}
  {l : Φ × ℕ →₀ ℕ} [CommRing R] [CommRing S]
  {c : m → Φ} (φ : R →+* S) (p q : MvPolynomial σ R) {n n' : Φ → Type _}
  {n'' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) {f : MatrixPoly m R}

/-! ### Semi-invariants -/

/-- Semi-invariants multiply, and their weights add. -/
instance instGradedMonoidFinsuppProdNatMatrixPolySubmoduleNabla : SetLike.GradedMonoid (nabla R c) where
  one_mem := by simp [mem_nabla]
  mul_mem l₁ l₂ f₁ f₂ hf₁ hf₂ := by
    rw [mem_nabla] at hf₁ hf₂ ⊢
    intro S _ _ b y
    simp [hf₁, hf₂, Finsupp.prod_add_index', mul_mul_mul_comm, pow_add]

/-- A minor on `h` rows of colour `τ` and the first `h` columns is a semi-invariant of weight `1`
at `(τ, 0), …, (τ, h - 1)` and `0` elsewhere. -/
lemma minor_mem_nabla {h : ℕ} {τ : Φ} {I : Fin h → m} (hI : ∀ s : Fin h, c (I s) = τ) :
    minor R I ∈ nabla R c (∑ i ∈ range h, Finsupp.single (τ, i) 1) := by
  -- The chosen `h × h` block of `borelMul c b y` is `Y * B`, with `Y` the block of `y` and `B`
  -- upper triangular, so its determinant is the minor of `y` times the diagonal entries of `B`.
  rw [mem_nabla]
  intro S _ _ b y
  let Y : Matrix (Fin h) (Fin h) S := of fun s t ↦ y (I s, t)
  let B : Matrix (Fin h) (Fin h) S := of fun s t ↦ if s ≤ t then b (τ, s, t) else 0
  have h_block : (of fun s t : Fin h ↦ borelMul c b y (I s, t)) = Y * B := by
    ext s t
    simp [Y, B, hI, sum_ite, filter_ge_eq_Iic, Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic,
      borelMul, Matrix.mul_apply]
  have hB_upper : B.IsUpperTriangular := fun s t h_lt ↦ if_neg h_lt.not_ge
  have hB_det : B.det = ∏ i ∈ range h, b (τ, i, i) := by
    rw [det_of_isUpperTriangular hB_upper, prod_range]
    simp [B]
  have h_minor (y' : m × ℕ → S) :
      aeval y' (minor R I) = (of fun s t : Fin h ↦ y' (I s, t)).det := by
    simp [minor, det_apply]
  have h_weight : ((∑ i ∈ range h, Finsupp.single (τ, i) 1).prod
      fun (x : Φ × ℕ) (k : ℕ) ↦ b (x.fst, x.snd, x.snd) ^ k) = ∏ i ∈ range h, b (τ, i, i) := by
    simp [← Finsupp.prod_finsetSum_index, pow_add]
  rw [h_weight]
  calc aeval (borelMul c b y) (minor R I)
      = (of fun s t : Fin h ↦ borelMul c b y (I s, t)).det := h_minor _
    _ = (∏ i ∈ range h, b (τ, i, i)) * Y.det := by rw [h_block, det_mul, hB_det, mul_comm]
    _ = (∏ i ∈ range h, b (τ, i, i)) * aeval y (minor R I) := by rw [h_minor]

/-! ### Substitution and the Fock pairing -/

variable [Fintype Φ] {N : Φ → ℕ} {κ κ' : Φ → ℕ → ℕ} {p}

/-! ### The weight, and change of coefficients -/

/-- The weight at `(τ, i)` is the number `∑ i < h < N τ, κ τ h` of columns of colour `τ` higher
than `i`. -/
lemma diagramWeight_apply (τ : Φ) (i : ℕ) : diagramWeight N κ (τ, i) = (Ioo i (N τ)).sum (κ τ) := by
  classical
  -- Only the heights `h` at the place `τ` with `i < h` count.
  have h_eval : diagramWeight N κ (τ, i) = ∑ h ∈ range (N τ), if i < h then κ τ h else 0 := by
    simp [Finsupp.single_apply, diagramWeight, smul_sum, ite_and]
  rw [h_eval, ← sum_filter, show (range (N τ)).filter (fun h ↦ i < h) = Ioo i (N τ) by grind]

end New

end Nabla

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.MinorBasis
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A basis of minor products for Borel semi-invariants over any ring, by induction on rows

Polynomials are in variables `X (a, i)`, where `a` is a row with colour `c a` and `i : ℕ` is a
column (`New.MatrixPoly`). For finitely many rows and `l = New.GL.columnWeight τ h`, the module
`New.nabla R c l` of Borel semi-invariants has a basis of products of minors that does not depend on
the ring `R`. The proof takes leading terms in one row: bordering lifts a family of minor products,
and a leading-term analysis describes the leading term of a semi-invariant.

## Main definitions and results

* `New.GL.HasLeadingTerm F γ G`: `F` is `G` times the monomial of exponent `γ` plus smaller terms;
  `New.GL.rowExpansion x` expands in row `x`.
* `New.GL.columnWeight`, `New.GL.ColouredTableau`, `New.GL.minorProduct`: the weight of a family of
  coloured columns, its fillings by rows, and the product of the minors of a filling.
* `New.GL.interlacing l`: the exponents `γ` with `γ i ≤ l i - l (i + 1)` (truncated subtraction).
  For antitone `l`, these are the `γ ≤ l` such that `l - γ` interlaces `l`.
* `New.GL.exists_bordering`: a filling that avoids `x` is lifted to one whose product of minors has,
  in the variables of row `x`, leading term `X ^ γ` times the old product.
* `New.GL.degree_rowExpansion_mem_interlacing`: the leading exponent of a Borel semi-invariant in
  the variables of one row `x` lies in `New.GL.interlacing` of its weight at the colour of `x`.
* `New.GL.HasLeadingTerm.leadingCoeff_mem_nabla`: the leading coefficient of a semi-invariant in row
  `x` is a semi-invariant in the other rows, of the weight lowered by that exponent.
* `New.GL.exists_isStdMinorFamily`: some finite family of fillings has products of minors that are
  linearly independent and span the semi-invariants of its weight over every ring, recorded as
  `New.GL.IsStdMinorFamily`.

Notions from other files:
* `New.nabla`: For a row colouring c and weight l, the module of Borel semi-invariants: polynomials
  f with f(yβ) = ∏β_{τ,ii}^{l(τ,i)} f(y) for generic upper triangular matrices β_τ, one per colour.
* `New.minor`: For an h-tuple I of rows, the polynomial determinant of the h×h matrix of variables
  in rows I and the first h columns.
* `New.GL.alternant`: For x in ℂ^N and l : ℕ → ℕ, the alternant det(x_i^{l(N−1−j)+j}), 0 ≤ i, j < N,
  if l(N) = 0, and zero otherwise.

## Relation to the literature

Known result: The standard basis theorem for Schur (dual Weyl) modules over any ring, with their
character. Here the module is the space of polynomials on matrices that are semi-invariant under a
triangular group, for several row colours at once. It lies in the span of a set of products of
minors built one row at a time rather than the semistandard tableaux, and this set is linearly
independent over every ring. For a single colour its character is given by Weyl's quotient of
alternants. Source: De Concini, Eisenbud, Procesi, Young diagrams and determinantal varieties,
Invent. Math. 56 (1980); Akin, Buchsbaum, Weyman, Schur functors and Schur complexes, Adv. Math. 44
(1982), II.2.16, II.4.11.

See also `Lib.DiscreteSeries.Character.WeylCharacterFormula`.
-/

noncomputable section

/-! ## Leading terms of products of minors and bordering -/

section Bordering

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.MonomialOrder _root_.Finsupp _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin

namespace New.GL

variable {Φ J m R ι : Type} [DecidableEq m] [CommRing R]
  {F : ι → MvPolynomial ℕ R} {δ : ι → ℕ →₀ ℕ} {G : ι → R} {t : Finset ι} {γ : ℕ →₀ ℕ} {a : R}

/-! ### Leading terms -/

/-- If each `u j` has leading term `b j` times the variable `x j` (exponent `single j 1`),
then the product of the powers `u j ^ n j` has leading term `∏ b j ^ n j` times the monomial of
exponent `n`. -/
lemma HasLeadingTerm.finsuppProd_pow {u : ℕ → MvPolynomial ℕ R} {b : ℕ → R}
    (hu_lead : ∀ j : ℕ, HasLeadingTerm (u j) (Finsupp.single j 1) (b j)) (n : ℕ →₀ ℕ) :
    HasLeadingTerm (n.prod fun j e : ℕ ↦ u j ^ e) n (n.prod fun j e : ℕ ↦ b j ^ e) := by
  have h_pow (j : ℕ) : HasLeadingTerm (u j ^ n j) (Finsupp.single j (n j)) (b j ^ n j) := by
    simpa using HasLeadingTerm.prod (t := range (n j)) fun _ ↦ hu_lead j
  have h_sum_single : ∑ j ∈ n.support, Finsupp.single j (n j) = n := n.sum_single
  simpa only [Finsupp.prod, h_sum_single] using HasLeadingTerm.prod (t := n.support) h_pow

variable [Fintype J] {c : m → Φ} {τ : J → Φ} {h : J → ℕ} {x : m} (l : ℕ →₀ ℕ)

/-! ### Columns, fillings and products of minors -/

variable (S : Type) [CommRing S] (I : ColouredTableau c τ h)

omit [DecidableEq m] in
/-- For an assignment I of h_j rows of colour τ_j to each column j, the product of minors
`New.GL.minorProduct` of I is a Borel semi-invariant: it lies in `New.nabla` for the weight
`New.GL.columnWeight` of τ, h. -/
lemma minorProduct_mem_nabla : minorProduct R I ∈ nabla R c (columnWeight τ h) := by
  -- each minor is a semi-invariant, and semi-invariants form a graded monoid
  rw [minorProduct, columnWeight]
  apply SetLike.prod_mem_graded
  exact fun j _ ↦ minor_mem_nabla fun s ↦ (I j s).prop

/-- Bordering. Let `γ` lie in `interlacing` of the weight `l` of the columns at the colour of the
row `x`, that is `γ i ≤ l i - l (i + 1)` for all `i`, so `γ` is the amount by which `l` is lowered
to an interlacing weight. Then (a) there are heights `k` whose column weight is that of `h` minus
`γ` placed in colour `c x`. For every filling `I` of heights `k` by rows other than `x` there is a
filling `K` of heights `h` such that (b) over every commutative ring `R`, the expansion of
`minorProduct R K` in the variables of row `x` has no monomial above the one of exponent `γ` in
`columnOrder`, and the coefficient of that monomial is `minorProduct R I`, and (c) the entries of
`K` are those of `I` together with `degree γ` copies of `x`. -/
lemma exists_bordering (h : J → ℕ) (hγ : γ ∈ interlacing ((columnWeight τ h).curry (c x))) :
    ∃ k : J → ℕ,
      -- (a)
      columnWeight τ h = γ.mapDomain (fun i : ℕ ↦ (c x, i)) + columnWeight τ k ∧
      -- every filling `I` of heights `k` that avoids `x` has a lift `K` of heights `h` such that
      ∀ I : ColouredTableau (c ∘ ((↑) : {a : m // a ≠ x} → m)) τ k, ∃ K : ColouredTableau c τ h,
        -- (b)
        (∀ (R : Type) [CommRing R],
          HasLeadingTerm (rowExpansion x (minorProduct R K)) γ (minorProduct R I)) ∧
        -- (c)
        ∀ y : m → ℂ,
          ∏ j : J, ∏ s : Fin (h j), y (K j s) =
            y x ^ Finsupp.degree γ * ∏ j : J, ∏ s : Fin (k j), y (I j s) := by
  classical
  -- Among the columns of the colour of `x` and of height `i + 1` choose `γ i` and shorten them by
  -- one. A filling `I` of the shortened columns is lifted by putting `x` back at the end.
  let taller (i : ℕ) : Finset J := {j ∈ {j | τ j = c x} | i < h j}
  have h_weight (i : ℕ) : (columnWeight τ h).curry (c x) i = #(taller i) := by
    simp [columnWeight, taller, Finsupp.single_apply, sum_ite, ite_and]
  -- interlacing says that at least `γ i` columns of this colour have height exactly `i + 1`
  have h_count (i : ℕ) : γ i ≤ #(taller i) - #(taller (i + 1)) := by
    simpa only [h_weight] using (mem_interlacing_iff _).mp hγ i
  have h_exists_S (i : ℕ) : ∃ S ⊆ taller i \ taller (i + 1), #S = γ i :=
    exists_subset_card_eq ((h_count i).trans (le_card_sdiff (taller (i + 1)) (taller i)))
  choose S h_S_sub card_S using h_exists_S
  have h_of_mem_S {i : ℕ} {j : J} (hj : j ∈ S i) : τ j = c x ∧ h j = i + 1 := by grind
  clear hγ h_S_sub h_count h_weight taller
  -- `e j = 1` for the chosen columns and `0` for the others; `k` are the new heights.
  let e (j : J) : ℕ := if ∀ i, j ∉ S i then 0 else 1
  have h_e_le_one (j : J) : e j ≤ 1 := by grind
  obtain ⟨k, rfl⟩ : ∃ k : J → ℕ, h = k + e := le_iff_exists_add'.mp (by grind [Pi.le_def])
  -- `γ i` counts the columns chosen at height `i + 1`, which now have height `k j = i`
  have h_γ_eq : γ = ∑ j, Finsupp.single (k j) (e j) := by
    ext i
    have h_chosen (j : J) : (if j ∈ S i then 1 else 0) = Finsupp.single (k j) (e j) i := by
      grind [Pi.add_apply]
    simp [Finsupp.finsetSum_apply, ← h_chosen, card_S]
  subst h_γ_eq
  refine ⟨k, ?weights, fun I ↦
    ⟨fun j s ↦ ⟨if hs : s < k j then I j ⟨s, hs⟩ else x, ?colour⟩, fun R _ ↦ ?lead, ?entries⟩⟩
  case weights =>
    -- a chosen column loses the entry `(c x, k j)` of its weight
    have h_column (j : J) :
        ∑ i ∈ range (k j + e j), Finsupp.single (τ j, i) 1 =
          Finsupp.single (c x, k j) (e j) + ∑ i ∈ range (k j), Finsupp.single (τ j, i) 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h_e_le_one j) with h_e_zero | h_e_one
      · simp [h_e_zero]
      · have h_colour : τ j = c x := by grind
        rw [h_e_one, sum_range_succ, h_colour, add_comm]
    simp only [columnWeight, mapDomain_finsetSum, mapDomain_single, Pi.add_apply, h_column,
      sum_add_distrib]
  case colour =>
    -- the appended row `x` has the colour of its column
    grind [Pi.add_apply]
  case lead =>
    -- leading terms multiply, column by column
    simp only [minorProduct, map_prod]
    exact .prod fun j ↦ by simpa using hasLeadingTerm_rowExpansion_minor_border R
                             (fun s ↦ (I j s).val) (h_e_le_one j)
  case entries =>
    -- in each column, the lifted filling adds `e j` copies of `x`
    simp [prod_univ_add, mul_comm, prod_mul_distrib, prod_pow_eq_pow_sum]

/-! ### The recursion for alternants -/

end New.GL

end Bordering

/-!
## The leading term of a semi-invariant in one row

Throughout, `f` is a Borel semi-invariant and `G * X_x ^ γ` is its leading term in the variables
`X (x, i)` of one row `x`, where `X_x ^ γ` is the monomial of exponent `γ` in these variables.
-/

section Interlacing

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Finsupp _root_.Algebra _root_.MonomialOrder

namespace New.GL

/-- Let the exponents `n` and `γ` agree outside the columns `i` and `i + 1` and have the same sum
`n i + n (i + 1) = γ i + γ (i + 1)`, in the pointwise form that a comparison of coefficients
gives. If `n i ≤ γ i` and `n ≠ γ`, then `γ` is below `n` for `columnOrder`. -/
lemma columnOrder_lt_of_forall_add_ite_eq {γ n : ℕ →₀ ℕ} {i : ℕ}
    (h_eq : ∀ a : ℕ, (if i + 1 = a then n i else 0) + ((if i = a then n (i + 1) else 0) + n a) =
      (if i + 1 = a then γ i else 0) + ((if i = a then γ (i + 1) else 0) + γ a))
    (h_le : n i ≤ γ i) (h_ne : n ≠ γ) : γ ≺[columnOrder] n := by
  have h_sum : n (i + 1) + n i = γ (i + 1) + γ i := by simpa using h_eq i
  have h_off (a : ℕ) (ha : a ≠ i) (ha' : a ≠ i + 1) : n a = γ a := by
    simpa [Ne.symm ha, Ne.symm ha'] using h_eq a
  -- `n i = γ i` would force `n = γ`, so `n i < γ i` and hence `γ (i + 1) < n (i + 1)`.
  have h_lt_i : n i < γ i := by
    refine h_le.lt_of_ne fun h_eq_i ↦ h_ne (Finsupp.ext fun a ↦ ?_)
    rcases eq_or_ne a i with rfl | ha
    · exact h_eq_i
    rcases eq_or_ne a (i + 1) with rfl | ha'
    · lia
    exact h_off a ha ha'
  have h_lt_succ : γ (i + 1) < n (i + 1) := by lia
  exact columnOrder_lt_of_eq_above (i + 1) n (fun a ha ↦ (h_off a (by lia) (by lia)).symm) h_lt_succ

variable {Φ m : Type} [DecidableEq m] {R : Type} [CommRing R]
  {c : m → Φ} {x : m} {l : Φ × ℕ →₀ ℕ} {f : MatrixPoly m R}

/-- Let `f` be a Borel semi-invariant of weight `l` for the row colouring `c` (`f ∈ nabla R c l`),
and let `γ` be the leading exponent of `f` in the variables `X (x, i)` of the row `x`, for the order
`columnOrder` (which compares the highest column first). Then `γ i ≤ l (c x, i) - l (c x, i + 1)`
for every column `i`, with truncated subtraction: `γ` lies in `interlacing` of the weight at the
colour of `x`. -/
lemma degree_rowExpansion_mem_interlacing (hf : f ∈ nabla R c l) :
    columnOrder.degree (rowExpansion x f) ∈ interlacing (l.curry (c x)) := by
  classical
  -- Let `v, v'` be the columns `i, i + 1` of the colour of `x`. Semi-invariance under the block
  -- `!![s, -1; 0, T]` gives `f (s v + s T v', -v) = s ^ l i * T ^ l (i + 1) * f (v + T v', v')`.
  -- On the left `T` enters only as `s T`, so no term has more `T` than `s`. On the right, if
  -- `G X_x ^ γ` is the leading term of `f` in row `x`, then `G` is a coefficient of
  -- `T ^ (l (i + 1) + γ i) * s ^ l i`.
  set γ : ℕ →₀ ℕ := columnOrder.degree (rowExpansion x f)
  suffices h_bound : ∀ i : ℕ, γ i ≤ l.curry (c x) i - l.curry (c x) (i + 1) by
    exact (mem_interlacing_iff _).mpr h_bound
  intro i
  rw [Finsupp.curry_apply, Finsupp.curry_apply]
  by_contra! h_lt : l (c x, i) - l (c x, i + 1) < γ i
  -- As `γ ≠ 0`, the polynomial `rowExpansion x f` is not zero, nor is its leading coefficient `G`.
  have hG : (rowExpansion x f).coeff γ ≠ 0 := by grind [degree_zero, coeff_degree_eq_zero_iff]
  -- Coefficients lie in `P`, polynomials in `s` and `T`: `T` is `Polynomial.X` and `s` is `.C .X`.
  -- `θ` replaces `v` by `v + T v'` in the rows other than `x`.
  let P : Type _ := Polynomial (Polynomial (MatrixPoly {a // a ≠ x} R))
  let θ : MatrixPoly {a // a ≠ x} R →ₐ[R] P :=
    aeval fun y ↦ (Polynomial.CC (X y) + Polynomial.X *
      Polynomial.CC (single (c x, i) (X (y.1, i + 1)) (c y.1, y.2)) : P)
  have hθ (p : MatrixPoly {a // a ≠ x} R) : (θ p).coeff 0 = .C p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [P, θ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]
    | mul_X p y hp =>
      have h_X : (θ (X y)).coeff 0 = .C (X y) := by simp [P, θ]
      rw [map_mul, Polynomial.mul_coeff_zero, hp, h_X, map_mul]
  -- `Ψ` does the same in row `x`, at `v = 0` and `v' = X i * X (i + 1)`.
  let Ψ : MatrixPoly m R →ₐ[R] MvPolynomial ℕ P :=
    (aevalTower ((mapAlgHom θ).comp
        (algHom R (MatrixPoly {a // a ≠ x} R) (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R)))) fun j ↦
        (C Polynomial.X * X (i + 1)) ^ single i 1 j * X i ^ single (i + 1) 1 j * X j).comp
      (rowExpansion x).toAlgHom
  -- `b` is the identity matrix but for the block `!![s, -1; 0, T]`.
  let b : Φ × ℕ × ℕ → MvPolynomial ℕ P := fun (τ, j, k) ↦
    (single j (C (Polynomial.C Polynomial.X ^ single (c x, i) 1 (τ, j) *
      Polynomial.X ^ single (c x, i + 1) 1 (τ, j) : P)) k : MvPolynomial ℕ P) -
      single (c x, i) (single (j + 1) (1 : MvPolynomial ℕ P) k) (τ, j)
  -- `Ψ` sends `X_x ^ γ` to `T ^ γ i` times the monomial of exponent `δ`.
  let δ : ℕ →₀ ℕ := single (i + 1) (γ i) + (single i (γ (i + 1)) + γ)
  -- Left side: the substitution factors through `scale : T ↦ s T`. An entry of `y b` (`y = Ψ ∘ X`)
  -- is `scale` of the entry of `y` plus the value at `T = 0` of the entry of `y b - y`.
  let scale : P →ₐ[R] P :=
    .restrictScalars R (Polynomial.aeval (R := Polynomial (MatrixPoly {a // a ≠ x} R)) (.C .X * .X))
  have h_factor : aeval (borelMul c b (Ψ ∘ X)) = (mapAlgHom scale).comp
      (aeval (mapAlgHom (Polynomial.aeval 0) ∘ (borelMul c b (Ψ ∘ X) - Ψ ∘ X) + Ψ ∘ X)) := by
    refine algHom_ext fun ⟨y, j⟩ ↦ ?_
    -- Casework on the row `y` and on the column `j` against `i` and `i + 1`; each case is a ring
    -- identity.
    by_cases hy : y = x
    · simp +zetaDelta [rowExpansion, ite_and, mul_sub, hy, single_apply, algHom, mul_assoc,
        borelMul]
      split_ifs <;> subst_vars <;> simp_all [sub_eq_zero, mul_assoc] <;> ring
    · simp +zetaDelta [rowExpansion, ite_and, mul_sub, hy, single_apply, algHom, mul_assoc,
        borelMul]
      split_ifs <;> subst_vars <;> simp_all
      ring
  -- After `T ↦ s T` the coefficient of `T ^ a` is divisible by `s ^ a`.
  have h_scale (p : P) {a k : ℕ} (hk : k < a) : ((scale p).coeff a).coeff k = 0 := by
    simp [P, scale, ← Polynomial.comp_eq_aeval, Polynomial.coeff_mul_X_pow', hk.not_ge]
  have h_left : (((aeval (borelMul c b (Ψ ∘ X)) f).coeff δ).coeff (l (c x, i + 1) + γ i)).coeff
      (l (c x, i)) = 0 := by
    have h_deg_lt : l (c x, i) < l (c x, i + 1) + γ i := by lia
    rw [h_factor, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
    exact h_scale _ h_deg_lt
  -- Right side: the weight factor, and the coefficient of `T ^ γ i` at `δ` in `Ψ f`.
  have h_weight :
      (l.prod fun p k ↦ b (p.1, p.2, p.2) ^ k) =
        C (Polynomial.C Polynomial.X ^ l (c x, i) * Polynomial.X ^ l (c x, i + 1) : P) := by
    -- The flags stop `simp` from splitting the powers `s ^ [p = (c x, i)]` into cases, and from
    -- rewriting `C (a ^ n)` as `C a ^ n`.
    simp [b, prod_mul_distrib, -pow_ite, -Prod.mk.injEq, prod_pow_eq_pow_sum, ↓if_mem_support, prod,
      single_apply, mul_pow, ← pow_mul, -C_pow]
  have h_top : (((Ψ f).coeff δ).coeff (γ i)).coeff 0 = (rowExpansion x f).coeff γ := by
    -- Expand `f` along row `x` and apply `Ψ` term by term; only the term of `γ` contributes.
    have h_expand : (Ψ f).coeff δ = ∑ n ∈ (rowExpansion x f).support,
        θ ((rowExpansion x f).coeff n) *
          ((Polynomial.X : P) ^ n i *
            (X (i + 1) ^ n i * (X i ^ n (i + 1) * monomial n 1) : MvPolynomial ℕ P).coeff δ) := by
      rw [AlgHom.comp_apply, MvPolynomial.aevalTower_apply, eval₂_eq]
      -- Flags as in `h_weight`; `-map_aeval` keeps `θ` applied to the coefficients.
      simp [prod_mul_distrib, -pow_ite, prod_pow_eq_pow_sum, -map_aeval, ↓if_mem_support,
        algHom, single_apply, mul_pow, ← map_pow, mul_assoc, ← pow_mul, ← map_prod, -C_pow,
        coeff_sum, coeff_C_mul]
    rw [h_expand, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single γ]
    · simp [P, δ, hθ, X_pow_eq_monomial, Polynomial.coeff_mul_X_pow']
    · -- Another exponent `n` reaching `δ` with `n i ≤ γ i` has `n i < γ i`, hence
      -- `γ (i + 1) < n (i + 1)` and equal entries beyond: it exceeds the leading exponent `γ`.
      intro n hn hne
      have h_not_lt : ¬ γ ≺[columnOrder] n := fun h_lt ↦
        MvPolynomial.mem_support_iff.mp hn (coeff_eq_zero_of_lt h_lt)
      -- The term of `n` is nonzero only if `n` reaches `δ` with `n i ≤ γ i`.
      suffices h_vanish : (∀ a : ℕ,
          (if i + 1 = a then n i else 0) + ((if i = a then n (i + 1) else 0) + n a) =
            (if i + 1 = a then γ i else 0) + ((if i = a then γ (i + 1) else 0) + γ a)) →
          n i ≤ γ i → ((θ ((rowExpansion x f).coeff n)).coeff (γ i - n i)).coeff 0 = 0 by
        simpa [P, δ, X_pow_eq_monomial, Polynomial.coeff_mul_X_pow', Finsupp.ext_iff,
          apply_ite Polynomial.coeff, DFunLike.ite_apply, single_apply, ite_apply] using h_vanish
      intro h_shape h_le
      exact absurd (columnOrder_lt_of_forall_add_ite_eq h_shape h_le hne) h_not_lt
    · intro hγ
      exact absurd (MvPolynomial.mem_support_iff.mpr hG) hγ
  -- By semi-invariance the coefficient in `h_left` is the one in `h_top`, so `G = 0`.
  apply hG
  rw [← h_top, ← h_left, mem_nabla.mp hf (MvPolynomial ℕ P) b (Ψ ∘ X), h_weight, ← aeval_unique]
  -- `← map_pow` gathers powers inside `C`, which `C_pow` would undo.
  simp [P, Polynomial.coeff_X_pow_mul', ← map_pow, mul_assoc, -C_pow]

/-- Let `γ` be the leading exponent of `f` in the variables of the row `x` (for `columnOrder`, the
lexicographic order that compares exponents at the highest column first), and let `f` be a Borel
semi-invariant of weight `γ + l`, where `γ` is placed at the colour `c x` (`γ.mapDomain (c x, ·)`).
Then the leading coefficient `G` of `f` in the row `x`, a polynomial in the other rows, is a Borel
semi-invariant of weight `l` for the colouring `c` restricted to the rows other than `x`. -/
lemma HasLeadingTerm.leadingCoeff_mem_nabla
    (hf : f ∈ nabla R c
      ((columnOrder.degree (rowExpansion x f)).mapDomain (fun i : ℕ ↦ (c x, i)) + l)) :
    columnOrder.leadingCoeff (rowExpansion x f) ∈ nabla R (c ∘ (↑)) l := by
  -- Let `G X_x ^ γ` be the leading term of `f` in row `x`. Compare the coefficients of `X_x ^ γ`
  -- in `f (y β) = ∏ β ^ (γ + l) * f y` for a generic upper triangular `β`. As `(y β) (x, j)` is
  -- `β j j * y (x, j)` plus smaller terms, the left one is `G (y β) * ∏ β j j ^ γ j`; the factor
  -- `∏ β j j ^ γ j` cancels.
  set γ : ℕ →₀ ℕ := columnOrder.degree (rowExpansion x f)
  let A : Type _ := MatrixPoly {a // a ≠ x} (MvPolynomial (Φ × ℕ × ℕ) R)
  let β : Φ × ℕ × ℕ → A := C ∘ X
  -- `ρ` substitutes `y β` in the rows other than `x`; `u j` is the entry `(x, j)` of `y β`.
  let ρ : MatrixPoly {a // a ≠ x} R →ₐ[R] A := aeval (borelMul (c ∘ (↑)) β X)
  let u (j : ℕ) : MvPolynomial ℕ A := borelMul c (C ∘ β) (fun p ↦ X p.2) (x, j)
  have hu_lead (j : ℕ) : HasLeadingTerm (u j) (single j 1) (β (c x, j, j)) := by
    -- `u j` is the sum of the `X i * C (β (c x, i, j))` over `i ≤ j`.
    have h_term (i : ℕ) :
        HasLeadingTerm (X i * C (β (c x, i, j))) (single i 1) (β (c x, i, j)) := by
      rw [X, C_apply, monomial_mul, add_zero, one_mul]
      exact of_monomial
    have h_lt : ∀ i ∈ range (j + 1), i ≠ j → single i 1 ≺[columnOrder] single j 1 := by
      grind [columnOrder_lt_of_eq_above j]
    simpa only [u, borelMul, Function.comp_apply] using
      sum (t := range (j + 1)) h_term j h_lt (absurd (self_mem_range_succ j))
  -- `subst` substitutes `y β` in `f` and expands along row `x`; by the definitions of
  -- `aevalTower` and `eval₂`, `subst f` is a sum over the exponents of `f` in row `x`.
  let subst : MatrixPoly m R →ₐ[R] MvPolynomial ℕ A :=
    (aevalTower ((algHom R A (MvPolynomial ℕ A)).comp ρ) u).comp (rowExpansion x).toAlgHom
  have h_eval : subst f = ∑ n ∈ (rowExpansion x f).support,
      C (ρ ((rowExpansion x f).coeff n)) * n.prod fun j e ↦ u j ^ e :=
    rfl
  -- In this sum the term of `γ` leads.
  have h_lead : HasLeadingTerm (subst f) γ
      (ρ ((rowExpansion x f).coeff γ) * γ.prod fun j e ↦ β (c x, j, j) ^ e) := by
    rw [h_eval]
    refine sum (δ := fun n ↦ n)
      (G := fun n ↦ ρ ((rowExpansion x f).coeff n) * n.prod _) (fun n ↦ ?_) γ
      (fun n hn hne ↦ ?_) fun hγ ↦ ?_
    · simpa using mul (of_monomial (γ := 0)) (finsuppProd_pow hu_lead n)
    · exact lt_of_le_of_ne (columnOrder.le_degree hn) (columnOrder.toSyn.injective.ne hne)
    · simp [MvPolynomial.notMem_support_iff.mp hγ]
  -- The semi-invariance of `f`, with both sides expanded along row `x`; `W` is the weight factor.
  let Ψ : MatrixPoly m R →ₐ[R] MvPolynomial ℕ A :=
    (mapAlgHom (aeval X)).comp (rowExpansion x).toAlgHom
  let W : MvPolynomial ℕ A := (γ.mapDomain (fun i : ℕ ↦ (c x, i)) + l).prod
    fun (p : Φ × ℕ) (k : ℕ) ↦ (C ∘ β) (p.1, p.2, p.2) ^ k
  have h_subst : aeval (borelMul c (C ∘ β) (Ψ ∘ X)) = subst := by
    refine algHom_ext fun ⟨y, j⟩ ↦ ?_
    by_cases hy : y = x <;> simp [rowExpansion, Ψ, ρ, u, subst, hy, borelMul, algHom]
  have h_semi : subst f = W * Ψ f := by
    have h_nabla : aeval (borelMul c (C ∘ β) (Ψ ∘ X)) f = W * aeval (Ψ ∘ X) f :=
      mem_nabla.mp hf (MvPolynomial ℕ A) (C ∘ β) (Ψ ∘ X)
    rwa [← aeval_unique, h_subst] at h_nabla
  -- The factor to cancel is a monomial in the generic entries, hence regular.
  have h_reg : IsRegular (γ.prod fun j e ↦ β (c x, j, j) ^ e) := by
    simpa [β, Finsupp.prod, ← map_pow, ← map_prod, -C_pow] using .monomial (.prod (by simp))
  -- Membership in `nabla` is by definition the identity `ρ G = ∏ β ^ l * G` for the generic `β`.
  -- Multiplied by the regular factor, its left side is the coefficient at `γ` of `subst f` (by
  -- `h_lead`), and the right side that of `W * Ψ f`.
  have h_rhs : (W * Ψ f).coeff γ =
      ((l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ (X (p.1, p.2, p.2) : MvPolynomial (Φ × ℕ × ℕ) R) ^ k) •
        (aeval X : MatrixPoly {a // a ≠ x} R →ₐ[R] A)
          (columnOrder.leadingCoeff (rowExpansion x f))) *
        γ.prod fun j e ↦ β (c x, j, j) ^ e := by
    -- `W` is a constant, so it comes out of the coefficient; it is the product of the factors for
    -- `l` and for `γ`. `↓` splits this product before the definitions unfold.
    simp [A, β, Ψ, γ, W, leadingCoeff, ↓prod_add_index', pow_add, ↓prod_mapDomain_index,
      ← map_pow, Finsupp.prod, ← map_prod, mul_assoc, coeff_map, -C_pow, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
    ring
  rw [← h_semi, h_lead.coeff_eq] at h_rhs
  exact h_reg.right h_rhs

end New.GL

end Interlacing

/-!
## The basis theorem and the character identity

The proof of `New.GL.exists_isStdMinorFamily` is an induction on the number of rows by leading
terms in one row.
-/

section MinorBasis

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.MonomialOrder _root_.Submodule _root_.Finsupp _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

namespace New.GL

section LeadingTerms

variable {Φ m R : Type} [DecidableEq m] [CommRing R] {y : m}

/-- If `p i` has leading term `q i` times the monomial of exponent `γ` in the row `y` for every `i`,
then a combination of the `p i` has as leading term the same combination of the `q i`, times that
monomial. Here `HasLeadingTerm F γ G` says that no exponent of `F` exceeds `γ` for `columnOrder`
(lexicographic, comparing exponents at the highest column first) and that the coefficient of the
monomial of exponent `γ` is `G`; `rowExpansion y` writes a polynomial as one in the variables of the
row `y` over the polynomials in the other rows. -/
lemma HasLeadingTerm.rowExpansion_combination {ι : Type} {γ : ℕ →₀ ℕ} {p : ι → MatrixPoly m R}
    {q : ι → MatrixPoly {a : m // a ≠ y} R}
    (h_lead : ∀ i : ι, HasLeadingTerm (rowExpansion y (p i)) γ (q i)) (a : ι →₀ R) :
    HasLeadingTerm (rowExpansion y (a.sum fun (i : ι) (r : R) ↦ r • p i)) γ
      (a.sum fun (i : ι) (r : R) ↦ r • q i) := by
  have h_above (i : ι) (δ : ℕ →₀ ℕ) (hδ : γ ≺[columnOrder] δ) :
      (rowExpansion y (p i)).coeff δ = 0 :=
    coeff_eq_zero_of_lt ((h_lead i).degree_le.trans_lt hδ)
  refine ⟨?_, ?_⟩
  · -- No exponent above `γ` occurs in any `p i`, hence none in the combination.
    simp +contextual [Finsupp.sum, coeff_sum, degree_le_iff, not_imp_comm, h_above]
  · simp [Finsupp.sum, coeff_sum, fun i ↦ (h_lead i).coeff_eq]

/-- Polynomials `p γ i` with leading terms `q γ i` times the monomial of exponent `γ` in the row
`y` (`HasLeadingTerm`), for distinct exponents `γ` from a finite set `Γ`, are linearly independent
if for each exponent `γ` the coefficients `q γ i` are. -/
lemma linearIndependent_of_hasLeadingTerm {Γ : Finset (ℕ →₀ ℕ)} {ι : Γ → Type}
    {p : ∀ γ : Γ, ι γ → MatrixPoly m R} {q : ∀ γ : Γ, ι γ → MatrixPoly {a : m // a ≠ y} R}
    (h_lead : ∀ (γ : Γ) (i : ι γ), HasLeadingTerm (rowExpansion y (p γ i)) γ (q γ i))
    (h_indep : ∀ γ : Γ, LinearIndependent R (q γ)) :
    LinearIndependent R fun i : Σ γ : Γ, ι γ ↦ p i.fst i.snd := by
  -- In a relation `a ≠ 0` take the largest `γ` that occurs. The coefficient of that monomial is a
  -- relation among the `q γ i`, so the `γ`-part of `a` vanishes.
  refine linearIndependent_iff.mpr fun a ha ↦ by_contra fun ha_ne ↦ ?_
  have h_nonempty : a.splitSupport.Nonempty := by simpa [splitSupport] using ha_ne
  obtain ⟨γ, hγ, hγ_max⟩ :=
    a.splitSupport.exists_max_image (fun δ ↦ columnOrder.toSyn δ.val) h_nonempty
  have h_lt : ∀ δ ∈ a.splitSupport, δ ≠ γ → δ.val ≺[columnOrder] γ.val := fun δ hδ h_ne ↦
    lt_of_le_of_ne (hγ_max δ hδ) fun h_eq ↦ h_ne (Subtype.ext (columnOrder.toSyn.injective h_eq))
  have h_top : HasLeadingTerm
      (∑ δ ∈ a.splitSupport, rowExpansion y ((a.split δ).sum fun i r ↦ r • p δ i))
      γ ((a.split γ).sum fun i r ↦ r • q γ i) :=
    .sum (fun δ ↦ .rowExpansion_combination (h_lead δ) (a.split δ)) γ h_lt (absurd hγ)
  have h_rel : (a.split γ).sum (fun i r ↦ r • q γ i) = 0 := by
    rw [linearCombination_apply, sigma_sum] at ha
    simp [← h_top.coeff_eq, ← map_sum, ha]
  exact (mem_splitSupport_iff_nonzero a γ).mp hγ (linearIndependent_iff.mp (h_indep γ) _ h_rel)

/-- Let `γ` run over the exponents interlacing the weight `l` at the colour of the row `y`, and let
`l' γ` be `l` lowered by `γ`. Borel semi-invariants (`nabla`) `p γ i` of weight `l` with leading
terms `q γ i` times the monomial of exponent `γ` in the row `y` span all semi-invariants of weight
`l`, if for each `γ` the span of the `q γ i` contains the semi-invariants of weight `l' γ` in the
other rows. -/
lemma nabla_le_span_of_hasLeadingTerm {c : m → Φ} {l : Φ × ℕ →₀ ℕ}
    {ι : interlacing (l.curry (c y)) → Type} {l' : interlacing (l.curry (c y)) → Φ × ℕ →₀ ℕ}
    {p : ∀ γ : interlacing (l.curry (c y)), ι γ → MatrixPoly m R}
    {q : ∀ γ : interlacing (l.curry (c y)), ι γ → MatrixPoly {a : m // a ≠ y} R}
    (h_weight : ∀ γ : interlacing (l.curry (c y)),
      l = γ.val.mapDomain (fun k : ℕ ↦ (c y, k)) + l' γ)
    (h_mem : ∀ (γ : interlacing (l.curry (c y))) (i : ι γ), p γ i ∈ nabla R c l)
    (h_lead : ∀ (γ : interlacing (l.curry (c y))) (i : ι γ),
      HasLeadingTerm (rowExpansion y (p γ i)) γ (q γ i))
    (h_span : ∀ γ : interlacing (l.curry (c y)),
      nabla R (fun a : {a : m // a ≠ y} ↦ c a) (l' γ) ≤ span R (Set.range (q γ))) :
    nabla R c l ≤
      span R (Set.range fun i : Σ γ : interlacing (l.curry (c y)), ι γ ↦ p i.fst i.snd) := by
  -- Induction on the leading exponent of `f` in the variables of row `y`.
  intro f
  induction f using (wellFounded_lt.onFun
    (f := fun f ↦ columnOrder.toSyn (columnOrder.degree (rowExpansion y f)))).induction with
  | h f ih =>
    intro hf
    -- The leading exponent `γ` interlaces, and the leading coefficient is a semi-invariant for
    -- the other rows, hence a combination `a` of the `q γ i`.
    let γ : interlacing (l.curry (c y)) :=
      ⟨columnOrder.degree (rowExpansion y f), degree_rowExpansion_mem_interlacing hf⟩
    have h_coeff_mem : columnOrder.leadingCoeff (rowExpansion y f) ∈
        nabla R (fun a : {a : m // a ≠ y} ↦ c a) (l' γ) :=
      HasLeadingTerm.leadingCoeff_mem_nabla (by rwa [← h_weight γ])
    obtain ⟨a, ha⟩ : ∃ a : ι γ →₀ R,
        (a.sum fun i r ↦ r • q γ i) = columnOrder.leadingCoeff (rowExpansion y f) :=
      mem_span_range_iff_exists_finsupp.mp (h_span γ h_coeff_mem)
    -- The same combination `g` of the `p γ i` has the same leading term as `f`.
    let g : MatrixPoly m R := a.sum fun i r ↦ r • p γ i
    have hg_span :
        g ∈ span R (Set.range fun i : Σ δ : interlacing (l.curry (c y)), ι δ ↦ p i.fst i.snd) :=
      mem_span_range_iff_exists_finsupp.mpr
        ⟨a.mapDomain (Sigma.mk γ), sum_mapDomain_index_inj sigma_mk_injective⟩
    have hg_mem : g ∈ nabla R c l := sum_mem fun i _ ↦ smul_mem _ _ (h_mem γ i)
    have hg_lead :
        HasLeadingTerm (rowExpansion y g) γ (columnOrder.leadingCoeff (rowExpansion y f)) := by
      rw [← ha]
      exact .rowExpansion_combination (h_lead γ) a
    -- So `f - g` has a smaller leading exponent or is zero.
    have h_le : columnOrder.degree (rowExpansion y (f - g)) ≼[columnOrder] γ.val := by
      rw [map_sub]
      exact degree_sub_le.trans (sup_le le_rfl hg_lead.degree_le)
    have h_coeff : (rowExpansion y (f - g)).coeff γ = 0 := by
      rw [map_sub, coeff_sub, hg_lead.coeff_eq]
      exact sub_self _
    refine (sub_mem_iff_left _ hg_span).mp ?_
    rcases h_le.lt_or_eq with h_lt | h_eq
    · exact ih (f - g) h_lt (sub_mem hf hg_mem)
    · -- The leading coefficient of `f - g` vanishes, so `f - g = 0`.
      rw [← columnOrder.toSyn.injective h_eq, coeff_degree_eq_zero_iff,
        EmbeddingLike.map_eq_zero_iff] at h_coeff
      simp [h_coeff]

end LeadingTerms

/-- Rows `m` are coloured by `c`; column `j : J` has colour `τ j` and height `h j`, and a
`ColouredTableau c τ h` gives it an `h j`-tuple of rows of colour `τ j`. With no rows there is a
standard family (`IsStdMinorFamily`) of these: the one empty filling if all heights are zero, and
the empty family otherwise. -/
lemma exists_isStdMinorFamily_of_isEmpty {Φ J m : Type} [Fintype m] [IsEmpty m] [Fintype J]
    (c : m → Φ) (τ : J → Φ) (h : J → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (I : ι → ColouredTableau c τ h), IsStdMinorFamily I := by
  -- Polynomials are constants, and an enumeration `Fin N ≃ m` forces `N = 0`.
  rcases eq_or_ne h 0 with rfl | h_ne
  · refine ⟨Unit, inferInstance, nofun, ⟨?indep, ?span, ?character⟩⟩
    case indep =>
      intro R _
      simp [Fintype.linearIndependent_iff, minorProduct, minor, ← C_mul', Unique.forall_iff]
    case span =>
      intro R _ f _
      rw [f.eq_C_of_isEmpty]
      simp [minorProduct, minor, ← one_eq_span]
    case character =>
      intro _ t N e x
      obtain rfl : N = 0 := by simpa using Fintype.card_congr e
      simp [alternant, columnWeight, univ_eq_empty]
  · have h_sum : ∑ j, h j ≠ 0 := by simpa using Function.ne_iff.mp h_ne
    refine ⟨Empty, inferInstance, nofun,
      fun R _ ↦ linearIndependent_empty_type, fun R _ f hf ↦ ?_, fun t N e x ↦ ?_⟩
    · -- The weight is not zero, so semi-invariance for the zero matrix kills every constant.
      obtain ⟨r, rfl⟩ : ∃ r : R, f = C r := ⟨f.coeff 0, f.eq_C_of_isEmpty⟩
      have h_semi : r = ((columnWeight τ h).prod fun (p : Φ × ℕ) (k : ℕ) ↦ (0 : R) ^ k) * r := by
        simpa using mem_nabla.mp hf R 0 0
      have h_prod_zero : ((columnWeight τ h).prod fun (p : Φ × ℕ) (k : ℕ) ↦ (0 : R) ^ k) = 0 := by
        simp [columnWeight, pow_add, ← prod_finsetSum_index, prod_pow_eq_pow_sum, h_sum]
      have h_r : r = 0 := by rwa [h_prod_zero, zero_mul] at h_semi
      simp [h_r]
    · obtain rfl : N = 0 := by simpa using Fintype.card_congr e
      simpa [alternant, columnWeight, univ_eq_empty, Subsingleton.elim _ t, single_apply] using
        Function.ne_iff.mp h_ne

/-- Take finitely many rows coloured by `c`, and finitely many columns `j` of colour `τ j` and
height `h j`. Then there is a finite type `ι` and a family `I` of fillings indexed by it that is
standard in the sense of `IsStdMinorFamily`. Each `I i` gives column `j` an `h j`-tuple of rows of
colour `τ j`, and has minor product `minorProduct R (I i)`: the product of the minors on these rows
and the first `h j` columns.

This is an existence form of the standard basis theorem for Schur modules (Akin–Buchsbaum–Weyman),
stated for products of minors with coloured rows; the index type is not identified with the
semistandard tableaux. -/
lemma exists_isStdMinorFamily {Φ J m : Type} [Fintype m] [Fintype J] (c : m → Φ)
    (τ : J → Φ) (h : J → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (I : ι → ColouredTableau c τ h), IsStdMinorFamily I := by
  classical
  -- Induction on the number of rows. Fix a row `y` and expand polynomials in its variables. For
  -- each exponent `γ` interlacing the weight, take the family for the other rows and the weight
  -- lowered by `γ`, and lift its members by `exists_bordering`; the lifts have leading terms `y^γ`
  -- times the smaller products, which gives independence and spanning.
  induction h_card : Nat.card m using Nat.strongRec generalizing m h with | ind n ih => ?_
  rcases isEmpty_or_nonempty m with hm | ⟨⟨y⟩⟩
  · exact exists_isStdMinorFamily_of_isEmpty c τ h
  -- For each `γ`, the heights `k γ` give the weight lowered by `γ` (`h_weight`), and `lift γ`
  -- borders the fillings that avoid `y` (`h_lift`, `h_monomial`), by `exists_bordering`.
  have h_border : ∀ γ : interlacing ((columnWeight τ h).curry (c y)), ∃ k : J → ℕ,
      columnWeight τ h = γ.val.mapDomain (fun i : ℕ ↦ (c y, i)) + columnWeight τ k ∧
      ∀ I : ColouredTableau (c ∘ (↑) : {a : m // a ≠ y} → Φ) τ k, ∃ K : ColouredTableau c τ h,
        (∀ (R : Type) [CommRing R],
          HasLeadingTerm (rowExpansion y (minorProduct R K)) γ (minorProduct R I)) ∧
        ∀ z : m → ℂ, ∏ j : J, ∏ s : Fin (h j), z (K j s) =
          z y ^ Finsupp.degree γ.val * ∏ j : J, ∏ s : Fin (k j), z (I j s) :=
    fun γ ↦ exists_bordering h γ.prop
  choose k h_weight lift h_lift h_monomial using h_border
  -- The induction hypothesis: standard families `I γ` for the other rows.
  have h_fewer : Nat.card {a : m // a ≠ y} < n :=
    h_card.subst (Finite.card_subtype_lt (x := y) (not_not_intro rfl))
  have h_family : ∀ γ : interlacing ((columnWeight τ h).curry (c y)),
      ∃ (ι : Type) (_ : Fintype ι)
        (I : ι → ColouredTableau (c ∘ (↑) : {a : m // a ≠ y} → Φ) τ (k γ)), IsStdMinorFamily I :=
    fun γ ↦ ih _ h_fewer (c ∘ (↑) : {a : m // a ≠ y} → Φ) (k γ) rfl
  choose ι hι_fintype I hI using h_family
  refine ⟨Sigma ι, inferInstance, fun i ↦ lift i.fst (I i.fst i.snd), fun R _ ↦ ?_,
    fun R _ ↦ ?_, ?_⟩
  · exact linearIndependent_of_hasLeadingTerm (p := fun γ i ↦ minorProduct R (lift γ (I γ i)))
      (fun γ i ↦ h_lift γ (I γ i) R) fun γ ↦ (hI γ).linearIndependent R
  · exact nabla_le_span_of_hasLeadingTerm (p := fun γ i ↦ minorProduct R (lift γ (I γ i)))
      h_weight (fun γ i ↦ minorProduct_mem_nabla (lift γ (I γ i)))
      (fun γ i ↦ h_lift γ (I γ i) R) fun γ ↦ (hI γ).nabla_le_span R
  · -- The character: both sides obey the same recursion `alternant_succ` in the row `y`.
    intro _ t N e x
    rcases N with _ | N
    · exact nomatch e.symm y
    have h_only : interlacing 0 = {0} := by simp [interlacing]
    obtain rfl : t = c y := Subsingleton.elim t (c y)
    -- Write both weights as finitely supported functions, the form that `alternant_succ` takes.
    change _ * alternant (x ∘ e) ⇑(0 : ℕ →₀ ℕ) =
      alternant (x ∘ e) ⇑((columnWeight τ h).curry (c y))
    -- Expand both alternants at the index of `y`; the common factor `± ∏ (x a - x y)` cancels and
    -- the two sums over `γ` are compared term by term.
    rw [alternant_succ _ (antitone_columnWeight_curry τ h (c y)) (e.symm y),
      ← (interlacing _).sum_coe_sort, alternant_succ 0 antitone_const (e.symm y),
      h_only, mul_left_comm, Fintype.sum_sigma, univ.sum_mul]
    congr with γ
    -- For each `γ` use the identity for the other rows, enumerated by `e` with `y` left out.
    let e' : Fin N ≃ {a : m // a ≠ y} :=
      .optionSubtype _ ⟨(finSuccEquiv' (e.symm y)).symm.trans e, e.apply_symm_apply y⟩
    have h_rest : (∑ i : ι γ, ∏ j : J, ∏ s : Fin (k γ j), x (I γ i j s)) *
        alternant (fun i : Fin N ↦ x (e' i)) 0 =
          alternant (fun i : Fin N ↦ x (e' i)) fun n : ℕ ↦ columnWeight τ (k γ) (c y, n) :=
      (hI γ).character (c y) N e' fun a ↦ x a
    -- `e'` is `e` composed with the embedding that skips the index of `y`.
    have h_e' : (fun i : Fin N ↦ x (e' i)) = (x ∘ e) ∘ (e.symm y).succAbove := by
      simp [funext_iff, e', finSuccEquiv'_symm_some]
    rw [h_e'] at h_rest
    -- The weight lowered by `γ` is that of `k γ` (`h_weight γ`), and a lift adds `x y ^ |γ|` to the
    -- product over the entries (`h_monomial`); so both sides are `x y ^ |γ|` times the sides of
    -- `h_rest`.
    have h_lowered : (⇑((columnWeight τ h).curry (c y)) - ⇑γ.val) =
        fun n : ℕ ↦ columnWeight τ (k γ) (c y, n) := by
      simp [funext_iff, h_weight γ, Prod.mk_right_injective]
    rw [h_lowered, ← h_rest]
    simp [h_monomial, ← univ.mul_sum, mul_assoc]

end New.GL

end MinorBasis

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral, congruence and unitary matrix groups over a ring, with their topology

The file opens with a few general facts on induction, reindexing, compact, open and closed sets, and
integrability.

* `New.intGL`, `New.congruenceGL`: the matrices of `GL n R` that are invertible over a subring `O`,
  and the congruence subgroups among them; `New.intGL.toMatrix` reads such a matrix over `O`, and
  `New.intGL.map` applies a ring map out of `O`.
* `New.U`: the unitary group of a matrix `J`, the `g` in `GL n R` with `gᴴ * J * g = J`, with change
  of ring `New.U.map`, change of basis `New.U.conj` and determinant `New.U.det`.
* `New.U.isClosedEmbedding_coe`: for invertible `J`, `U J` is closed in the space of matrices; with
  the bound on the entries of a unitary matrix, this gives that the complex unitary group of the
  identity matrix is compact.

The file also supplies the Polish and Borel instances on units, the measurable and measure space
structures on matrices, the Polish instance on unitary groups and the Borel instance on complex
ones, local compactness of unitary groups, and the additive Haar measure on matrices.
-/

noncomputable section

attribute [fun_prop] Continuous.mul_const

open _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.MulOpposite _root_.Set _root_.Set.Notation _root_.Topology _root_.Units

variable {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E : Type _} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {f : X → E}

/-- A continuous function from a compact space `X` to a normed group is integrable for every measure
ν on `X` that is finite on compact sets. Continuity is proved automatically by default. -/
lemma New.DiscreteSeries.integrable_of_compactSpace [CompactSpace X]
    (hf : Continuous f := by fun_prop (disch := simp)) : Integrable f ν :=
  HasCompactSupport.integrable (.of_compactSpace f) hf

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.«GL» _root_.Submodule _root_.Equiv _root_.Fintype _root_.Function _root_.Sigma

variable {Φ : Type}
  {R S F : Type _} [CommRing R] [CommRing S] [Fintype Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : Φ → ℕ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) (x : ∀ τ : Φ, n τ → R)

/-! ### The standard basis of ∇ -/

/-- Let ι be a finite alphabet and fix a shape with `k h` columns of height h for each h < M. A
filling (`New.Tableau ι M k`) assigns to each column an h-tuple in ι, with no ordering condition.
Some finite set s of fillings satisfies two conditions: (a) over every commutative ring, the minor
products of the fillings in s form a basis of the span of all minor products; (b) for every
enumeration e of ι and every x : ι → ℂ, (Σ_{T∈s} x^T)·a_0(x) = a_λ(x), where x^T is the product of x
over the entries of T, a is the alternant `New.GL.alternant`, and λ(i) = Σ_{i<h<M} k(h). -/
lemma exists_isTableauBasis {ι : Type} [Fintype ι] {M : ℕ} {k : ℕ → ℕ} :
    ∃ s : Finset (Tableau ι M k), IsTableauBasis s := by
  classical
  -- `exists_isStdMinorFamily`, with one colour and `k h` columns of each height `h`, gives a
  -- standard family `I` of fillings: its minor products are independent and span `nabla` over
  -- every ring and satisfy the character formula. Read it as a set of fillings.
  let J : Type := Σ _ : Unit, Σ h : Fin M, Fin (k h)
  obtain ⟨ι', h_fintype, I, hI⟩ :=
    exists_isStdMinorFamily (J := J) (m := ι) 0 fst (fun j ↦ j.snd.fst)
  let fill (i : ι') : Tableau ι M k := fun h j s ↦ I i ⟨(), h, j⟩ s
  have h_prod (R : Type) [CommRing R] : tableauPoly R id ∘ fill = fun i ↦ minorProduct R (I i) :=
    funext fun i ↦ by simp [fill, J, tableauPoly, minorProduct, Fintype.prod_sigma]
  have h_indep (R : Type) [CommRing R] : LinearIndependent R (tableauPoly R id ∘ fill) := by
    rw [h_prod R]
    exact hI.linearIndependent R
  -- Independent vectors are distinct, so distinct indices give distinct fillings.
  have fill_inj : Injective fill := .of_comp (h_indep ℤ).injective
  refine ⟨univ.map ⟨fill, fill_inj⟩,
    .of_linearIndepOn_of_mem_span_of_character (fun R _ ↦ ?_) (fun R _ T ↦ ?_) ?_⟩
  · simpa using (linearIndepOn_univ_iff.mpr (h_indep R)).image_of_comp
  · -- The minor product of any filling `T` lies in `nabla` for this weight, so in the span.
    let cols_T : ColouredTableau (J := J) 0 fst (fun j ↦ j.snd.fst) :=
      fun j s ↦ ⟨T j.snd.fst j.snd.snd s, rfl⟩
    have h_tableau : tableauPoly R id T = minorProduct R cols_T := by
      simp [tableauPoly, minorProduct, cols_T, J, Fintype.prod_sigma]
    rw [h_tableau]
    simpa [← Set.range_comp, h_prod] using
      hI.nabla_le_span R (minorProduct_mem_nabla cols_T)
  · simpa [fill, J, Fintype.prod_sigma, ← diagramWeight_eq_columnWeight, diagramWeight_apply] using
      hI.character ()

/-- Over a finite alphabet `ι`, consider the set of fillings chosen by `Classical.epsilon` (heights
below `M`, `k h` columns of height `h`), which is the set behind `BasisTableau`. This set is a
standard set: (a) over every commutative ring its minor products form a basis of the span of all
minor products; (b) for every enumeration of the rows and every x : ι → ℂ, (Σ_{T∈s} x^T)
a_0(x) = a_λ(x). Here x^T is the product of x over the entries of T, a is the alternant, and λ(i) is
the sum of k(h) over i < h < M.

A weaker form of the standard basis theorem for products of minors. The basis is chosen abstractly,
not described by standard tableaux. -/
lemma isTableauBasis_epsilon {ι : Type} [Fintype ι] {M : ℕ} {k : ℕ → ℕ} :
    IsTableauBasis (Classical.epsilon IsTableauBasis : Finset (Tableau ι M k)) :=
  Classical.epsilon_spec exists_isTableauBasis

/-- The minor products of the chosen fillings `New.BasisTableau` are linearly independent over
every ring. -/
lemma linearIndependent_basisTableau {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {k : ℕ → ℕ}
    (R : Type) [CommRing R] :
    LinearIndependent R fun T : BasisTableau ι M k ↦ tableauPoly R id T.val := by
  -- `BasisTableau ι M k` is the subtype of the members of the chosen set.
  exact (isTableauBasis_epsilon (ι := ι) (M := M) (k := k)).linearIndepOn R

/-- Over any commutative ring `R`, the polynomials `nablaBasis R n κ` are linearly independent. For
a family `i` of chosen standard fillings, `nablaBasis R n κ i` is the product over places `τ` of the
minor product of `i τ` in the rows of block `τ`.

Part of the standard basis theorem for Schur (dual Weyl) modules over any ring. -/
lemma linearIndependent_nablaBasis [DecidableEq Φ] : LinearIndependent R (nablaBasis R n κ) := by
  -- Induction on the number of places. Single out a place `τ` and view polynomials in all rows as
  -- polynomials in the rows of the other places, over the polynomials in the rows of `τ`; then a
  -- basis product is a scalar (its factor at `τ`) times a basis product for the other places.
  induction hk : card Φ using Nat.strongRec generalizing Φ R with | ind k ih => ?_
  rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨τ⟩⟩
  · -- With no place there is a single, empty product, equal to `1`.
    exact .of_subsingleton' default fun r h_zero ↦ by
      simpa [nablaBasis, univ_eq_empty, ← C_mul'] using h_zero
  let P : Type := MatrixPoly (n τ) R
  let split : MatrixPoly (Σ σ, n σ) R →ₐ[R] MatrixPoly (Σ σ : {σ // σ ≠ τ}, n σ) P :=
    aeval fun (⟨σ, a⟩, j) ↦
      if hσ : σ = τ then C (X ⟨cast (congrArg n hσ) a, j⟩) else X ⟨⟨⟨σ, hσ⟩, a⟩, j⟩
  -- The factors at `τ` are independent over `R` by the choice of the standard set, the products
  -- over the other places are independent over the larger ring by induction.
  have h_card_lt : card {σ : Φ // σ ≠ τ} < k :=
    (card_subtype_lt (x := τ) fun h_ne ↦ h_ne rfl).trans_eq hk
  have h_rest : LinearIndependent P (nablaBasis P (fun σ : {σ : Φ // σ ≠ τ} ↦ n σ) fun σ ↦ κ σ) :=
    ih _ h_card_lt rfl
  -- `split` carries each basis product to the corresponding product of the two families.
  have h_split (i : WeylIndexFamily n κ) :
      split (nablaBasis R n κ i) =
        (tableauPoly R id (i τ).val : P) •
          nablaBasis P (fun σ : {σ : Φ // σ ≠ τ} ↦ n σ) (fun σ ↦ κ σ) (fun σ ↦ i σ) := by
    have h_ne (σ : {σ : Φ // σ ≠ τ}) : (σ : Φ) ≠ τ := σ.prop
    simp [P, split, nablaBasis, prod_eq_mul_prod_subtype_ne _ τ, h_ne, tableauPoly, minor, ← C_mul',
      RingHom.map_det, Matrix.map, AlgHom.map_det]
  have h_one :
      LinearIndependent R fun T : BasisTableau (n τ) (rankAt n τ) (κ τ) ↦ tableauPoly R id T.val :=
    linearIndependent_basisTableau R
  refine .of_comp split.toLinearMap
    ((linearIndependent_equiv' (piSplitAt τ _) ?_).mpr (linearIndependent_smul h_one h_rest))
  funext i
  exact (h_split i).symm

omit [Fintype Φ]
  [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- For I a tuple of |n_τ| rows of n'_τ, the substitution y ↦ zy sends the minor on rows I
(determinant of the variables in rows (τ, I a) and columns 0, …, |n_τ|−1) to det(z_τ[I, ·]) times
the minor on the rows of n_τ, both taken in the fixed enumeration `New.GL.rowEquivFin n τ` of
n_τ. -/
lemma GL.rowSubst_minor (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (τ : Φ)
    (I : Fin (Fintype.card (n τ)) → n' τ) :
    rowSubst z (minor R fun a : Fin (Fintype.card (n τ)) ↦ ⟨τ, I a⟩) =
      det ((z τ).submatrix I (rowEquivFin n τ).symm) •
        minor R fun a : Fin (Fintype.card (n τ)) ↦ ⟨τ, (rowEquivFin n τ).symm a⟩ := by
  -- The substitution multiplies the matrix of variables on the left by the rows `I` of `z τ`.
  simp [rowSubst, reindex_equiv (rowEquivFin n τ).symm, ← C_mul', minor, AlgHom.map_det, Matrix.map,
    RingHom.map_det, ← det_mul]
  -- Both sides are the determinant of the same matrix: once entrywise, once as a product.
  show (of fun (a b : Fin (Fintype.card (n τ))) ↦ ∑ c : Fin (Fintype.card (n τ)),
        C (z τ (I a) ((rowEquivFin n τ).symm c)) *
          X ((⟨τ, (rowEquivFin n τ).symm c⟩ : Σ σ : Φ, n σ), (b : ℕ))).det =
      ((of fun (a c : Fin (Fintype.card (n τ))) ↦ C (z τ (I a) ((rowEquivFin n τ).symm c))) *
        of fun (c b : Fin (Fintype.card (n τ))) ↦
          X ((⟨τ, (rowEquivFin n τ).symm c⟩ : Σ σ : Φ, n σ), (b : ℕ))).det
  refine congrArg det (Matrix.ext fun a b ↦ ?_)
  rw [Matrix.mul_apply]
  simp

/-- Substituting y ↦ g y, for square matrices g_τ of size n_τ, multiplies the product
∏_τ det(y_τ)^{e_τ} of determinants by the scalar ∏_τ det(g_τ)^{e_τ}. -/
@[simp]
lemma rowSubst_detPow : rowSubst g (detPow R n e) = (∏ τ : Φ, (g τ).det ^ e τ) • detPow R n e := by
  simp [rowSubst_minor, mul_pow, detPow, ← C_mul', prod_mul_distrib]

variable [DecidableEq Φ]

/-- Over any commutative ring R and for any exponents e_τ, the polynomials b_i · ∏_τ
det(y_τ)^{e_τ}, with b_i the basis minor products for κ, are linearly independent over R. -/
lemma GL.linearIndependent_nablaBasis_mul_detPow :
    LinearIndependent R fun i : WeylIndexFamily n κ ↦ nablaBasis R n κ i * detPow R n e :=
  linearIndependent_nablaBasis.map_injOn (LinearMap.mulRight R (detPow R n e))
    isRegular_detPow.right.injOn

/-! ### Characterisation of Schur matrices and diagonal matrices -/

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in
/-- For equal row families no extra power of the determinants occurs. -/
@[simp]
lemma schurDetExp_self : schurDetExp n n κ = 0 := funext (by simp [schurDetExp])

/-- Let M be a matrix whose row i gives coordinates of b'_i(zy) in the family
b_j(y)·∏_τ det(y_τ)^{d_τ}, with b, b' the basis products `New.nablaBasis` for the rows n and n' and
d = `New.schurDetExp`. Then M is the Schur matrix S_κ(z): the family is linearly independent, so
these coordinates are unique. -/
lemma GL.schur_eq_of_expansion {M : Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R}
    {z : ∀ τ : Φ, Matrix (n' τ) (n τ) R}
    (h_expand : ∀ i : WeylIndexFamily n' κ,
      ∑ j : WeylIndexFamily n κ, M i j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        rowSubst z (nablaBasis R n' κ i)) :
    schur κ z = M := by
  -- Row `i` of either matrix holds coordinates of the same polynomial in an independent family.
  funext i
  apply (linearIndependent_nablaBasis_mul_detPow _).fintypeLinearCombination_injective
  exact (sum_schur_smul_eq_rowSubst_of_exists κ z i ⟨M i, h_expand i⟩).trans (h_expand i).symm

/-! ### Base change and multiplicativity -/

end New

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

/-! ## Continuity of Schur matrices -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.PointsOfProperSchemes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

section SpecOver

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism

namespace New.specOver

variable {R C D E : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing E] [Algebra R C]
  [Algebra R D] [Algebra R E] (φ : C →ₐ[R] D) (ψ : D →ₐ[R] E)

/-- For an R-algebra homomorphism φ: C→D, the induced morphism Spec D → Spec C of schemes over
Spec R. -/
noncomputable def map : specOver R D ⟶ specOver R C :=
  homMk (Spec.map (ofHom φ)) (by simp [← Spec.map_comp, ← ofHom_comp])

@[reassoc]
lemma map_comp : map ψ ≫ map φ = map (ψ.comp φ) := ext (Spec.map_comp ..).symm

@[simp]
lemma map_id : map (AlgHom.id R C) = 𝟙 (specOver R C) := ext (Spec.map_id _)

end New.specOver

end SpecOver

/-! ## The ideal cutting out the locus of a closed subscheme -/

/-! ## Properness of the functor of points of a proper scheme -/

/-!
## Separatedness, affine covers and étale atlases for points

The passage from schemes to functors of points: for a scheme `W` over `Spec R` and an `R`-algebra
`k`, `New.Variety.algPointsOf k R W` sends a `k`-algebra `A` to `W(A)`.

* `New.Variety.isOpenSubfunctor_of_landsIn`: the points that land in an open subset form an open
  subfunctor.
-/

/-!
## Homomorphisms from relations total on an fpqc cover

`New.Variety.exists_hom_of_rel` uses that representable functors are sheaves for the fpqc topology.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.IsogenyFlatness
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

open _root_.Ideal in
/-- Let R be a local ring with maximal ideal 𝔪, and L an R-algebra such that L ⧸ 𝔪L is reduced.
For a minimal prime q over 𝔪L, the ideal 𝔪 generates the maximal ideal of the localisation of L
at q. -/
lemma Ideal.map_maximalIdeal_eq_maximalIdeal_of_mem_minimalPrimes {R L : Type} [CommRing R]
    [IsLocalRing R] [CommRing L] [Algebra R L] {q : Ideal L} [q.IsPrime]
    (hq : q ∈ ((maximalIdeal R).map (algebraMap R L)).minimalPrimes)
    (h_red : IsReduced (L ⧸ (maximalIdeal R).map (algebraMap R L))) :
    (maximalIdeal R).map (algebraMap R (Localization.AtPrime q)) =
      maximalIdeal (Localization.AtPrime q) := by
  -- In the localisation, the radical of the extension of 𝔪L is the extension of q, which is the
  -- maximal ideal; and 𝔪L is a radical ideal, since L ⧸ 𝔪L is reduced.
  have h_rad : (((maximalIdeal R).map (algebraMap R L)).map
      (algebraMap L (Localization.AtPrime q))).radical =
        q.map (algebraMap L (Localization.AtPrime q)) :=
    radical_map_of_mem_minimalPrimes (Localization.AtPrime q) _ _ hq
  rwa [← map_radical q.primeCompl, ((isRadical_iff_quotient_reduced _).2 h_red).radical,
    Ideal.map_map, map_eq_maximalIdeal q (Localization.AtPrime q)] at h_rad
end GRHReadable
end


