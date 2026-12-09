-- Prove2me | Definitions.hex_58.hex_ea.Def_GRHReadableT009
-- name    : GRHReadableT009
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:17:48.460634+00:00
-- url     : https://prove2.me/theorems/58eabefc-c38f-5d3b-9257-210d5c153094
-- title:
--   Definitions bundle GRHReadableT009 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 166 declarations of that development: 51 definitions, 5 inductive types or structures, 8 instances and 102 theorems. The definitions and types are `GRHReadable.New.HasFiniteCosets`, `GRHReadable.New.IsHeckeFunction`, `GRHReadable.New.Period.OFlat.untiltRoot`, `GRHReadable.New.Period.axRadius`, `GRHReadable.New.QZ.expUnit`, `GRHReadable.New.Shape.indexX₀`, `GRHReadable.New.Shape.r`, `GRHReadable.New.Variety.AllBijective`, `GRHReadable.New.Variety.BijectiveUpTo`, `GRHReadable.New.Variety.Comparison.IsBijective`, `GRHReadable.New.Variety.Comparison.trans`, `GRHReadable.New.Variety.Devissage`, `GRHReadable.New.Variety.H.mapHom`, `GRHReadable.New.Variety.HasZariskiDescent`, `GRHReadable.New.Variety.IsClosedClass`, `GRHReadable.New.Variety.IsCohomDense`, `GRHReadable.New.Variety.IsCohomEquiv`, `GRHReadable.New.Variety.IsComparableRing`, `GRHReadable.New.Variety.IsCover`, `GRHReadable.New.Variety.IsPointwiseSurjective`, `GRHReadable.New.Variety.IsTest`, `GRHReadable.New.Variety.IsZariskiLocallyTop`, `GRHReadable.New.Variety.LongExactSeq`, `GRHReadable.New.Variety.LongExactSeq.Hom`, `GRHReadable.New.Variety.LongExactSeq.contravariant`, `GRHReadable.New.Variety.LongExactSeq.covariant`, `GRHReadable.New.Variety.LongExactSeq.rotate`, `GRHReadable.New.Variety.LongExactSeq.rotateMap`, `GRHReadable.New.Variety.StepwiseFourLemma`, `GRHReadable.New.Variety.TestRing`, `GRHReadable.New.Variety.TotalH.mapThenComp`, `GRHReadable.New.Variety.affineSpace`, `GRHReadable.New.Variety.cech`, `GRHReadable.New.Variety.cech.proj`, `GRHReadable.New.Variety.cechFunctor`, `GRHReadable.New.Variety.freeAb.homEquiv`, `GRHReadable.New.Variety.freeAbMap`, `GRHReadable.New.Variety.isoOfAppBijective`, `GRHReadable.New.Variety.sigma`, `GRHReadable.New.Variety.sigma.desc` and 16 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.Adelic.QuotientMeasure.Basic`, `Lib.Adelic.Unitary.Defs`, `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.Places.DecompositionCyclotomic`, `Lib.ClassField.Places.ProfiniteGalois`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Etale.DenseSubfunctors`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.GLn.SchurModule.Basic`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Algebra.MultivariatePolynomials`, `Lib.General.Geometry.EtaleCharts`, `Lib.General.Geometry.GeometricPoints`, `Lib.General.Groups.BesselGroups`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Groups.ProfiniteCharacters`, `Lib.General.LinearAlgebra.HermitianMatrices`, `Lib.General.NumberTheory.EmbeddingsAndDifferent`, `Lib.PadicHodge.PeriodRings.Ainf`, `Lib.PadicHodge.PeriodRings.AxTheorem`, `Lib.Shimura.ComplexTheta.AppellHumbertData`.
--
--   **Imports.** It imports the bundles `GRHReadableT000`, `GRHReadableT001` and `GRHReadableT002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT015`, `GRHReadableT016`, `GRHReadableT017`, `GRHReadableT018`, `GRHReadableT019`, `GRHReadableT020` and `GRHReadableT021`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000
import Definitions.hex_df.hex_e9.Def_GRHReadableT001
import Definitions.hex_bb.hex_fc.Def_GRHReadableT002

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite adeles of number fields: topology, idempotents, functoriality and base change

This file develops the finite adeles `New.𝔸f E` of a number field `E` and their subring `New.Ô E` of
integral adeles. The valuation `Valued.v` of a completion, written `v`, is multiplicative with
values in `ℤᵐ⁰` (the integers, written multiplicatively by `exp`, with a zero adjoined), so that
integral elements have `v ≤ 1`. The file covers the topology of completions and finite adeles, and
the idempotents `New.idem` of sets of places. It also covers functoriality along embeddings of
number fields through `New.adeleMap`, and base change along an extension `L / K`. For CM fields,
complex conjugation `star` is extended to places and finite adeles, and commutes with
`New.adeleMap`; it induces maps `New.conjLoc` between the completions at conjugate places.

## Main definitions and results

* `New.FinPlace`, `New.LocField`, `New.LocInt`, `New.ResField`: finite places, completions, their
  integers and residue fields; `New.𝔸f`, `New.Ô`: finite adeles and integral finite adeles;
  `New.evalAt w` is the ring homomorphism taking a finite adele to its component in the completion
  `New.LocField w`.
* `New.isCompact_Ô`, `New.isOpen_Ô`: the integral adeles `New.Ô E` are compact and open.
* `New.denseRange_algebraMap_Ô`, `New.denseRange_algebraMap_finAdele`: `𝓞 E` is dense in `Ô E` and
  `E` is dense in the finite adeles (strong approximation), which are a Polish space.
* `New.adeleCombination`: for a basis `b` of `L / K`, the map `(a i) ↦ ∑ a i • b i` from `ι → 𝔸f K`
  to `𝔸f L`.
* `New.isHomeomorph_adeleCombination`: this map is a homeomorphism.
* `New.mem_range_finAdeleIncl_iff`: for `L / K` Galois, the adeles fixed by `Gal(L/K)` are those
  from `K`.

## Relation to the literature

Known result: the topology of the finite adeles of a number field, strong approximation and base
change. Base change is proved for finite adeles only, and the full adeles are those of totally
complex fields with chosen embeddings.

Source: J. W. S. Cassels, Global Fields, in Cassels-Fröhlich, Algebraic Number Theory, 1967, ch. II
§§14-16; A. Weil, Basic Number Theory, ch. IV.
-/

noncomputable section

/-!
## Places, completions, adeles and CM fields

* `New.𝔸`: the adeles with one factor `ℂ` for each infinite place (meant for totally complex
  fields). The diagonal embedding `New.toAdele` depends on the choice of embeddings
  `New.PlaceEmbedding`; `New.CMType` is a CM number field with such a choice.
* For a CM field, `star` is complex conjugation on the integers and the places, and `New.conjLoc`
  is the map that it induces between the completions at conjugate places;
  `New.HasPrimitiveRoot5040` is the class of CM fields that contain a primitive root of unity of
  order `5040`.
-/

section AdeleDefs

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.IsDedekindDomain _root_.Ideal.IsDedekindDomain _root_.Filter _root_.Valued _root_.NumberField.IsCMField _root_.RestrictedProduct _root_.Set _root_.NumberField.Set _root_.IsLocalRing _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.WithZeroTopology _root_.WithZero _root_.IsDedekindDomain.HeightOneSpectrum.adicCompletion _root_.UniformSpace.Completion
open scoped _root_.Classical

namespace New

variable (E : Type*) [Field E]

export PlaceEmbedding (Φ mk_Φ)

variable [NumberField E]

variable {E} (w : FinPlace E)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
  {w : FinPlace K} (x : 𝓞 K)

/-! ### Valuations on the completions -/

attribute [local simp] _root_.GRHReadable.New.v_algebraMap_eq_valuation
/-- Only finitely many finite places of K divide a given nonzero natural number n. -/
lemma finite_natCast_mem (n : ℕ) [NeZero n] : {v : FinPlace K | (n : 𝓞 K) ∈ v.asIdeal}.Finite := by
  simp [← dvd_span_singleton, finite_factors, NeZero.ne]

/-! ### Functoriality in the number field -/

/-! ### CM fields: complex conjugation and roots of unity -/

end New

end AdeleDefs

/-!
## Topology of local fields and finite adeles

* Local fields: the residue field has order `w.q` (`New.card_ResField`), so `New.LocField w` is
  proper and its ring of integers `New.LocInt w` is compact.
* `New.mem_nhds_zero_finAdele_iff`: the sets `N * Ô E`, for `N ≠ 0` natural, are a basis of
  neighbourhoods of `0`.
-/

/-!
## Idempotents of sets of places and units of the integral adeles

* `New.idem`: the idempotent of a set of places; `New.isUnit_Ô`: a unit of the integral adeles is
  an element with valuation `1` at every place.
* For a CM field, complex conjugation `star` acts on places and on adeles (through `New.conjLoc`).
  It carries the valuation at a place to that at the conjugate place, keeps the order of the residue
  field and permutes the idempotents (`New.v_star_apply`, `New.q_star`, `New.star_idem`).
-/

/-!
## Functoriality under embeddings of number fields

* `New.FinPlace.comap_surjective`: every place has a place above it.

Identities between adelic maps are checked on the field, which is dense
(`New.denseRange_algebraMap_finAdele`).
-/

/-!
## Base change of finite adeles and Galois descent

Base change of finite adeles along an extension `L / K` of number fields.
-/

section AdeleBaseChange

open _root_.Algebra _root_.Module _root_.Basis _root_.Module.Basis _root_.IsTopologicalAddGroup _root_.IsRightUniformAddGroup

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The map of finite adeles induced by an embedding of number fields is injective. -/
lemma adeleMap_injective (f : K →+* L) : Function.Injective (adeleMap f) := by
  -- Every place of `K` lies under a place of `L`, and maps of completions are injective.
  intro x y hxy
  ext1 u
  obtain ⟨w, hw⟩ := FinPlace.comap_surjective f u
  exact (locMap f hw).injective (by rw [← adeleMap_apply, ← adeleMap_apply, hxy])

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace

end New

end AdeleBaseChange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.QuotientMeasure.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Quotient measures via cutoffs: unfolding, covolume, unimodularity, periodic means

A group `H` with a measure `ν` acts on a measure space `(X, μ)`. Integration over `H \ X` is done on
`X` itself. A cutoff (`New.IsCutoff ν β`) is a measurable `β : X → [0, ∞]` with
`∫ β (h • x) dν(h) = 1` for every `x`. For a discrete subgroup `Γ` of a group `G` with counting
measure, and a Haar measure `μ` on `G`, `Γ.quotMeasure μ` integrates over `Γ \ G`, and its total
mass is the covolume of `Γ`.

## Main definitions and results

* `New.orbitMeasure`: the measure `β μ` on `X`, for the chosen weight `β = New.chosenCutoff ν`. It
  is meant for `H`-invariant integrands, and for actions where a cutoff exists (`New.HasCutoff`);
  then `β` is a cutoff (`New.isCutoff_chosenCutoff`).
* `New.IsCutoff.measurePreserving`, `New.measurePreserving_orbitMeasure`: the map `(x, h) ↦ h • x`
  carries `(β μ) × ν` to `μ`; the other results on unfolding follow from this and Fubini's theorem.
* `New.identDistrib_orbitMeasure_of_unfold`, `New.identDistrib_orbitMeasure`: invariant functions
  have the same distribution for every measure that unfolds to `μ`. So the choice of cutoff does not
  matter when `ν` is inversion invariant and `μ` is invariant, both s-finite.
* `New.integral_quotMeasure_tsum`: `∫_{Γ\G} ∑_γ f(γ g) = ∫_G f`.
* `New.isMulRightInvariant_of_finite_covolume`: a group with a discrete subgroup of finite covolume
  is unimodular.
* `New.quotMean_tsum_eq_integral`: the mean of `x ↦ ∑ γ, F (γ + x)` is `∫ F dμ` divided by the
  covolume.

## Relation to the literature

Known result: Invariant integration on a quotient (Weil's formula), unfolding and unimodularity.
Here the quotient integral is integration against a measurable weight of total mass one on each
orbit, so no orbit space or section is needed to define it; existence is proved for proper actions
and for discrete subgroups. Source: O. Kallenberg, Invariant measures and disintegrations with
applications to Palm and related kernels, Probab. Theory Related Fields 139 (2007) 285-310 (as
cited in D. Gentner, G. Last, Math. Z. 267 (2011), §2); for the classical form, N. Bourbaki,
Intégration VII, 1963.
-/

/-!
## Cutoff weights and the quotient measure

* `Subgroup.IsCocompact`: every element of `G` has a translate by the subgroup in a fixed compact
  set.

The definitions have additive versions, except `Subgroup.FixesLeft`.
-/

/-!
## Independence of the cutoff and unfolding

* `New.lintegral_orbitMeasure_lintegral`: unfolding for lower integrals,
  `∫_{H\X} ∫_H f(h • x) = ∫_X f`.
-/

/-!
## Existence of cutoffs and unfolding a sum over a discrete subgroup

* `New.hasCutoff_of_proper`: a proper action on a σ-compact Hausdorff space has a cutoff.
* `New.hasCutoff_count`: a discrete subgroup `Γ` acting on `G` by left translation has a cutoff.
-/

section CutoffExistence

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.ENNReal

namespace New

variable {I H X G : Type*} [MeasurableSpace I] [MeasurableSpace H] [Countable I] [Group G]
  [MeasurableSingletonClass I] [MeasurableSingletonClass H] [MeasurableSpace X] [TopologicalSpace G]

/-! ### Counting measure and sums of weights -/

variable (Γ N : Subgroup G) [DiscreteTopology Γ] [Group H] [MulAction H X] [MeasurableMul H]
  [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν] [IsMulRightInvariant ν] [TopologicalSpace H]

/-! ### Existence of cutoffs -/

/-! ### Cosets of a subgroup and subgroups of discrete subgroups -/

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ]

/-! ### Discrete subgroups of a locally compact group -/

/-- For a discrete subgroup `Γ` of `G`, a left Haar measure `μ` and an integrable `f`, the sum
`g ↦ ∑' γ, f (γ * g)` is integrable for the quotient measure on `Γ \ G`. -/
lemma integrable_quotMeasure_tsum {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g : G ↦ ∑' γ : Γ, f (γ * g)) (Γ.quotMeasure μ) := by
  -- The map `(g, γ) ↦ γ * g` carries the product of the quotient measure with the counting
  -- measure to `μ`; integrals against the counting measure are sums.
  obtain ⟨h_prod, -⟩ :
      Integrable (fun p : G × Γ ↦ f (p.2 * p.1)) ((Γ.quotMeasure μ).prod count) ∧
      ∫ g : G, ∫ γ : Γ, f (γ * g) ∂count ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ :=
    (measurePreserving_orbitMeasure (ν := (count : Measure Γ))).fubini hf
  simpa only [integral_count_eq_tsum] using h_prod.integral_prod_left

/-- For a discrete subgroup `Γ` of `G`, a left Haar measure `μ` and an integrable `f`, the
integral of `g ↦ ∑' γ, f (γ * g)` over `Γ \ G` is `∫ f dμ`. -/
lemma integral_quotMeasure_tsum_eq {f : G → ℂ} (hf : Integrable f μ) :
    ∫ g : G, ∑' γ : Γ, f (γ * g) ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ := by
  -- Fubini along `(g, γ) ↦ γ * g`.
  obtain ⟨-, h_fubini⟩ :
      Integrable (fun p : G × Γ ↦ f (p.2 * p.1)) ((Γ.quotMeasure μ).prod count) ∧
      ∫ g : G, ∫ γ : Γ, f (γ * g) ∂count ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ :=
    (measurePreserving_orbitMeasure (ν := (count : Measure Γ))).fubini hf
  simpa only [integral_count_eq_tsum] using h_fubini

/-- Unfolding of a sum over a discrete subgroup `Γ` of `G`, for a left Haar measure `μ` and an
integrable `f`: `g ↦ ∑' γ, f (γ * g)` is integrable for the quotient measure on `Γ \ G`, and its
integral is `∫ f dμ`. This is Weil's integration formula for a discrete subgroup. -/
lemma integral_quotMeasure_tsum {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g : G ↦ ∑' γ : Γ, f (γ * g)) (Γ.quotMeasure μ) ∧
      ∫ g : G, ∑' γ : Γ, f (γ * g) ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ :=
  ⟨integrable_quotMeasure_tsum Γ hf, integral_quotMeasure_tsum_eq Γ hf⟩

end New

end CutoffExistence

/-!
## Transport along equivariant measure preserving maps

Integrals over a quotient `H \ X` are integrals against the measure `New.orbitMeasure ν μ`, which is
`μ` weighted by a chosen cutoff. It depends on that choice, so only invariant functions have a well
defined distribution; results are stated with `IdentDistrib`.

* `New.identDistrib_orbitMeasure_comp`: change of variables along an equivariant measure preserving
  map.
-/

/-!
## Unimodularity and finite covolume of cocompact discrete subgroups

* `New.isFiniteMeasure_quotMeasure_of_cocompact`: a cocompact discrete subgroup has finite covolume.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

namespace New

section Matrices

variable {m n R S : Type*} [DecidableEq n]

/-! ### Special matrices -/

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R}

/-! ### Integral matrices and congruence subgroups -/

variable {f : O →+* S} {k : intGL n O}

/-- An integral matrix `k` maps to `1` under `f` if and only if `f` kills every entry of
`k - 1`, read in `O`. -/
lemma intGL.map_eq_one :
    map f k = 1 ↔ ∀ i j : n, f (toMatrix k i j - toMatrix (1 : intGL n O) i j) = 0 := by
  simp only [← map_one (map f), GeneralLinearGroup.ext_iff, map_apply, map_sub, sub_eq_zero]

/-- For an O-submodule M of R and a map e of index sets, the group of matrices in GL_n(O) whose
rows e(i) are congruent to those of 1 modulo M; for e the identity, the principal congruence
subgroup of level M. -/
def congruenceGL (M : Submodule O R) (e : m → n) : Subgroup (GL n R) :=
  Subgroup.ofDiv {g ∈ intGL n O | ∀ (i : m) (j : n), (g.1 - 1) (e i) j ∈ M} ⟨1, by simp⟩ <| by
    rintro g ⟨hg, hg_row⟩ k ⟨hk, hk_row⟩
    refine ⟨div_mem hg hk, fun i j ↦ ?_⟩
    -- `g k⁻¹ - 1 = ((g - 1) - (k - 1)) k⁻¹`, and `k⁻¹` has entries in `O`.
    have h_eq : (g * k⁻¹).1 - 1 = ((g.1 - 1) - (k.1 - 1)) * k⁻¹.1 := by simp [sub_mul]
    rw [h_eq, mul_apply]
    refine sum_mem fun l _ ↦ ?_
    rw [mul_comm]
    exact M.smul_mem ⟨k⁻¹.val l j, (mem_intGL.mp hk).right l j⟩ (sub_mem (hg_row i l) (hk_row i l))

end Matrices

/-! ### Unitary groups -/

/-! ### Topology of unitary groups -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
namespace GRHReadable.AddChar end GRHReadable.AddChar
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

section AdditiveCharDefs

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.FourierTransform _root_.Algebra _root_.GRHReadable.AddChar _root_.AddChar _root_.QuotientAddGroup

namespace New

variable (E : Type*) [Field E] [NumberField E]

/-! ### The standard additive character and the mass of the integral adeles -/

variable {E} {n : Type*} (w : FinPlace E) [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

instance instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU : PolishSpace (U J) where

instance instIsAddHaarMeasureLocFieldVolume : IsAddHaarMeasure (volume (α := LocField w)) := isAddHaarMeasure_addHaarMeasure _

/-! ### The finite character, and further instances -/

end New

end AdditiveCharDefs

/-! ## Rational points as a cocompact lattice of covolume one -/

section RationalLattice

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField.InfinitePlace _root_.NumberField.IsTotallyComplex _root_.Metric _root_.GRHReadable.Matrix _root_.Matrix _root_.QuotientAddGroup
open scoped _root_.Pointwise

namespace New

variable (E : Type*) [Field E] [PlaceEmbedding E] [NumberField E] (m n : Type*)
  {B I : Type*} [AddCommGroup B] [AddCommGroup I] [TopologicalSpace B]
  (f : I →+ B) (C : Set B) [MeasureSpace B]

/-! ### Rational points, fundamental domains and lattices -/

/-- The additive subgroup of m×n adelic matrices that is the image of the m×n matrices over E
under the entrywise diagonal embedding. -/
def ratMatrices : AddSubgroup (Matrix m n (𝔸 E)) :=
  (toAdele (E := E)).toAddMonoidHom.mapMatrix (m := m) (n := n).range

/-! ### From a fundamental domain to a lattice -/

/-! ### The rational points of the adeles and finiteness in compact sets -/

end New

end RationalLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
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

variable {π Γ K H} {Δ : Type*} [Group Δ]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Open and compact subgroups of a topological group -/

/-- For an open subgroup `H` of a topological group `G`, a compact subset `C` of `G` meets only
finitely many cosets `g H`. -/
lemma finite_quotient_image_of_isCompact (hH : _root_.IsOpen (H : Set G)) {C : Set G} (hC : IsCompact C) :
    ((↑) '' C : Set (G ⧸ H)).Finite := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  exact (hC.image continuous_quotient_mk').finite_of_discrete

end HeckeDefs

/-!
## Coset sums, transport and composition of Hecke operators

* `New.heckeFun_comp`, `New.heckeFun_comp_inv_mul`: transport of `New.heckeFun` along a group
  homomorphism, and its behaviour under left translation.
* `New.heckeFun_mem_levelSpace`: when the image under an operator lies in a level space.
-/

section HeckeBasic

open _root_.Set _root_.Function _root_.Function.HasFiniteSupport _root_.DoubleCoset _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A : Type*}
  {G W W' : Type*} [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {π : Representation A G W} (K K' : Subgroup G) {χ' : K' →* A} (f : G → A) {v : W}
  {G' : Type*} [Group G']

/-- The function f on G is nonzero at the chosen representatives of only finitely many cosets
gK. -/
abbrev HasFiniteCosets : Prop := (support fun q : G ⧸ K ↦ f q.out).Finite

/-- The function f on G is left and right K-invariant and supported on finitely many cosets gK. -/
abbrev IsHeckeFunction : Prop :=
  HasFiniteCosets K f ∧ ∀ᵉ (g : G) (k ∈ K), f (g * k) = f g ∧ f (k * g) = f g

variable {K K' f}

/-- For a compact open subgroup K of a topological group G and g in G, the indicator function of KgK
is K-invariant on both sides and supported on finitely many left cosets of K. -/
lemma isHeckeFunction_doubleCoset [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) [CompactSpace K] (g : G) :
    IsHeckeFunction K (indicator (doubleCoset g K K) (1 : G → A)) := by
  classical
  have hK_compact : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 inferInstance
  have h_compact : IsCompact (doubleCoset g K K) :=
    (hK_compact.mul isCompact_singleton).mul hK_compact
  refine ⟨(finite_quotient_image_of_isCompact hK h_compact).subset fun q hq ↦ ?_,
    fun x k hk ↦ ⟨?_, ?_⟩⟩
  · exact ⟨q.out, support_indicator_subset hq, q.out_eq⟩
  · -- `x * k` and `x` lie in the double coset together: absorb `k` in the right factor
    simp [← inv_mul_eq_iff_eq_mul, mul_mem_cancel_right hk, indicator, mem_doubleCoset, ← mul_assoc]
  · -- likewise with the left factor
    simp [← mul_inv_eq_iff_eq_mul, mul_assoc, mul_mem_cancel_left hk, indicator, mem_doubleCoset]

end HeckeBasic

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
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

section Groups

variable {E : Type*} [Field E] [NumberField E] (n : Type*) [Fintype n] [DecidableEq n]
  (w : FinPlace E)

/-- The set of g in GL_n(E_w) with g and ϖg⁻¹ integral and det g of valuation j, where ϖ is a
uniformiser. For j at most the cardinality of n it is the GL_n(O_w)-double coset of
diag(ϖ1_j, 1). -/
def basicDoubleCoset (j : ℕ) : Set (GL n (LocField w)) :=
  {g : GL n (LocField w) |
    (∀ a b : n, v (g a b) ≤ 1) ∧ (∀ a b : n, v (g⁻¹ a b) ≤ exp 1) ∧ v g.val.det = exp (-↑j)}

end Groups

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

/-- The coboundary map in degree 0: the `R`-linear map from `M` to functions `G → M` sending `m`
to `g ↦ ρ g m - m`. -/
abbrev coboundaryMap : M →ₗ[R] G → M := LinearMap.pi fun g ↦ ρ g - LinearMap.id

/-! ### Maps induced by a compatible pair -/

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
-- module Solutions.GRHReadable.Lib.ClassField.Places.ProfiniteGalois
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Profinite Galois groups: continuity, restriction maps and the Galois correspondence

Infinite Galois theory for an abstract group. `New.IsProGalois Γ K Ω` says that the profinite group
`Γ` acts on the Galois extension `Ω / K` as its Galois group, with open stabilisers. This covers
`Gal(Ω/K)` and its closed subgroups `H` (acting over the fixed field `New.fixedFieldOf H`) at once.
`Fact (IsOpen U)` and `IsClosed H` are used as instances on subgroups.

* `New.continuous_of_equivariant_emb`: a map between such groups that is compatible with a ring
  homomorphism of the top fields is continuous.
* `New.exists_galois_restrict`, `New.isClosedEmbedding_galois_restrict`,
  `New.isOpenEmbedding_galois_restrict`: restriction maps between Galois groups, along a map of the
  top fields or to a smaller base field. The parts of the second one are
  `New.isClosedEmbedding_of_smul_eq_smul`, `New.range_eq_fixingSubgroup_of_smul_eq_smul` and
  `New.index_range_eq_finrank_of_smul_eq_smul`.
* `New.fixedFieldOf_fixingSubgroup`, `New.fixingSubgroup_fixedFieldOf`, `New.finrank_fixedFieldOf`:
  the Galois correspondence between intermediate fields and closed subgroups, with degree equal to
  index.

Notions from other files:
* `New.DiscreteUnits.ofBase`: the homomorphism from K^× to the Γ-invariants of Ω^× (both written
  additively) induced by K → Ω.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

open _root_.Function _root_.MulSemiringAction _root_.InfiniteGalois _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Units _root_.IntermediateField _root_.IsScalarTower _root_.Module _root_.Fact _root_.Subtype _root_.DFunLike _root_.MulAction _root_.Topology _root_.algebraMap

namespace New

/-- A chosen embedding of the number field K into the fixed algebraic closure `Ω` of ℚ (the constant
of the instance above, not the section variable `Ω`). -/
noncomputable def Ω.fieldEmb (K : Type*) [Field K] [NumberField K] : K →+* Ω := Classical.ofNonempty

/-! ### The topology of `Γ` and its action on `Ω` -/

/-! ### Restriction maps -/

/-! ### The Galois correspondence -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCyclotomic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

section

/-! ### Roots of unity modulo a valuation -/

/-- Let `A` be a valuation subring of a field `Ω` and `x`, `y` in `Ω` with `x ^ N = y ^ N = 1`. If
the multiplicative `A`-valuation of `x - y` is strictly smaller than that of `N`, then `x = y`. -/
lemma eq_of_pow_eq_one_of_val_sub_lt {x y : Ω} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h_val_lt : A.valuation (x - y) < A.valuation N) : x = y := by
  -- Write `x = y + a N` with `a, y` in `A`. The binomial expansion of `x ^ (N + 1)` to second order
  -- gives `-(x - y) N = (x - y) ^ 2 b` with `b` in `A`, so `x - y` divides `N` if `x ≠ y`.
  have hN_ne : N ≠ 0 := by
    rintro rfl
    simp at h_val_lt
  have hy_mem : y ∈ A := by
    rw [← A.valuation_le_one_iff, ← pow_le_one_iff hN_ne, ← map_pow, hy, map_one]
  lift y to A using hy_mem
  obtain ⟨a, ha⟩ := (A.valuation_le_iff _ _).mp h_val_lt.le
  obtain ⟨b, hb⟩ :
      (a * N) ^ 2 ∣ (y + a * N) ^ (N + 1) - y ^ N * (a * N) * (N + 1 : ℕ) - y ^ (N + 1) :=
    sq_dvd_add_pow_sub_sub (a * N) y (N + 1)
  have h_expand : x ^ (N + 1) - (x - y) * (N + 1) - y ^ (N + 1) = (x - y) ^ 2 * b := by
    simp_all [Subtype.ext_iff]
  contrapose! h_val_lt
  -- so `N` is `-b` times `x - y`, with `-b` in `A`
  have h_dvd : -(b * (x - y)) = N := by grind
  exact (A.valuation_le_iff _ _).mpr ⟨-b, by simpa using h_dvd⟩

/-- If `N` is a unit of `A` (`hN`), two `N`-th roots of unity that are congruent modulo the maximal
ideal are equal. -/
lemma eq_of_val_sub_lt_one (hN : A N = 1) {x y : Ω} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h_lt : A (x - y) < 1) : x = y :=
  eq_of_pow_eq_one_of_val_sub_lt hx hy (h_lt.trans_eq hN.symm)

end

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

variable (l)

variable {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω']
  [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'}

variable [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

open _root_.IntermediateField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.IsCyclotomicExtension

variable (Ω N)

/-! ### Roots of unity and the cyclotomic field -/

/-- An injective additive map from ℤ/N to Ω^× (written additively) whose image is the set of
elements killed by N. It sends a to ζ^a for a chosen primitive N-th root of unity ζ. Here `Ω` is
algebraically closed of characteristic 0, and `N ≠ 0`. -/
def rootPowHom :
    {f : ZMod N →+ DiscreteUnits Ω //
      Injective f ∧ ∀ y : DiscreteUnits Ω, y ∈ f.range ↔ N • y = 0} :=
  have hζ : IsPrimitiveRoot (IsUnit.unit _) N := (prim (M := Ω)).choose_spec.isUnit_unit out
  ⟨ZMod.lift N ⟨zmultiplesHom (DiscreteUnits Ω) (IsUnit.unit _), hζ.zpow_eq_one⟩,
    Subtype.val_injective.comp hζ.zmodEquivZPowers.injective,
    -- the powers of a primitive root are all the `N`-th roots of unity
    by simpa [intCast_surjective.exists, SetLike.ext_iff] using! hζ.zpowers_eq⟩

lemma isPrimitiveRoot_rootPowHom_one : IsPrimitiveRoot ((rootPowHom Ω N).val 1).toMul N := by
  obtain ⟨h_inj, -⟩ := (rootPowHom Ω N).property
  exact IsPrimitiveRoot.iff_orderOf.mpr ((addOrderOf_injective _ h_inj 1).trans (by simp))

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.AdicCompletion
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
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

noncomputable instance instPadicFieldPadicAlgCl : PadicField (PadicAlgCl p) p where

/-- A natural number prime to `p` has norm one in every normed field over `ℚ_[p]`. -/
lemma _root_.GRHReadable.Nat.Coprime.norm_natCast_eq_one (h_coprime : p.Coprime n) (F : Type*)
    [NormedField F] [PadicField F p] : ‖(n : F)‖ = 1 := by
  simpa [norm_natCast_eq_one_iff.mpr h_coprime] using norm_algebraMap' F (n : ℚ_[p])

/-! ### Divisibility by powers and adic completeness -/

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

/-!
## Extension by adic continuity and topological bases over a (p, z)-adic ring

The basis of `New.Lift.exists_adicBasis` lifts a basis of `M / I M`. By
`New.comap_span_pow_smul_le`, used twice, a combination that lies in `(p ^ n, z ^ n) M` has its
coefficients in `(p ^ n, z ^ n)`. This gives continuity.
-/

section AdicExtension

open _root_.Quot _root_.GRHReadable.Ideal _root_.Ideal _root_.Submodule _root_.Finsupp _root_.AdicCompletion _root_.SModEq _root_.Function _root_.Module

variable {S F M : Type*} [CommRing S] [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M]
  {C : Type*} [AddCommGroup C] [Module S C] (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)
instance instIsPrecompleteOfFinite_solutions [IsPrecomplete I S] [Module.Finite S M] : IsPrecomplete I M := by
  -- `M → Ŝ ⊗ M` is onto since `S → Ŝ` is, and `Ŝ ⊗ M` maps onto the completion of the finite `M`.
  refine of_surjective_iff.mp fun x ↦ ?_
  simpa using (ofTensorProduct_surjective_of_finite I M).comp
    (TensorProduct.mk_surjective S M _ (of_surjective I S)) x

/-- Let C be I-adically complete, β: F → M have I-adically dense image, and g: F → C satisfy
g(f) ∈ I^n C whenever β(f) ∈ I^{2n} M. Then g = G ∘ β for some S-linear G: M → C. -/
lemma exists_adic_extension (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)
    (g : F →ₗ[S] C) (h_dense : Surjective (mkQ (I • ⊤) ∘ₗ β))
    (h_cont : ∀ n : ℕ, Submodule.comap β (I ^ (n + n) • ⊤) ≤ Submodule.comap g (I ^ n • ⊤)) :
    ∃ G : M →ₗ[S] C, ∀ f : F, G (β f) = g f := by
  -- Pass to completions: `β` becomes onto, its kernel is killed by the completed `g`, and the
  -- completion of `C` is `C`.
  have hsurj : Surjective (AdicCompletion.map I β) := map_surjective_of_mkQ_comp_surjective h_dense
  have hker : LinearMap.ker (AdicCompletion.map I β) ≤ LinearMap.ker (AdicCompletion.map I g) := by
    refine (mk_surjective I F).forall.2 fun a ha ↦ ext fun n ↦ ?_
    have hβ : β (a (n + n)) ∈ I ^ (n + n) • (⊤ : Submodule S M) :=
      (Submodule.Quotient.mk_eq_zero _).1 (congrArg (·.1 (n + n)) ha)
    exact calc
      g (a n) ≡ g (a (n + n)) [SMOD I ^ n • ⊤] := (a.map I g).2 le_add_self
      _ ≡ 0 [SMOD I ^ n • ⊤] := zero.2 (mem_comap.1 (h_cont n hβ))
  -- `e` identifies the completion of `M` with a quotient of that of `F`; `G` is the induced map.
  let e : (AdicCompletion I F ⧸ LinearMap.ker (AdicCompletion.map I β)) ≃ₗ[AdicCompletion I S]
      AdicCompletion I M := LinearMap.quotKerEquivOfSurjective _ hsurj
  let G : AdicCompletion I M →ₗ[AdicCompletion I S] AdicCompletion I C :=
    liftQ _ (AdicCompletion.map I g) hker ∘ₗ e.symm.toLinearMap
  exact ⟨(ofLinearEquiv I C).symm.toLinearMap ∘ₗ G.restrictScalars S ∘ₗ of I M, fun f ↦ by
    simp [G, e, ← map_of, LinearEquiv.symm_apply_eq]⟩

/-- An element lies in `(a, b) M` if and only if it has the form `a • u + b • v`. -/
lemma mem_span_pair_smul_top {a b : S} {x : M} :
    x ∈ (Ideal.span {a, b} : Ideal S) • (⊤ : Submodule S M) ↔ ∃ u v : M, a • u + b • v = x := by
  simp [mem_singleton_set_smul, Ideal.span_insert, sup_smul, span_smul_eq, mem_sup]

/-- Let `β : F → M` be linear. Suppose that `β x ∈ (a, t) M` implies `x ∈ (a, t) F`, and that
`t • y ∈ a M` implies `y ∈ a M` or `t = 0`. Then `β x ∈ (t ^ n, a) M` implies
`x ∈ (t ^ n, a) F`. -/
lemma comap_span_pow_smul_le (β : F →ₗ[S] M) {a : S} (t : S)
    (h_one : Submodule.comap β (Ideal.span {a, t} • ⊤) ≤ Ideal.span {a, t} • ⊤)
    (h_div : ∀ y w : M, a • w = t • y → t = 0 ∨ ∃ c : M, a • c = y) (n : ℕ) :
    Submodule.comap β (Ideal.span {t ^ n, a} • ⊤) ≤ Ideal.span {t ^ n, a} • ⊤ := by
  simp only [SetLike.le_def, Submodule.mem_comap, mem_span_pair_smul_top] at h_one ⊢
  induction n with
  | zero => exact fun x _ ↦ ⟨x, 0, by simp⟩
  | succ n ih =>
    rintro x ⟨v, u, hx⟩
    -- From `β x = t ^ (n + 1) • v + a • u` the case of the first power gives `x = a • u' + t • c`.
    obtain ⟨u', c, rfl⟩ :=
      h_one (x := x) ⟨u, t ^ n • v, by simp [← hx, add_comm, pow_succ', mul_smul]⟩
    have hrel : a • (u - β u') = t • (β c - t ^ n • v) := by
      grind [smul_sub, map_smul, pow_succ', mul_smul]
    -- By `h_div`, either `t = 0`, and `x = a • u'`, or `β c - t ^ n • v` is a multiple of `a`.
    obtain rfl | ⟨w, hw⟩ := h_div _ _ hrel
    · exact ⟨0, u', by simp⟩
    -- Now `β c = t ^ n • v + a • w`, so `c = t ^ n • m + a • m'` by induction.
    obtain ⟨m, m', rfl⟩ := ih (x := c) ⟨v, w, by simp [hw]⟩
    exact ⟨m, u' + t • m', by module⟩

/-- Suppose that `z • a ∈ p M` implies `a ∈ p M`, and that `p` is zero or acts injectively on `M`.
If `p • y ∈ z ^ n M`, then `p = 0` or `y ∈ z ^ n M`. -/
lemma eq_zero_or_exists_pow_smul_eq {p z : S}
    (hz : ∀ a b : M, z • a = p • b → ∃ c : M, a = p • c)
    (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0) (n : ℕ) (y w : M) (h_eq : z ^ n • w = p • y) :
    p = 0 ∨ ∃ c : M, z ^ n • c = y := by
  induction n generalizing y w with
  | zero => simp
  | succ n ih =>
    -- `z • z ^ n • w = p • y` gives `z ^ n • w = p • c`, then `p • (y - z • c) = 0`;
    -- now use `hp`, and `ih` for `c`.
    rw [pow_succ', mul_smul] at h_eq
    obtain ⟨c, hc⟩ : ∃ c : M, z ^ n • w = p • c := hz _ _ h_eq
    have h_zero : p • (y - z • c) = 0 := by rw [smul_sub, ← h_eq, hc, smul_comm, sub_self]
    obtain h | h := hp _ h_zero
    · exact .inl h
    exact (ih c w hc).imp_right fun ⟨c', hc'⟩ ↦ ⟨c', by grind [sub_eq_zero, pow_succ', mul_smul]⟩

/-- Let `S` be `I`-adically complete for a maximal ideal `I = (p, z)`. Suppose that `z` is regular
on `M / p M` and that `p` is zero or regular on `M`. Then every set `t ⊆ M` whose elements have
linearly independent images in the `S / I`-vector space `M / I M` lies in the range of an `I`-adic
basis `c` of `M`. Such a basis is a family `c.b` whose finite `S`-combinations are `I`-adically
dense in `M`, with linear forms `c.coord i` on `M` that read off the coefficients of any finite
combination. -/
lemma Lift.exists_adicBasis {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal]
    [IsAdicComplete I S] (hz : ∀ a b : M, z • a = p • b → ∃ c : M, a = p • c) (t : Set M)
    (ht : LinearIndepOn (S ⧸ I) (I • ⊤ : Submodule S M).mkQ t)
    (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0) :
    ∃ c : AdicBasis I M, t ⊆ Set.range c.b := by
  -- Extend `t` to a set `s` that lifts a basis of `M / I M`. Finite combinations of `s` map onto
  -- `M / I M`, and a combination in `I ^ (n + n) M` has coefficients in `I ^ n`, so the coordinates
  -- extend.
  let : Field (S ⧸ I) := Quotient.field I
  obtain ⟨s, -, hts, h_span, h_indep⟩ := exists_linearIndepOn_extension ht le_top
  let β : (s →₀ S) →ₗ[S] M := linearCombination S (↑)
  have dense : Surjective (mkQ (I • ⊤) ∘ₗ β) := ind fun y ↦ by
    -- A span over `S ⧸ I` is the span over `S`, as `S → S ⧸ I` is onto.
    have h_mem : mkQ (I • ⊤) y ∈ span S ((I • ⊤ : Submodule S M).mkQ '' s) :=
      (restrictScalars_span S _ mk_surjective _).le
        (h_span (Set.mem_image_of_mem _ (Set.mem_univ y)))
    simpa [mem_span_iff_linearCombination] using! h_mem
  -- Coefficients of a combination in `(p, z) M`, then `(z ^ n, p) M`, then `(p ^ n, z ^ n) M`.
  have coef₁ : comap β (span {p, z} • ⊤) ≤ span {p, z} • ⊤ := by
    -- This is the linear independence of `s` modulo `I M`.
    rw [← hI]
    intro x hx
    have h_sum : ∑ i ∈ x.support, mkQ (I • ⊤ : Submodule S M) (x i • (i : M)) = 0 :=
      (map_sum (mkQ _) _ _).symm.trans (zero.2 hx)
    have h_coef : ∀ i : s, Ideal.Quotient.mk I (x i) = 0 :=
      linearIndependent_iff''.1 h_indep _ (x ·) (by simp_all) h_sum
    simpa [← submodule_top, ← submodule_smul, Quotient.eq_zero_iff_mem] using h_coef
  have coef₂ (n : ℕ) : comap β (span {z ^ n, p} • ⊤) ≤ span {z ^ n, p} • ⊤ :=
    comap_span_pow_smul_le β z coef₁ (by grind) n
  -- The hypothesis of `comap_span_pow_smul_le` for the pair `z ^ n`, `p`, from `hp` and `hz`.
  have regular (n : ℕ) : ∀ y w : M, z ^ n • w = p • y → p = 0 ∨ ∃ c : M, z ^ n • c = y :=
    eq_zero_or_exists_pow_smul_eq hz hp n
  have coef₃ (n : ℕ) : comap β (span {p ^ n, z ^ n} • ⊤) ≤ span {p ^ n, z ^ n} • ⊤ :=
    comap_span_pow_smul_le β p (coef₂ n) (regular n) n
  have cont (i : s) (n : ℕ) :
      comap β (I ^ (n + n) • ⊤) ≤ Submodule.comap (lapply i) (I ^ n • (⊤ : Submodule S S)) := by
    intro f hf
    have le₁ : I ^ (n + n) ≤ span {p ^ n, z ^ n} := by
      simp [hI, ← span_singleton_pow, sup_pow_add_le_pow_sup_pow, Ideal.span_insert]
    have le₂ : span {p ^ n, z ^ n} ≤ I ^ n := by
      simp [hI, ← span_singleton_pow, pow_right_mono, Ideal.span_insert]
    have hf_coef : f ∈ I ^ n • (⊤ : Submodule S (s →₀ S)) :=
      smul_mono_left le₂ (coef₃ n (smul_mono_left le₁ hf))
    exact smul_top_le_comap_smul_top _ _ hf_coef
  choose coord h_coord using fun i : s ↦ exists_adic_extension I β (lapply i) dense (cont i)
  exact ⟨⟨s, (↑), coord, dense, h_coord⟩, by simpa⟩

end AdicExtension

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

namespace New.Lift.AdicBasis

open _root_.Finsupp _root_.Submodule _root_.AdicCompletion

variable {S A : Type*} [CommRing S] [AddCommGroup A] [Module S A] {I : Ideal S} (c : AdicBasis I A)

/-- For a topological basis `c` of `A` (vectors `c.b i` with coordinate forms `c.coord i`): if
`y - ∑ f_j • c.b j` lies in `I ^ n A` for a finitely supported `f`, then `c.coord i y - f i` lies
in `I ^ n` for every `i`. -/
lemma coord_sub_mem_pow {n : ℕ} {y : A} {f : c.Index →₀ S}
    (h : y - linearCombination S c.b f ∈ I ^ n • (⊤ : Submodule S A)) (i : c.Index) :
    c.coord i y - f i ∈ I ^ n := by
  simpa [dual] using smul_top_le_comap_smul_top _ (c.coord i) h

/-- For a topological basis `c` of `A`, every `y` in `A`, every `n`, and every large enough finite
set `F` of indices, `y - ∑_{i ∈ F} c.coord i y • c.b i` lies in `I ^ n A`. -/
lemma eventually_sub_sum_mem (y : A) (n : ℕ) :
    ∀ᶠ F : Finset c.Index in Filter.atTop,
      y - ∑ i ∈ F, c.coord i y • c.b i ∈ I ^ n • (⊤ : Submodule S A) := by
  -- Finite combinations of the `c.b i` span `A / I A`, so they are dense in the `I`-adic topology.
  obtain ⟨a, ha⟩ : ∃ a : AdicCauchySequence I (c.Index →₀ S),
      AdicCompletion.map I (linearCombination S c.b) (AdicCompletion.mk I _ a) = of I A y :=
    (map_surjective_of_mkQ_comp_surjective c.dense).comp (mk_surjective I _) (of I A y)
  -- the `n`-th term `a n` of such a sequence approximates `y`
  have hf : y - linearCombination S c.b (a n) ∈ I ^ n • (⊤ : Submodule S A) :=
    (Submodule.Quotient.eq _).1 (congrArg (fun z : AdicCompletion I A ↦ z.1 n) ha).symm
  set f : c.Index →₀ S := a n
  -- every `F` that contains the support of the approximation `f` will do
  refine Filter.mem_atTop_sets.2 ⟨f.support, fun F hF ↦ (sub_mem_iff_right _ hf).1 ?_⟩
  -- the two approximations differ by `∑ (c.coord i y - f i) • c.b i`, with coefficients in `I ^ n`
  have h_diff : (y - linearCombination S c.b f) - (y - ∑ i ∈ F, c.coord i y • c.b i) =
      ∑ i ∈ F, (c.coord i y - f i) • c.b i := by
    simp [linearCombination_apply_of_mem_supported _ hF, sub_smul]
  rw [h_diff]
  exact sum_mem fun i _ ↦ smul_mem_smul (c.coord_sub_mem_pow hf i) mem_top

end New.Lift.AdicBasis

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
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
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

open _root_.GRHReadable.New _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Pointwise _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.WithZero _root_.Valuation _root_.GRHReadable.Nat _root_.Nat _root_.IsScalarTower _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.IsLocalRing _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.IsGaloisGroup
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

 namespace New

variable {v v' : FinPlace K}
  {L : Type*}
  [Field L]
  [Algebra K L]
  [Algebra L Ω]
  [IsScalarTower K L Ω]

lemma absNorm_span_natCast_rat {p : ℕ} : absNorm (span {(p : 𝓞 ℚ)}) = p := by
  -- `↓`: `absNorm_span_natCast` applies before simp turns the norm into `Algebra.norm`.
  simp [↓absNorm_span_natCast, rank]

/-- For a prime number `p`, the ideal `(p)` of `𝓞 ℚ` is prime, as its norm `p` is prime. -/
lemma prime_span_natCast_rat {p : ℕ} (hp : p.Prime) : _root_.Prime (span {(p : 𝓞 ℚ)}) := by
  have h_irred : Irreducible (absNorm (span {(p : 𝓞 ℚ)})) := by rwa [absNorm_span_natCast_rat]
  exact (irreducible_of_irreducible_absNorm h_irred).prime

/-- The place of `ℚ` at a prime number `p`: the prime ideal `(p)` of `𝓞 ℚ`. -/
def ratPlace {p : ℕ} (hp : p.Prime) : FinPlace ℚ := ofPrime (prime_span_natCast_rat hp)

lemma q_ratPlace {p : ℕ} (hp : p.Prime) : (ratPlace hp).q = p := absNorm_span_natCast_rat

/-- `p` is a unit at every place of `ℚ` other than the place at `p`. -/
lemma valuation_eq_one_of_ne_ratPlace {p : ℕ} (hp : p.Prime) {w : FinPlace ℚ}
    (hw : w ≠ ratPlace hp) : w.valuation ℚ p = 1 := by
  -- A prime `w` containing `p` divides the prime `(p)`, so it is the place at `p`.
  refine (w.valuation_eq_one_iff_notMem (K := ℚ)).mpr fun hp_mem : (p : 𝓞 ℚ) ∈ w.asIdeal ↦ ?_
  apply hw
  have h_dvd : w.asIdeal ∣ span {(p : 𝓞 ℚ)} := dvd_span_singleton.mpr hp_mem
  exact w.ext ((prime_dvd_prime_iff_eq w.prime (ratPlace hp).prime).mp h_dvd)

/-- `p` is a uniformiser at the place of `ℚ` at `p`. -/
lemma valuation_ratPlace {p : ℕ} (hp : p.Prime) : (ratPlace hp).valuation ℚ p = exp (-1) := by
  exact ((ratPlace hp).valuation_of_algebraMap _).trans
    ((ratPlace hp).intValuation_singleton (Nat.cast_ne_zero.mpr hp.ne_zero) rfl)

variable [NumberField K] [NumberField L]

variable (K) [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] [Algebra.IsAlgebraic K Ω]

instance instIsAlgebraicRingOfIntegers_solutions : Algebra.IsAlgebraic (𝓞 K) Ω :=
  IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K Ω)

instance instIsGaloisGroupRingOfIntegers_solutions : IsGaloisGroup Γ (𝓞 K) (𝓞 Ω) := by
  have h_frac : IsFractionRing (𝓞 Ω) Ω :=
    IsIntegralClosure.isFractionRing_of_algebraic (𝓞 K) (𝓞 Ω) (by simp)
  exact G.of_isFractionRing ..

/-! ### The action of the Galois group on places -/

end New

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
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

section Defs

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.CategoryTheory.Functor _root_.AddCommGrpCat _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Function _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext _root_.FreeAbelianGroup

namespace New.Variety

variable (C : Type 1)
  {C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C']
  {D T : Type*} [Category* D] [Category* T]

variable {C} {Y E : D ⥤ Type 1} (p : E ⟶ Y) {J : Type 1} (X : J → C ⥤ Type 1)

/-! ### Fibre powers and disjoint unions -/

/-- For p: E → Y, the (m+1)-fold fibre power of E over Y: tuples of m+1 points of E(A) with the
same image in Y(A). -/
def cech (m : ℕ) : D ⥤ Type 1 where
  obj A := {e : Fin (m + 1) → E A // ∀ i j : Fin (m + 1), p.app A (e i) = p.app A (e j)}
  map f := ↾fun e ↦ ⟨fun i ↦ E.map f (e.1 i), fun i j ↦ by simp [e.2 i j]⟩

/-- The projection from the (m+1)-fold fibre power of p: E → Y to E taking the j-th coordinate. -/
def cech.proj (m : ℕ) (j : Fin (m + 1)) : cech p m ⟶ E where
  app _ := ↾fun e ↦ e.1 j

/-- For a family X_i of set-valued functors on C, the functor sending A to the disjoint union of
the X_i(A). -/
def sigma : C ⥤ Type 1 :=
  CategoryTheory.Functor.mk (fun A ↦ Σ i : J, X i A) fun f ↦ ↾fun x ↦ ⟨x.1, (X x.1).map f x.2⟩

/-- The inclusion of X_i into the disjoint union of the family of functors X. -/
def sigma.ι (i : J) : X i ⟶ sigma X where
  app _ := ↾fun x ↦ ⟨i, x⟩

variable {Y E W : C ⥤ Type 1} (ι : C ⥤ CommRingCat.{0}) (R : Type*) [Ring R]
  (N F G : AbFunctor C) (n : ℕ) (U : Subfunctor Y) (φ : C' ⥤ C) (u : W ⟶ Y) (p : E ⟶ Y)

/-! ### Cohomology, equivalences and comparisons -/

/-- α: N' → N is an equivalence for F: the pull-back Ext^n(N,F) → Ext^n(N',F) is bijective for
every n. -/
def IsCohomEquiv {N N' : AbFunctor C} (α : N' ⟶ N) : Prop := ∀ n : ℕ, Bijective (H.map F α n)

/-! ### Fibre products, points and dense subfunctors -/

/-- The functor sending a natural transformation p between functors D → T to the functor A ↦ p_A
from D to the category of arrows of T. -/
def toArrowFunctor {T : Type*} [Category* T] :
    CategoryTheory.Arrow (D ⥤ T) ⥤ D ⥤ CategoryTheory.Arrow T :=
  (evaluation D T ⋙ mapArrowFunctor (D ⥤ T) T).flip

/-- The functor sending a map p: E → Y of set-valued functors on C to the (m+1)-fold fibre power
of E over Y. -/
def cechFunctor (m : ℕ) : Arrow (C ⥤ Type 1) ⥤ C ⥤ Type 1 :=
  toArrowFunctor ⋙ (whiskeringRight C (Arrow (Type 1)) (Type 1)) (cech Arrow.leftToRight m)

/-- For maps f_i: X_i → Y of set-valued functors, the map from the disjoint union of the X_i to
Y that is f_i on X_i. -/
def sigma.desc {ι : Type 1} {X : ι → C ⥤ Type 1} (f : ∀ i : ι, X i ⟶ Y) : sigma X ⟶ Y where
  app A := ↾fun x ↦ (f x.1).app A x.2
  naturality := by aesop (add simp sigma)

/-- The subfunctor U of Y is dense for F: for every point h_A → Y, the inclusion of the preimage
of U in h_A is an equivalence for F. -/
def IsCohomDense : Prop :=
  ∀ (A : C) (y : Y A), IsCohomEquiv F (freeAb.map (U.preimage (pointMap y)).ι)

/-! ### Tests with rings: idempotents and Zariski descent -/

/-- The subfunctor `U` of `Y` is locally everything for the rings `ι A`: for every `y ∈ Y(A)` and
maximal ideal `m` of the ring `ι A` there is `a ∉ m` such that `y` maps into `U` along every
`A ⟶ B` that makes `a` invertible. -/
abbrev IsZariskiLocallyTop : Prop :=
  ∀ (A : C) (y : Y.obj A) (m : Ideal (ι.obj A)), Ideal.IsMaximal m →
    ∃ a ∉ m, ∀ (B : C) (f : A ⟶ B), IsUnit (ι.map f a) → Y.map f y ∈ U B

/-- Zariski descent for `F`: a subfunctor `U` of `Y` that is locally everything
(`New.Variety.IsZariskiLocallyTop`) is dense for `F` (`New.Variety.IsCohomDense`). -/
def HasZariskiDescent : Prop :=
  ∀ ⦃Y : C ⥤ Type 1⦄ ⦃U : Subfunctor Y⦄, IsZariskiLocallyTop ι U → IsCohomDense F U

/-! ### Pointwise surjections, integer relations and products of coefficients -/

/-- The property of p: E → Y that E(A) → Y(A) is surjective for every object A. -/
def IsPointwiseSurjective : Prop := ∀ A : C, Surjective (p A)

variable {R φ} {ι : Type} (F : ι → AbFunctor C) {I V V' : Type*} [Fintype I]

/-- For u: Y' → Y∘φ, the induced map of free abelian group functors Z[Y'] → Z[Y]∘φ. -/
abbrev freeAbMap {Y : C ⥤ Type 1} {Y' : C' ⥤ Type 1} (u : Y' ⟶ φ ⋙ Y) : freeAb Y' ⟶ φ ⋙ freeAb Y :=
  freeAb.map u

/-- For a ring `R` and a map f: A → R, any a, b in R have an idempotent e of A with a ∣ f(e)b and
b ∣ (1 − f(e))a: on one part of the partition given by f(e), a divides b, and on the other part b
divides a. -/
def IsComparableRing {A : Type*} [Mul A] (f : A → R) : Prop :=
  ∀ a b : R, ∃ e : A, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a

/-- For a family of maps f_i : A_i → B_i, the assertion that every f_i is bijective. -/
abbrev AllBijective {ι : Sort*} {A B : ι → Type*} (f : ∀ i : ι, A i → B i) : Prop :=
  ∀ i : ι, Bijective (f i)

/-- A natural transformation with values in a concrete category whose forgetful functor reflects
isomorphisms is an isomorphism if it is bijective at every object. -/
abbrev isoOfAppBijective {C : Type*} [Category C] {P : D → D → Type _} {T : D → Type _}
    [∀ X Y, FunLike (P X Y) (T X) (T Y)] {F G : C ⥤ D} [ConcreteCategory D P]
    [(forget D).ReflectsIsomorphisms] (γ : F ⟶ G) (h : AllBijective fun A : C ↦ γ A) :
    F ≅ G :=
  haveI h_iso : IsIso γ := by
    simpa [γ.isIso_iff_isIso_app, ConcreteCategory.isIso_iff_bijective] using h
  asIso γ

end New.Variety

end Defs

/-!
## Test rings, functors of points and locally constant coefficients

* `New.Variety.PointFunctor`, `New.Variety.pointsToBase`: spaces, and the map from the functor of
  points of a scheme over Spec R to h_R.
-/

section TestCohomology

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.ObjectProperty _root_.CategoryTheory.Subfunctor

namespace New.Variety

variable (A : Type*) [CommRing A] (Λ : Ab.{0})

/-! ### Test rings -/

/-- A is a test ring: reduced, absolutely integrally closed, and any a, b admit an idempotent e
with a ∣ eb and b ∣ (1 − e)a. -/
structure IsTest extends IsAbsIntegrallyClosed A where
  /-- Any two elements of `A` are comparable for divisibility after a partition by an idempotent
  (`New.Variety.IsComparableRing` for the identity map of `A`). -/
  isComparableRing : IsComparableRing (· : A → A)
  /-- The ring `A` has no nonzero nilpotent elements. -/
  isReduced : IsReduced A

/-- The category of test rings (`New.Variety.IsTest`), as a full subcategory of commutative
rings. -/
abbrev TestRing : Type 1 := FullSubcategory (C := CommRingCat.{0}) (IsTest ·)

/-- The inclusion functor from the category of test rings into the category of commutative
rings. -/
abbrev testIncl : TestRing ⥤ CommRingCat := ObjectProperty.ι _

/-! ### Spaces and their cohomology -/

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

/-! ### Products, localisations and quotients of test rings -/

/-- Let `A` be a test ring and `f : A →+* B` a ring map such that every element of `B` is
associated to (a unit times) the image of an element of `A`. Then any `y`, `z` in `B` have an
idempotent `e` of `A` with `y ∣ f e * z` and `z ∣ (1 - f e) * y` (`IsComparableRing f`). -/
lemma IsTest.isComparableRing_of_associated (h : IsTest A)
    (hf : ∀ y : B, ∃ x : A, Associated (f x) y) : IsComparableRing f := by
  -- Up to units, two elements of `B` are images of elements of `A`, and these are comparable.
  intro y z
  obtain ⟨a, u, rfl⟩ : ∃ a : A, Associated (f a) y := hf y
  obtain ⟨b, v, rfl⟩ : ∃ b : A, Associated (f b) z := hf z
  obtain ⟨e, he_idem, h_dvd_ab, h_dvd_ba⟩ :
      ∃ e : A, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a := h.isComparableRing a b
  have h_dvd_yz : f a * u ∣ f e * (f b * v) := by
    simpa [← mul_assoc] using f.map_dvd h_dvd_ab
  have h_dvd_zy : f b * v ∣ (1 - f e) * (f a * u) := by
    simpa [← mul_assoc] using f.map_dvd h_dvd_ba
  exact ⟨e, he_idem, h_dvd_yz, h_dvd_zy⟩

/-- If any two elements of `B` are comparable by an idempotent `e` of `A` through `f`, then they are
comparable by the idempotent `f e` of `B` itself. -/
lemma IsComparableRing.id (h : IsComparableRing f) : IsComparableRing (id : B → B) := fun a b ↦
  have ⟨e, he_idem, h_dvd_ab, h_dvd_ba⟩ := h a b
  ⟨f e, he_idem.map f, h_dvd_ab, h_dvd_ba⟩

/-- Every element of the localisation of `A` at `M` is associated to the image of an element
of `A`. -/
lemma exists_associated_localization (y : Localization M) :
    ∃ x : A, Associated (algebraMap A (Localization M) x) y := by
  -- `y = x / s`, so `y` times the unit `s` is `x`
  obtain ⟨⟨x, s⟩, h_eq⟩ := IsLocalization.surj M y
  exact ⟨x, .symm ⟨(map_units (Localization M) s).unit, h_eq⟩⟩

end TestRings

/-!
## Functoriality of cohomology and induction by dimension shifting

For a comparison `c = (φ, β)` (`New.Variety.Comparison`), `c.pull α` restricts along the functor
`φ`, pushes by `β` and pulls by `α`.

* `New.Variety.Comparison.map_pull_eq_pull_map`, `New.Variety.Comparison.pull_push`,
  `New.Variety.Comparison.pull_trans`: comparisons commute with pull-back and push-forward, and they
  compose.
-/

section Functoriality

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian.Ext _root_.Functor _root_.CategoryTheory.Functor _root_.Function _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.ShortExact _root_.CategoryTheory.ShortComplex.ShortExact

variable {D : Type _}
  {C C' C'' : Type 1} [Category D] [Category C] [Category C'] [Category C'']
  {F G N M K : AbFunctor C} {F' G' N' M' : AbFunctor C'} {F'' N'' : AbFunctor C''} {n : ℕ}
  (c : Comparison F F') (c' : Comparison F' F'') (a' : M' ⟶ N') (a : N' ⟶ c.functor ⋙ N)
  (α' : K ⟶ M) (α : M ⟶ N) (β : F ⟶ G) (β' : G ⟶ K) (Ξ : (D ⥤ Ab) ⥤ AbFunctor C')
  {R : Type _} [Ring R]

/-! ### Induction on classes and exact functors -/

variable (R)
  {Φ Ψ : (C ⥤ Ab) ⥤ AbFunctor C'} [IsExactFunctor (D := C) (C' := C') Φ] [IsExactFunctor Ψ]
  {Θ : (C' ⥤ Ab) ⥤ AbFunctor C''} [IsExactFunctor (D := C') (C' := C'') Θ] (η : Φ ⟶ Ψ) (x : H N F n)

set_option backward.isDefEq.respectTransparency false

lemma mapExactFunctor_mapExactFunctor :
    (x.mapExactFunctor Φ).mapExactFunctor Θ = x.mapExactFunctor (Φ ⋙ Θ) := by
  induction x with
  | h₀ F f => simp [mapExactFunctor_mk₀]
  | h S hS n x ih => simp [ih, mapExactFunctor_comp, mapExactFunctor_extClass]

namespace H

lemma map_comp : map F (α' ≫ α) n x = map F α' n (map F α n x) := by simp [map]

/-- The additive map sending a morphism α: M → N to the pull-back Ext^n(N,F) → Ext^n(M,F). -/
def mapHom (F M N : AbFunctor C) (n : ℕ) : (M ⟶ N) →+ H N F n →+ H M F n :=
  AddMonoidHom.mk' (fun α : M ⟶ N ↦ map F α n) (by simp [map, mk₀_add])

end H

/-- An isomorphism `α : M ⟶ N` induces bijections `Ext^n(N,F) → Ext^n(M,F)` in every degree. -/
lemma IsCohomEquiv.of_isIso [IsIso α] : IsCohomEquiv F α := by
  intro n
  -- pull-back along `inv α` is inverse to pull-back along `α`
  refine bijective_iff_has_inverse.mpr ⟨map F (inv α) n, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp [← H.map_comp]

/-- The composite of comparisons (φ,β) from F to F' and (φ',β') from F' to F'': the functor φ∘φ'
with the map Fφφ' → F'φ' → F''. -/
abbrev Comparison.trans : Comparison F F'' where
  functor := c'.functor ⋙ c.functor
  coeffHom := c'.functor.whiskerLeft c.coeffHom ≫ c'.coeffHom

variable {c c' a a' α' α}

namespace Comparison

/-! ### Squares and composites of comparisons -/

/-- Comparison maps compose. Applying the comparison map of c along a and then that of c' along α'
gives the comparison map of the composite `New.Variety.Comparison.trans` c c', taken along
`α' ≫ whiskerLeft c'.functor a`, the map `a` restricted along the functor of c'. -/
lemma pull_trans {α' : N'' ⟶ c'.functor ⋙ N'} (x : H N F n) :
    c'.pull α' n (c.pull a n x) = (c.trans c').pull (α' ≫ whiskerLeft c'.functor a) n x := by
  -- restricting along `c.functor` and then along `c'.functor` is restricting along
  -- `c'.functor ⋙ c.functor`
  have h_restrict : (x.mapExactFunctor (restrictAlong c.functor)).mapExactFunctor
    (restrictAlong c'.functor) =
      x.mapExactFunctor (restrictAlong (c'.functor ⋙ c.functor)) :=
    mapExactFunctor_mapExactFunctor x
  simp [h_restrict, pull, H.map, H.push, mapExtAddHom, mapExactFunctor_comp, mapExactFunctor_mk₀]

end Comparison

end Functoriality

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

section Representable

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.NatTrans _root_.Function _root_.FreeAbelianGroup _root_.AddCommGrpCat _root_.CategoryTheory.ShortComplex _root_.QuotientAddGroup

namespace New.Variety

variable {C : Type _} [Category C]
  {F M N : C ⥤ Ab} {Y : C ⥤ Type 1} (A : C) (α : M ⟶ N) (U : Subfunctor Y)

/-- The universal property of `freeAb`: for a functor `X` to sets and a functor `Y` to abelian
groups, the bijection between maps ℤ[X] → Y and maps X → Y. -/
abbrev freeAb.homEquiv :
    (X : C ⥤ Type _) → (Y : C ⥤ AddCommGrpCat) →
      (((Functor.whiskeringRight C (Type _) AddCommGrpCat).obj free).obj X ⟶ Y) ≃
        (X ⟶ ((Functor.whiskeringRight C AddCommGrpCat (Type _)).obj (forget AddCommGrpCat)).obj
          Y) := (adj.whiskerRight C).homEquiv

/-- The value at `x ∈ N(A)` of a finite sum of maps `N ⟶ F` is the sum of their values. -/
lemma sum_app_apply {ι : Type*} {A : C} {x : N.obj A} [Fintype ι] {g : ι → (N ⟶ F)} :
    (∑ i : ι, g i) A x = ∑ i : ι, g i A x := by
  simp [← homAddEquiv_apply]

/-! ### Cokernels and relative chains -/

variable {U α} {g : N ⟶ F}

/-- If the maps `α : M ⟶ N` and `g : N ⟶ F` of functors to abelian groups give an exact sequence
`M(A) → N(A) → F(A)` at every object `A`, then `α ≫ g = 0` (the witness `w`) and the short complex
`M ⟶ N ⟶ F` is exact. -/
lemma exact_of_app (h : ∀ A : C, Function.Exact (α A) (g A)) :
    ∃ w : α ≫ g = 0, ShortComplex.Exact ⟨α, g, w⟩ := by
  have h_zero : α ≫ g = 0 := by
    ext A x
    simpa using (h A).apply_apply_eq_zero x
  refine ⟨h_zero, ?_⟩
  -- The evaluation functors jointly reflect isomorphisms, so exactness is checked objectwise.
  -- (The reflection stays inside the call: its target `Ab` has a universe that cannot be named.)
  apply (JointlyReflectIsomorphisms.exact_iff (F := (evaluation C _).obj)
    ⟨NatIso.isIso_of_isIso_app⟩ _).mpr
  exact fun A ↦ (ab_exact_iff_function_exact _).mpr (h A)

/-- If at every object `A` the map `α A` is injective, the sequence `M(A) → N(A) → F(A)` is exact
in the middle and `g A` is surjective, then `α ≫ g = 0` (the witness `w`) and the short complex
`M ⟶ N ⟶ F` of functors to abelian groups is short exact. -/
lemma shortExact_of_app (h_inj : ∀ A : C, Function.Injective (α A))
    (h_exact : ∀ A : C, Function.Exact (α A) (g A)) (h_surj : ∀ A : C, Surjective (g A)) :
    ∃ w : α ≫ g = 0, ShortExact ⟨α, g, w⟩ := by
  obtain ⟨w, hw⟩ := exact_of_app h_exact
  have h_mono : Mono α := by grind [mono_iff_mono_app, AddCommGrpCat.mono_iff_injective]
  have h_epi : Epi g := by grind [epi_iff_epi_app, AddCommGrpCat.epi_iff_surjective]
  exact ⟨w, .mk' hw h_mono h_epi⟩

end New.Variety

end Representable

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LongExactSequences
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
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

section LongExactSeq

open _root_.Function

namespace New.Variety

/-- A long exact sequence of abelian groups 0 → A⁰ → B⁰ → C⁰ → A¹ → B¹ → C¹ → ⋯. -/
structure LongExactSeq.{u} where
  /-- The first terms A n of the sequence, the middle terms B n and the third terms C n. -/
  {A B C : ℕ → Ab.{u}}
  /-- The maps A n → B n. -/
  f (n : ℕ) : A n →+ B n
  /-- The maps B n → C n. -/
  g (n : ℕ) : B n →+ C n
  /-- The connecting maps C n → A (n + 1). -/
  δ (n : ℕ) : C n →+ A (n + 1)
  /-- Exactness at A 0: the first map A 0 → B 0 is injective. -/
  injective_f : Injective (f 0)
  /-- Exactness at B n. -/
  exact_f_g (n : ℕ) : Exact (f n) (g n)
  /-- Exactness at C n. -/
  exact_g_delta (n : ℕ) : Exact (g n) (δ n)
  /-- Exactness at A (n + 1). -/
  exact_delta_f (n : ℕ) : Exact (δ n) (f (n + 1))

/-- Given additive maps a n, b n, c n on the terms of long exact sequences L and L', the statement
that they form a morphism L → L', that is commute with the maps f, g and the connecting maps δ. -/
structure LongExactSeq.Hom (L L' : LongExactSeq) (a : ∀ n : ℕ, L.A n →+ L'.A n)
    (b : ∀ n : ℕ, L.B n →+ L'.B n) (c : ∀ n : ℕ, L.C n →+ L'.C n) where
  /-- The square formed by a n, b n and the maps A n → B n commutes. -/
  comm_f (n : ℕ) (x : L.A n) : b n (L.f n x) = L'.f n (a n x)
  /-- The square formed by b n, c n and the maps B n → C n commutes. -/
  comm_g (n : ℕ) (x : L.B n) : c n (L.g n x) = L'.g n (b n x)
  /-- The square formed by c n, a (n + 1) and the connecting maps C n → A (n + 1) commutes. -/
  comm_delta (n : ℕ) (x : L.C n) : a (n + 1) (L.δ n x) = L'.δ n (c n x)

/-- The sequence L moved by one place, 0 → 0 → A⁰ → B⁰ → C⁰ → ⋯: its terms in degree n are
C^(n-1), Aⁿ, Bⁿ, with C^(-1) = 0. -/
abbrev LongExactSeq.rotate (L : LongExactSeq) : LongExactSeq where
  A
    | 0 => AddCommGrpCat.of PUnit
    | n + 1 => L.C n
  B := L.A
  C := L.B
  f
    | 0 => 0
    | n + 1 => L.δ n
  g := L.f
  δ := L.g
  injective_f := fun x y _ ↦ (rfl : x = y) -- the group in degree `0` is `PUnit`
  exact_f_g
    -- exactness of `0 → L.A 0 → L.B 0` is the injectivity of `L.f 0`
    | 0 => by simp [Exact, ← L.injective_f.eq_iff, eq_comm]
    | n + 1 => L.exact_delta_f n
  exact_g_delta := L.exact_f_g
  exact_delta_f := L.exact_g_delta

/-- Maps cₙ : Cⁿ → C'ⁿ between the third terms of L and L' give maps between the first terms of the
rotated sequences: the zero map in degree 0 and cₙ in degree n + 1. -/
def LongExactSeq.rotateMap {L L' : LongExactSeq} (c : (n : ℕ) → L.C n →+ L'.C n) :
    (n : ℕ) → L.rotate.A n →+ L'.rotate.A n
  | 0 => 0
  | n + 1 => c n

/-- A morphism (a, b, c) of long exact sequences L → L' gives one between the rotated sequences,
whose components are `rotateMap c` = (0, c₀, c₁, …), a and b. -/
lemma LongExactSeq.Hom.rotate {L L' : LongExactSeq} {a : (n : ℕ) → L.A n →+ L'.A n}
    {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n} (h : Hom L L' a b c) :
    L.rotate.Hom L'.rotate (rotateMap c) a b where
  comm_f
    | 0, _ => map_zero (a 0) -- in degree `0` both maps `f` are zero
    | n + 1, x => h.comm_delta n x
  comm_g := h.comm_f
  comm_delta := h.comm_g

end New.Variety

end LongExactSeq

/-!
## Four and five lemmas and the long exact Ext sequences
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian.Ext _root_.Function _root_.GRHReadable.New.Variety.LongExactSeq _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ShortComplex

variable {A B A' B' : ℕ → Type*} (f : ∀ n : ℕ, A n → B n) {r : ℕ}
  {C C' : Type 1} [Category C] [Category C']
  {F N : AbFunctor C} {F' : AbFunctor C'} {n : ℕ} {N' : AbFunctor C'} {L : LongExactSeq}
  {L' : LongExactSeq} {S : ShortComplex (AbFunctor C)} {S' : ShortComplex (AbFunctor C')}
  {a : (n : ℕ) → L.A n →+ L'.A n} {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n}

/-! ### Bijectivity up to a given place and bijective sides of a square -/

/-- For maps f_n: A_n → B_n, the first r of the conditions: f₀ injective, f₀ surjective, f₁
injective, f₁ surjective, and so on. -/
def BijectiveUpTo (r : ℕ) : Prop :=
  ∀ n : ℕ, (2 * n < r → Function.Injective (f n)) ∧ (2 * n + 1 < r → Surjective (f n))

variable {f}

lemma BijectiveUpTo.injective (h : BijectiveUpTo f r) (hn : 2 * n < r) : Function.Injective (f n) :=
  (h n).1 hn

lemma BijectiveUpTo.surjective (h : BijectiveUpTo f r) (hn : 2 * n + 1 < r) : Surjective (f n) :=
  (h n).2 hn

lemma allBijective_iff_forall_bijectiveUpTo : AllBijective f ↔ ∀ r : ℕ, BijectiveUpTo f r :=
  -- for the converse, the first 2n + 2 conditions contain both conditions on f n
  ⟨fun h r n ↦ ⟨fun _ ↦ (h n).injective, fun _ ↦ (h n).surjective⟩,
    fun h n ↦ ⟨(h (2 * n + 2)).injective (by lia), (h (2 * n + 2)).surjective (by lia)⟩⟩

/-- If bijections a_n: A_n → A'_n and b_n: B_n → B'_n carry the maps f_n to the maps g_n, then f
satisfies the first r conditions of `BijectiveUpTo` (f₀ injective, f₀ surjective, f₁ injective, …)
exactly when g does. -/
lemma BijectiveUpTo.congr {g : ∀ n : ℕ, A' n → B' n} {a : (i : ℕ) → A i → A' i}
    {b : (i : ℕ) → B i → B' i} (ha : AllBijective a) (hb : AllBijective b)
    (h_sq : ∀ (n : ℕ) (x : A n), b n (f n x) = g n (a n x)) :
    BijectiveUpTo f r ↔ BijectiveUpTo g r := by
  refine forall_congr' fun n ↦ ?_
  have h_comm : b n ∘ f n = g n ∘ a n := funext (h_sq n)
  rw [← (hb n).injective.of_comp_iff, ← Surjective.of_comp_iff' (hb n), h_comm,
    Injective.of_comp_iff' _ (ha n), Surjective.of_comp_iff _ (ha n).surjective]

/-- In a commutative square with two opposite sides bijective, one of the other two sides is
bijective iff the other is. -/
lemma Comparison.bijective_iff_of_comm_sq {A B A' B' : Sort*} {f : A → B} {f' : A' → B'}
    {g : A → A'} {g' : B → B'} (h_comm : ∀ x : A, f' (g x) = g' (f x)) (hg : Bijective g)
    (hg' : Bijective g') : Bijective f ↔ Bijective f' := by
  rw [← hg.of_comp_iff f', show f' ∘ g = g' ∘ f from funext h_comm, hg'.of_comp_iff']

namespace LongExactSeq

/-! ### The long exact Ext sequences and the diagram chases -/

lemma exact_of_shortComplex_exact {S : ShortComplex Ab} (hS : S.Exact) : Function.Exact S.f S.g :=
  S.ab_exact_iff_function_exact.1 hS

/-- For 0 → S₁ → S₂ → S₃ → 0 short exact, the long exact sequence Ext^n(S₃,F) → Ext^n(S₂,F) →
Ext^n(S₁,F) → Ext^{n+1}(S₃,F) of abelian groups. -/
noncomputable def contravariant (hS : S.ShortExact) (F : AbFunctor C) : LongExactSeq :=
  -- The groups `H S.X₃ F n`, `H S.X₂ F n`, `H S.X₁ F n` and the connecting map, composition with
  -- `hS.extClass`, are read off the exactness statements; `f` and `g` are then named as pull-backs.
  { mk _ _ _ (injective_f := precomp_mk₀_injective_of_epi F (hg := hS.epi_g))
    (exact_f_g := fun n ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₂' hS F n))
    (exact_g_delta :=
      fun n ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₁' hS F n (n + 1) (by lia)))
    (exact_delta_f := fun _ ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₃' ..)) with
    f := H.map F S.g
    g := H.map F S.f }

/-- For 0 → S₁ → S₂ → S₃ → 0 short exact, the long exact sequence Ext^n(N,S₁) → Ext^n(N,S₂) →
Ext^n(N,S₃) → Ext^{n+1}(N,S₁) of abelian groups. -/
noncomputable def covariant (hS : S.ShortExact) (N : AbFunctor C) : LongExactSeq :=
  -- The groups `H N S.X₁ n`, `H N S.X₂ n`, `H N S.X₃ n` and the maps, composition with `S.f`, `S.g`
  -- and `hS.extClass`, are read off the exactness statements.
  mk _ _ _ (injective_f := postcomp_mk₀_injective_of_mono N (hf := hS.mono_f))
    (exact_f_g := fun n ↦ exact_of_shortComplex_exact (covariant_sequence_exact₂' N hS n))
    (exact_g_delta :=
      fun n ↦ exact_of_shortComplex_exact (covariant_sequence_exact₃' N hS n (n + 1) rfl))
    (exact_delta_f := fun _ ↦ exact_of_shortComplex_exact (covariant_sequence_exact₁' ..))

namespace Hom

/-- Let (a i, b i, c i) be morphisms from the long exact sequence L to the sequences L' i. If the
connecting maps δ out of degree n are onto in L and in all L' i, and the maps x ↦ (b i n x)ᵢ and
x ↦ (c i n x)ᵢ into the products are bijective, then so is x ↦ (a i (n + 1) x)ᵢ. -/
lemma bijective_succ_family {ι : Type*} {L' : ι → LongExactSeq}
    {a : (i : ι) → (n : ℕ) → L.A n →+ (L' i).A n} {b : (i : ι) → (n : ℕ) → L.B n →+ (L' i).B n}
    {c : (i : ι) → (n : ℕ) → L.C n →+ (L' i).C n} (hom : ∀ i : ι, Hom L (L' i) (a i) (b i) (c i))
    (hb : Bijective (swap fun (i : ι) (x : L.B n) ↦ b i n x))
    (hc : Bijective (swap fun (i : ι) (x : L.C n) ↦ c i n x)) (hδ : Surjective (L.δ n))
    (hδ' : ∀ i : ι, Surjective ((L' i).δ n)) :
    Bijective (swap fun (i : ι) (x : L.A n.succ) ↦ a i n.succ x) := by
  -- As the connecting maps are onto, Aⁿ⁺¹ is the cokernel of Bⁿ → Cⁿ, and likewise for each `L' i`.
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.pi _)).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · -- write `x = δ w`; each `c i n w` is killed by δ, so it comes from `(L' i).B n`
    obtain ⟨w, rfl⟩ := hδ x
    have h_delta (i : ι) : (L' i).δ n (c i n w) = 0 :=
      ((hom i).comm_delta n w).symm.trans (congrFun hx i)
    choose v hv using fun i : ι ↦ ((L' i).exact_g_delta n _).1 (h_delta i)
    -- the family `v` comes from one `z` in `L.B n`, and `g z = w` since `c` is jointly injective
    obtain ⟨z, rfl⟩ := hb.surjective v
    have hz : L.g n z = w := hc.injective (funext fun i ↦ ((hom i).comm_g n z).trans (hv i))
    exact (L.exact_g_delta n w).2 ⟨z, hz⟩
  · -- lift `y` along the connecting maps of the `L' i`, then along `c`
    choose u hu using fun i : ι ↦ hδ' i (y i)
    obtain ⟨w, rfl⟩ := hc.surjective u
    exact ⟨L.δ n w, funext fun i ↦ ((hom i).comm_delta n w).trans (hu i)⟩

/-- The injectivity chase for a morphism (a, b, c) from a long exact sequence L to a second one L':
if a is onto and b is injective in degree n, then an element of the third term Cⁿ of L that is
killed by c and by the connecting map δ is zero. -/
lemma eq_zero_of_delta_eq_zero (h : LongExactSeq.Hom L L' a b c) (ha : Surjective (a n))
    (hb : Function.Injective (b n)) (x : L.C n) (hc : c n x = 0) (hδ : L.δ n x = 0) : x = 0 := by
  -- `x = g z`; then `b z = f' (a w) = b (f w)`, so `z = f w` and `x = g (f w) = 0`
  obtain ⟨z, rfl⟩ : ∃ z : L.B n, L.g n z = x := (L.exact_g_delta n x).1 hδ
  have hgbz : L'.g n (b n z) = 0 := by rw [← h.comm_g, hc]
  obtain ⟨w', hw'⟩ : ∃ w' : L'.A n, L'.f n w' = b n z := (L'.exact_f_g n (b n z)).1 hgbz
  obtain ⟨w, rfl⟩ : ∃ w : L.A n, a n w = w' := ha w'
  have hzw : L.f n w = z := hb (by rw [h.comm_f, hw'])
  rw [← hzw, (L.exact_f_g n).apply_apply_eq_zero]

/-- For a morphism (a, b, c) from a long exact sequence L to a second one L', with maps f' : A' → B'
and g' : B' → C': if a is injective in degree n + 1 and `c x = g' y`, then `x = g z` for some z
such that `y - b z` lies in the image of f'. -/
lemma exists_preimage_mod_f (h : LongExactSeq.Hom L L' a b c)
    (ha_inj : Function.Injective (a n.succ)) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, (∃ w : L'.A n, y = b n z + L'.f n w) ∧ L.g n z = x := by
  -- `a (δ x) = δ' (g' y) = 0`, so `δ x = 0` and `x = g z`; then `g'` kills `y - b z`
  have hδ : L.δ n x = 0 := (map_eq_zero_iff _ ha_inj).1 <| by
    rw [h.comm_delta, hxy, (L'.exact_g_delta n).apply_apply_eq_zero]
  obtain ⟨z, hz⟩ := (L.exact_g_delta n x).1 hδ
  obtain ⟨w, hw⟩ := (L'.exact_f_g n (y - b n z)).1 (by rw [map_sub, ← h.comm_g, hz, hxy, sub_self])
  exact ⟨z, ⟨w, by rw [hw, add_sub_cancel]⟩, hz⟩

/-- The surjectivity chase for a morphism h = (a, b, c) of long exact sequences L → L': if a is onto
in degree n and injective in degree n + 1, and `c x = g' y`, then some z has `b z = y` and
`g z = x`. -/
lemma exists_preimage (h : Hom L L' a b c) (ha : Surjective (a n))
    (ha_inj : Function.Injective (a n.succ)) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, b n z = y ∧ L.g n z = x := by
  obtain ⟨z, ⟨w', hy⟩, hz⟩ := h.exists_preimage_mod_f ha_inj y x hxy
  -- lift the correction term along a and add its image to z
  obtain ⟨w, hw⟩ := ha w'
  exact ⟨z + L.f n w, by simp [h.comm_f, hw, hy], by simp [hz, (L.exact_f_g n).apply_apply_eq_zero]⟩

/-- For maps c m : C m → C' m, the component in degree n of `rotateMap c` (c m for n = m + 1, a map
between zero groups for n = 0) is injective if c m is so for n = m + 1. -/
lemma rotateMap_injective (c : (m : ℕ) → L.C m →+ L'.C m)
    (hc : ∀ m : ℕ, n = m + 1 → Function.Injective (c m)) : Function.Injective (rotateMap c n) := by
  cases n with
  | zero => exact fun (x y : PUnit) _ ↦ Subsingleton.elim x y
  | succ m => exact hc m rfl

/-- For maps c m : C m → C' m, the component in degree n of `rotateMap c` (c m for n = m + 1, a map
between zero groups for n = 0) is surjective if c m is so for n = m + 1. -/
lemma rotateMap_surjective (c : (m : ℕ) → L.C m →+ L'.C m)
    (hc : ∀ m : ℕ, n = m + 1 → Surjective (c m)) : Surjective (rotateMap c n) := by
  cases n with
  | zero => exact fun (y : PUnit) ↦ ⟨0, Subsingleton.elim (α := PUnit) _ y⟩
  | succ m => exact hc m rfl

/-- Four lemma for a morphism h = (a, b, c) from L to L', long exact sequences
0 → A⁰ → B⁰ → C⁰ → A¹ → ⋯: if b satisfies the first r of the conditions "injective in degree 0,
surjective in degree 0, injective in degree 1, …" (`BijectiveUpTo`) and c the first r − 1, then a
satisfies the first r. -/
lemma four_lemma (h : Hom L L' a b c) (hb : BijectiveUpTo (fun n : ℕ ↦ b n) r)
    (hc : BijectiveUpTo (fun n : ℕ ↦ c n) (r - 1)) :
    BijectiveUpTo (fun n : ℕ ↦ a n) r := by
  -- Both halves are one of the chases above for a rotation of the sequences, in which the maps of
  -- degree n - 1 are the components in degree n (`rotateMap`; zero maps of zero groups for n = 0).
  refine fun n ↦ ⟨fun hn ↦ ?_, fun hn y ↦ ?_⟩
  · -- injectivity on Aⁿ, from Bⁿ⁻¹ → Cⁿ⁻¹ → Aⁿ → Bⁿ
    refine (injective_iff_map_eq_zero (a n)).2 fun (x : L.A n) (hx : a n x = 0) ↦ ?_
    have hfx : L.f n x = 0 := hb.injective hn (by simp [h.comm_f, hx])
    have hb_prev : Surjective (rotateMap (L := L.rotate) (L' := L'.rotate) b n) :=
      rotateMap_surjective _ fun m hm ↦ hb.surjective (by lia)
    have hc_prev : Function.Injective (rotateMap c n) :=
      rotateMap_injective c fun m hm ↦ hc.injective (by lia)
    exact h.rotate.rotate.eq_zero_of_delta_eq_zero hb_prev hc_prev x hx hfx
  · -- surjectivity on Aⁿ, from Cⁿ⁻¹ → Aⁿ → Bⁿ → Cⁿ: first lift the image of `y` in B'ⁿ
    obtain ⟨x, hx⟩ : ∃ x : L.B n, b n x = L'.f n y := hb.surjective hn _
    have hc_prev : Surjective (rotateMap c n) :=
      rotateMap_surjective c fun m hm ↦ hc.surjective (by lia)
    obtain ⟨z, hz, -⟩ := h.rotate.exists_preimage (n := n) hc_prev (hc.injective (by lia)) y x hx
    exact ⟨z, hz⟩

/-- Five lemma for the morphism h = (a, b, c) from the long exact sequence L to L': if c is
bijective in all degrees (`AllBijective`), then b is bijective in all degrees exactly when a is. -/
lemma five_lemma (h : Hom L L' a b c) (hc : AllBijective fun n : ℕ ↦ c n) :
    (AllBijective fun n : ℕ ↦ b n) ↔ AllBijective fun n : ℕ ↦ a n := by
  refine ⟨fun hb ↦ ?_, fun ha ↦ ?_⟩
  · -- apply the four lemma for every bound r
    rw [allBijective_iff_forall_bijectiveUpTo] at hb hc ⊢
    exact fun r ↦ h.four_lemma (hb r) (hc (r - 1))
  · -- Rotated twice, the morphism has b (n - 1), c (n - 1), a n as its components in degree n, so
    -- the four lemma applied to it gives all b n, as the components in degree n + 1.
    have hc' : AllBijective fun m : ℕ ↦ rotateMap c m := fun m ↦
      ⟨rotateMap_injective c fun k _ ↦ (hc k).injective,
        rotateMap_surjective c fun k _ ↦ (hc k).surjective⟩
    have hb_upTo (r : ℕ) :
        BijectiveUpTo (fun m : ℕ ↦ rotateMap (L := L.rotate) (L' := L'.rotate) b m) r :=
      h.rotate.rotate.four_lemma (allBijective_iff_forall_bijectiveUpTo.1 hc' r)
        (allBijective_iff_forall_bijectiveUpTo.1 ha (r - 1))
    -- the component of `rotateMap b` in degree n + 1 is b n by definition
    exact fun n ↦ allBijective_iff_forall_bijectiveUpTo.2 hb_upTo (n + 1)

end Hom

end LongExactSeq

set_option backward.isDefEq.respectTransparency false

/-- The comparison map of c = (φ, β), with φ = c.functor : C' ⥤ C and β = c.coeffHom : φ ⋙ F → F',
along α: N' → N∘φ sends a class x to α · (x∘φ) · β, where · is the composition of Ext classes and
x∘φ is the restriction of x along φ. -/
lemma Comparison.pull_apply {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F')
    (α : N' ⟶ c.functor ⋙ N) (x : H N F n) :
    c.pull α n x = (mk₀ α).comp
      ((x.mapExactFunctor (restrictAlong c.functor)).comp (mk₀ c.coeffHom) (add_zero n))
        (zero_add n) :=
  rfl

/-- Let c = (φ, β) be a comparison from F on C to F' on C', that is φ : C' ⥤ C and β : φ ⋙ F → F',
and let τ be a morphism from S' to the restriction of S along φ, for short exact complexes S and
S'. Then the maps c.pull τᵢ (restrict along φ, push by β, pull back by τᵢ) form a morphism from
the contravariant Ext sequence of (S, F) to that of (S', F'). -/
lemma Comparison.pull_hom_contravariant (hS : S.ShortExact) (hS' : S'.ShortExact)
    (c : Comparison F F') (τ : S' ⟶ S.map (restrictAlong c.functor)) :
    (contravariant hS F).Hom (contravariant hS' F') (c.pull τ.τ₃) (c.pull τ.τ₂) (c.pull τ.τ₁) := by
  constructor
  · -- τ commutes with the second maps of the complexes
    simp [contravariant, pull_apply, H.map, mapExactFunctor_comp, mapExactFunctor_mk₀, ← τ.comm₂₃]
  · -- τ commutes with the first maps of the complexes
    simp [contravariant, pull_apply, H.map, mapExactFunctor_comp, mapExactFunctor_mk₀, ← τ.comm₁₂]
  · -- the extension class is natural
    simp [contravariant, pull_apply, mapExactFunctor_comp, mapExactFunctor_extClass,
      ← comp_assoc (h₁₂ := zero_add 1), add_comm, ← hS'.extClass_naturality]

/-- For short exact complexes S and S', a morphism τ from the restriction of S along φ to S' and a
map α : N' → N ∘ φ give a morphism from the covariant Ext sequence of (N, S) to that of (N', S').
Its components are the maps pull ⟨φ, τᵢ⟩ α: restrict along φ, push by τᵢ and pull back by α. -/
lemma Comparison.pull_hom_covariant (hS : S.ShortExact) (hS' : S'.ShortExact) {φ : C' ⥤ C}
    (τ : S.map (restrictAlong φ) ⟶ S') (α : N' ⟶ φ ⋙ N) :
    LongExactSeq.Hom (LongExactSeq.covariant hS N) (LongExactSeq.covariant hS' N')
      (pull ⟨φ, τ.τ₁⟩ α) (pull ⟨φ, τ.τ₂⟩ α) (pull ⟨φ, τ.τ₃⟩ α) := by
  constructor
  · -- τ commutes with the first maps of the complexes
    simp [covariant, pull_apply, mapExactFunctor_comp, mapExactFunctor_mk₀,
      comp_assoc (h₂₃ := rfl), τ.comm₁₂]
  · -- τ commutes with the second maps of the complexes
    simp [covariant, pull_apply, mapExactFunctor_comp, mapExactFunctor_mk₀,
      comp_assoc (h₂₃ := rfl), τ.comm₂₃]
  · -- the extension class is natural
    simp [covariant, pull_apply, mapExactFunctor_comp, mapExactFunctor_extClass,
      comp_assoc (h₂₃ := rfl), ShortExact.extClass_naturality (h₂ := hS')]

end New.Variety

/-! ## Cohomology of disjoint unions -/

/-!
## Acyclic covers and Ext of products of coefficients

* `New.Variety.exists_acyclic_cover`: each `M` is a quotient of the free abelian functor on a
  disjoint union of representable functors, with surjective connecting maps in `Ext`; this allows
  dimension shifting.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.BijectiveUpTo end GRHReadable.New.Variety.BijectiveUpTo
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.IsCohomEquiv end GRHReadable.New.Variety.IsCohomEquiv
namespace GRHReadable.New.Variety.IsPointwiseSurjective end GRHReadable.New.Variety.IsPointwiseSurjective
namespace GRHReadable.New.Variety.cech end GRHReadable.New.Variety.cech
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.sigma end GRHReadable.New.Variety.sigma
namespace GRHReadable.New.Variety.witnessed end GRHReadable.New.Variety.witnessed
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

section WitnessCocycles

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Abelian.Ext _root_.FreeAbelianGroup _root_.QuotientAddGroup _root_.Fin _root_.CategoryTheory.ShortComplex _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.freeAb

variable {C : Type _} [Category C] {m n : ℕ} {V L : C ⥤ Type _} (R : Subfunctor (V ⊗ L))

-- Needed: without it, instance search fails on the quotient groups in
-- `shortExact_boundaryFromCoker` and several later steps fail.
set_option backward.isDefEq.respectTransparency false

/-! ### The complex of points with witnesses -/

/-- The functor of points with `m` witnesses: a point `x` of `V` together with `m` points `l i`
of `L` such that each pair `(x, l i)` lies in `R`. -/
def witnessed (m : ℕ) : C ⥤ Type _ where
  obj A := {t : V.obj A × (Fin m → L.obj A) // ∀ i : Fin m, (t.fst, t.snd i) ∈ R.obj A}
  map f := ↾fun t ↦
    ⟨(V.map f t.val.fst, fun i ↦ L.map f (t.val.snd i)), fun i ↦ R.map f (t.property i)⟩

namespace witnessed

/-- Reindexing the witnesses of a point along `g`: the `i`-th new witness is the `g i`-th old
one. -/
def reindexWitness (g : Fin m → Fin n) : witnessed R n ⟶ witnessed R m where
  app _ := ↾fun t ↦ ⟨(t.val.fst, t.val.snd ∘ g), fun i ↦ t.property (g i)⟩

/-- The boundary map from chains with `m + 1` witnesses to chains with `m` witnesses: the
alternating sum of the maps that drop one witness. -/
def boundary (m : ℕ) : freeAb.obj (witnessed R (m + 1)) ⟶ freeAb.obj (witnessed R m) :=
  ∑ j : Fin (m + 1), (-1) ^ j.val • freeAb.map (reindexWitness R j.succAbove)

/-- The natural isomorphism from points with `0` witnesses to points of `V` that forgets the empty
tuple of witnesses. -/
def noWitness : witnessed R 0 ≅ V :=
  NatIso.ofComponents fun A ↦
    ((Equiv.subtypeUnivEquiv fun _ ↦ nofun).trans
      (Equiv.prodUnique (V.obj A) (Fin 0 → L.obj A))).toIso

/-! ### The class of a cocycle -/

/-! ### Naturality -/

end witnessed

end WitnessCocycles

/-!
## Closed classes, dévissage, Čech descent and covers

* `New.Variety.IsClosedClass`: the class P of functors D → Ab contains 0 and, along a short exact
  sequence whose subobject is in P, contains the middle term exactly when it contains the quotient.
* `New.Variety.Devissage`: the five and four lemmas for a family of maps f_{N,n};
  `New.Variety.Comparison.devissage` shows that comparison maps of Ext groups have them.

`New.Variety.cech p m` is the (m+1)-fold fibre power of `E` over `Y`.
-/

section CechDescent

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.New.Variety.witnessed _root_.GRHReadable.New.Variety.cech _root_.Function _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory.Limits

variable {C C' D : Type _} [Category C] [Category C'] [Category D] {Y E : D ⥤ Type 1}
  (F) (p : E ⟶ Y) {P : D ⥤ Ab → Prop} {A B : (D ⥤ Ab.{1}) → ℕ → Type*}
  (f : ∀ (N : D ⥤ Ab) (n : ℕ), A N n → B N n)

/-! ### Closed classes -/

/-- A closed class P of functors D → Ab: (a) P contains every zero functor N (written `𝟙 N = 0`);
(b) for a short exact sequence 0 → X₁ → X₂ → X₃ → 0 with X₁ in P, the middle term X₂ is in P exactly
when the quotient X₃ is. Nothing is asked about X₁ when X₂ and X₃ are in P. -/
def IsClosedClass (P : (D ⥤ Ab.{1}) → Prop) : Prop :=
  (∀ N : D ⥤ Ab, 𝟙 N = 0 → P N) ∧
  ∀ S : ShortComplex (CategoryTheory.Functor.{_, 1, _, 2} D Ab),
    ShortExact S → P S.X₁ → (P S.X₂ ↔ P S.X₃)

/-- If N is a zero object (its identity is zero), then every group Extⁿ(N, F) has at most one
element. -/
lemma H.subsingleton_of_id_eq_zero {N : AbFunctor C} (h_id : 𝟙 N = 0) (F : AbFunctor C) (n : ℕ) :
    Subsingleton (H N F n) := by
  -- every class is its composite with the identity of `N`, which is zero
  refine ⟨fun x y ↦ ?_⟩
  rw [← x.mk₀_id_comp, ← y.mk₀_id_comp]
  simp [h_id]

/-- The stepwise four lemma for the family f: along every short exact sequence 0 → X₁ → X₂ → X₃ → 0,
the first r conditions of `New.Variety.BijectiveUpTo` at X₂ and the first r − 1 at X₁ give the first
r at X₃. -/
structure StepwiseFourLemma where
  /-- The first r conditions at X₂ and the first r − 1 at X₁ give the first r at X₃. -/
  bijectiveUpTo_quotient {X : ShortComplex (CategoryTheory.Functor.{_, 1, _, 2} D Ab)} {r : ℕ} :
      ShortExact X → BijectiveUpTo (f X.X₂) r → BijectiveUpTo (f X.X₁) (r - 1) →
        BijectiveUpTo (f X.X₃) r

/-! ### Dévissage -/

/-- The five and four lemmas for a family of maps f_{N,n} : A N n → B N n, indexed by functors N :
D → Ab and degrees n, as for a map of contravariant δ-functors. In `bijectiveUpTo_quotient`, `r - 1`
is subtraction of natural numbers; for r = 0 there is no condition. -/
structure Devissage extends StepwiseFourLemma f where
  /-- Five lemma: the functors on which `f` is bijective in all degrees form a closed class. -/
  isClosedClass : IsClosedClass (AllBijective <| f ·)

/-- For a comparison (φ,β) from F to F', exact functors Φ, Φ' and a natural map η: Φ'N → (ΦN)∘φ,
the induced maps Ext^n(ΦN,F) → Ext^n(Φ'N,F') have the five- and four-lemma properties
`New.Variety.Devissage`. -/
lemma Comparison.devissage {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F')
    (Φ : (D ⥤ Ab) ⥤ C ⥤ AddCommGrpCat) {Φ' : (D ⥤ Ab) ⥤ C' ⥤ AddCommGrpCat}
    (η : Φ' ⟶ Φ ⋙ restrictAlong c.functor) [IsExactFunctor Φ] [IsExactFunctor Φ'] :
    Devissage fun (N : D ⥤ Ab) (n : ℕ) ↦ c.pull (η N) n := by
  -- A short exact sequence gives a morphism of long exact sequences; the four and five lemmas
  -- `LongExactSeq.Hom.four_lemma` and `LongExactSeq.Hom.five_lemma` apply to it.
  have ladder (X : ShortComplex (D ⥤ Ab.{1})) (hX : X.ShortExact) :
      (LongExactSeq.contravariant (hX.map_of_exact Φ) F).Hom
        (LongExactSeq.contravariant (hX.map_of_exact Φ') F')
        (c.pull (X.mapNatTrans η).τ₃) (c.pull (X.mapNatTrans η).τ₂)
        (c.pull (X.mapNatTrans η).τ₁) :=
    c.pull_hom_contravariant (hX.map_of_exact Φ) (hX.map_of_exact Φ') (mapNatTrans X η)
  refine
    { bijectiveUpTo_quotient := fun hX ↦ (ladder _ hX).four_lemma
      isClosedClass := ⟨fun N hN n ↦ ?_, fun X hX ↦ (ladder X hX).five_lemma⟩ }
  -- For `N = 0` both cohomology groups are trivial.
  have h_sub : Subsingleton (H (Φ.obj N) F n) :=
    H.subsingleton_of_id_eq_zero (by simp [← Φ.map_id, hN]) F n
  have h_sub' : Subsingleton (H (Φ'.obj N) F' n) :=
    H.subsingleton_of_id_eq_zero (by simp [← Φ'.map_id, hN]) F' n
  exact ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩

variable {f}

/-- The projection from the one-fold fibre power `cech p 0` to E is an isomorphism. -/
instance instIsIsoFunctorTypeProjOfNatNatFinHAdd : IsIso (proj p 0 0) :=
  (isoOfAppBijective _ fun _ ↦
    ((Equiv.subtypeUnivEquiv (by simp)).trans (.funUnique (Fin 1) _)).bijective).isIso_hom

/-- p: E → Y is a cover for F: the inclusion of the image of p in Y induces bijections on
Ext^n(Z[−],F) for all n. -/
def IsCover : Prop := IsCohomEquiv F (freeAb.map (Subfunctor.range p).ι)

lemma IsPointwiseSurjective.isCover {F : AbFunctor D} (hp : IsPointwiseSurjective p) :
    IsCover F p := by
  -- `range p` is all of `Y`, so its inclusion is an isomorphism
  have : IsIso (range p).ι := (range p).eq_top_iff_isIso.1 (by aesop : range p = ⊤)
  exact .of_isIso _

end CechDescent

/-!
## Pointwise bijections and pull-back squares of set-valued functors

* `New.Variety.IsCohomEquiv.of_bijective`: a map that is bijective at every object induces
  bijections on all `Extⁿ(ℤ[-], F)`.
* `New.Variety.isPullback_iff`: a square is a pull-back exactly when it commutes and is a pull-back
  of sets at every object; fibre products and fibre powers give such squares.
-/

section BijectiveEquivalence

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.New.Variety.cech _root_.Fin

variable {C : Type _} [Category C] {Y E W V : C ⥤ Type 1} {p : E ⟶ Y} {u : W ⟶ Y} {q : V ⟶ W}
  {v : V ⟶ E}

/-- A map `p : E ⟶ Y` that is bijective at every object is an isomorphism, so `ℤ[E] ⟶ ℤ[Y]` is an
equivalence for every coefficient functor `F`. -/
lemma IsCohomEquiv.of_bijective {F : AbFunctor C} (hp_bij : AllBijective fun B : C ↦ p B) :
    IsCohomEquiv F (freeAb.map p) :=
  of_isIso (freeAb.map (isoOfAppBijective p hp_bij).hom)

end BijectiveEquivalence

/-! ## Bijective comparisons: representable case, fibres, universal points -/

section BijectiveComparisons

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.cech _root_.CategoryTheory.Arrow _root_.GRHReadable.New.Variety.BijectiveUpTo _root_.GRHReadable.New.Variety.sigma _root_.GRHReadable.New.Variety.IsPointwiseSurjective _root_.CategoryTheory.Iso

variable {C C' C'' : Type 1} [Category C] [Category C'] [Category C'']
  {F G N : AbFunctor C} {F' G' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {Y E : C ⥤ Type 1}
  {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} (c : Comparison F F') {A : C} {B : C'}
  (u : Y' ⟶ c.functor ⋙ reprBy A)

/-! ### Bijective comparisons and representable functors -/

/-- For a comparison (φ,β) from F to F' and α: N' → N∘φ, the property that Ext^n(N,F) →
Ext^n(N',F') is bijective for every n. -/
def Comparison.IsBijective {N : AbFunctor C} {N' : AbFunctor C'} (α : N' ⟶ c.functor ⋙ N) : Prop :=
  ∀ n : ℕ, Bijective (c.pull (N := N) (N' := N') α n)

/-- A map α: N → G of functors from C to abelian groups is an equivalence for F if and only if
the identity comparison from F to itself is bijective along α in every degree. -/
lemma isCohomEquiv_iff_isBijective {α : N ⟶ G} :
    IsCohomEquiv F α ↔ (Comparison.id F).IsBijective α := by
  simp [IsCohomEquiv, Comparison.IsBijective]

alias ⟨IsCohomEquiv.bij, Comparison.IsBijective.eqv⟩ := isCohomEquiv_iff_isBijective

namespace Comparison

variable {c} {c' : Comparison F' F''} {α : N' ⟶ c.functor ⋙ N} {α' : N'' ⟶ c'.functor ⋙ N'}

/-- Let c, c' be comparisons from F to F' and F' to F'', with c' bijective in all degrees along α'.
Then c is bijective along α exactly if the composite comparison is bijective along γ, the composite
of α' with α whiskered by `c'.functor`. -/
lemma IsBijective.trans_iff (h_bij' : c'.IsBijective α') {γ : N'' ⟶ c'.functor ⋙ c.functor ⋙ N}
    (hγ : α' ≫ whiskerLeft c'.functor α = γ) :
    (c.trans c').IsBijective γ ↔ c.IsBijective α := by
  -- in each degree the composite comparison is that of `c` followed by a bijection
  simp [IsBijective, ← (h_bij' _).of_comp_iff', comp_def, pull_trans, hγ]

/-- Bijective comparisons compose: if `c` is bijective along `α` and `c'` along `α'`, the composite
comparison is bijective along the composite `γ` of `α'` with `α` whiskered by `c'.functor`. -/
lemma IsBijective.trans (h_bij : c.IsBijective α) (h_bij' : c'.IsBijective α')
    {γ : N'' ⟶ c'.functor ⋙ c.functor ⋙ N} (hγ : α' ≫ whiskerLeft c'.functor α = γ) :
    (c.trans c').IsBijective γ :=
  (h_bij'.trans_iff hγ).mpr h_bij

attribute [instance] subsingleton_of_projective

end Comparison

end BijectiveComparisons

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.DenseSubfunctors
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Subfunctor _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.GRHReadable.New.Variety.Comparison _root_.Types _root_.CategoryTheory.Types _root_.CategoryTheory.Limits.Types _root_.CategoryTheory.Limits.biprod _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.IsPushout

variable {C : Type _} [Category C] {F} {Y E : C ⥤ Type 1} {U V : Subfunctor Y} {g : E ⟶ Y}

namespace IsCohomDense

/-! ### Dense subfunctors -/

/-- A subfunctor U that is all of Y is dense for F. The hypothesis is stated as `⊤ ≤ U`. -/
lemma of_top_le (h : ⊤ ≤ U) : IsCohomDense F U := by
  obtain rfl : U = ⊤ := top_unique h
  exact fun _ _ ↦ of_isIso (freeAb.map (ι ⊤))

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
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.CategoryTheory.Functor _root_.DirectSum _root_.Function _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.LongExactSeq

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

/-! ### The pointwise tensor product and flat functors -/

/-! ### Total cohomology and the Yoneda product -/

namespace TotalH

/-- For an exact functor Φ and u in total Ext(ΦF,K), the additive map x ↦ Φx·u (Yoneda product)
from total Ext(N,F) to total Ext(ΦN,K). -/
def mapThenComp {K : AbFunctor C'} (u : TotalH (Φ F) K) : TotalH N F →+ TotalH (Φ.obj N) K :=
  (comp.flip u).comp (map (N := N) Φ)

/-! ### Reassociated forms -/

/-! ### The exact triangle and representable functors -/

end TotalH

/-! ### External products -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

/-- The module of Borel semi-invariant polynomials in rows (τ,a), coloured by τ, whose weight is
the partition tuple built from κ using heights below |n_τ|. It is the span ∇ of the products of
minors, one for each column of the diagram (`span_fillingPoly`). -/
abbrev nablaFamily : Submodule R (MatrixPoly (Sigma n) R) :=
  nabla R (fst (β := n)) (diagramWeight (rankAt n) κ)

variable {R n n'} (y : (Σ τ : Φ, n τ) × ℕ → R) (α : σ →₀ ℕ) (a : R) (f g : MvPolynomial σ R) (i : σ)
  (F : MvPowerSeries σ R)

/-! ### Substitutions and evaluations -/

attribute [local simp] _root_.GRHReadable.New.fockPairing
attribute [local simp↓ low] _root_.GRHReadable.New.jet_eq_sum
attribute [local simp↓] _root_.GRHReadable.New.jet_mul_X
/-- The Fock pairing of a constant `a` with `g` is `a` times the constant term of `g`. -/
lemma fockPairing_C : fockPairing R (C a) g = a * constantCoeff g := by
  classical
  aesop

/-- For a family i of fillings, a place τ and a row a, the number of entries of the filling i_τ
equal to a. -/
def tableauWeight {κ : Φ → ℕ → ℕ} (i : WeylIndexFamily n κ) (τ : Φ) (a : n τ) : ℕ :=
  ∑ h : Fin (rankAt n τ), ∑ j : Fin (κ τ h), #{s : Fin h | (i τ).val h j s = a}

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

/-! ### Substitution and the Fock pairing -/

/-- The adjoint of substitution by `z` for the Fock pairing is substitution by the transposes. -/
lemma fockPairing_rowSubst [∀ τ : Φ, DecidableEq (n τ)] (p : MatrixPoly ((τ : Φ) × n' τ) R) :
    ∀ q : MvPolynomial (((τ : Φ) × n τ) × ℕ) R,
      fockPairing R (rowSubst z p) q = fockPairing R p (rowSubst (fun τ : Φ ↦ (z τ)ᵀ) q) := by
  classical
  set w : MatrixPoly ((τ : Φ) × n τ) R →ₐ[R] MatrixPoly ((τ : Φ) × n' τ) R :=
    rowSubst fun τ ↦ (z τ)ᵀ
  -- The chain rule for the transposed substitution `w`, by induction on `q` (Leibniz rule).
  have h_chain (q : MatrixPoly ((τ : Φ) × n τ) R) (τ : Φ) (b : n' τ) (k : ℕ) :
      (w q).pderiv (⟨τ, b⟩, k) = ∑ a : n τ, z τ b a • w (q.pderiv (⟨τ, a⟩, k)) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [w, rowSubst]
    | add q₁ q₂ h₁ h₂ => simp [h₁, h₂, sum_add_distrib, smul_add]
    | mul_X q j h_q =>
      -- The Leibniz rule for `w q * w (X j)`; the derivative of `w (X j)` is an entry of `z`.
      obtain ⟨⟨τ', a'⟩, k'⟩ := j
      have h_X : w (X (⟨τ', a'⟩, k')) = ∑ d : n' τ', z τ' d a' • X (⟨τ', d⟩, k') := by
        simp [w, rowSubst]
      simp [h_q, mul_sum (ι := n _), apply_ite, sum_add_distrib, Pi.single_apply, smul_add, h_X]
      -- Both sides are `z τ b a' • w q` if `τ' = τ` and `k' = k`, and `0` otherwise; `aesop`
      -- matches the dependent pairs.
      show (w q * ∑ x : n' τ', if (τ' = τ ∧ x ≍ b) ∧ k' = k then z τ' x a' • 1 else 0) =
          ∑ x : n τ, if (τ' = τ ∧ a' ≍ x) ∧ k' = k then z τ b x • w q else 0
      aesop (add simp ite_and)
  -- Induction on `p`: multiplication by a variable is adjoint to the partial derivative.
  induction p using MvPolynomial.induction_on with
  | C a => simp [w, fockPairing_C, hom_bind₁, rowSubst]
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p j h_p =>
    intro q
    obtain ⟨⟨τ, b⟩, k⟩ := j
    -- `rowSubst z (X j)` is a combination of variables, each of which moves across as `pderiv`.
    have h_X : rowSubst z (X (⟨τ, b⟩, k)) = ∑ a : n τ, z τ b a • X (⟨τ, a⟩, k) := by
      simp [rowSubst]
    simp [fockPairing_mul_X, h_chain, h_X, mul_sum, h_p]

/-! ### The weight, and change of coefficients -/

end New

end Nabla

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.MultivariatePolynomials
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Multivariate polynomials: cost of vanishing, homogenization, Nullstellensatz, Hensel

This file collects lemmas on polynomials in several variables and on algebras of finite type. They
cover commuting partial derivatives, generation by products of polynomials in two sets of variables,
the cost of monomials of polynomials that vanish to high order, and homogenization along a linear
form.

## Main definitions and results

* `New.exists_le_weight_of_mem_vanishingIdeal_pow`: a nonzero polynomial that vanishes to order `d`
  at enough suitable points has a monomial of cost at least `d`.
* `New.exists_isHomogeneous_sub_one_dvd_sub` replaces a polynomial `P` of total degree at most `N`
  by a form `G`, homogeneous of degree `N`, congruent to `P` modulo `F - 1` for a given linear form
  `F`. So `G` and `P` have the same value at every point where `F` equals `1`
  (`New.exists_homogenization`); points are `R`-algebra maps `φ` out of the polynomial ring, with
  values in algebras in `Type`.
* `New.nullstellensatz_exists_le_ker`: the weak Nullstellensatz for an algebra of finite type, with
  points written as `k`-algebra homomorphisms `A → k`.
* `New.exists_mem_colon_of_tangent`: a criterion for an ideal to cut out a section of an affine
  scheme of finite type near a point. Tangent vectors at a `k`-valued point `o` along the fibre are
  the `V`-algebra maps to the dual numbers `k[ε]` that reduce to `o`.
* `New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel` is a several-variable Hensel lemma
  for systems `x i = p i (x)` whose coefficients lie in the maximal ideal. Over a local domain in
  which every monic polynomial of positive degree has a root
  (`New.Variety.IsAbsIntegrallyClosedLocal`), it follows from the local structure of étale algebras:
  a standard étale algebra is given by a monic polynomial, whose residual root lifts.

## Relation to the literature

All results are known. `New.exists_le_weight_of_mem_vanishingIdeal_pow` is a form of the
Combinatorial Nullstellensatz with multiplicity, over any field. Each variable u has a positive
integer κ(u) and the weight 1/κ(u). In place of a grid it uses a set of at least ∏κ(u) points at
which each u^κ(u) agrees with a polynomial of lower weighted degree. A nonzero polynomial vanishing
to order d at all these points then has a monomial of weighted degree at least d. Source: Alon,
Combinatorial Nullstellensatz (1999); Ball–Serra, Punctured combinatorial Nullstellensätze (2009).
-/

/-! ## Partial derivatives of multivariate polynomials commute -/

/-- The formal partial derivatives of a polynomial in several variables commute. -/
lemma New.pderiv_comm {σ A : Type*} [CommRing A] (a b : σ) (p : MvPolynomial σ A) :
    (p.pderiv b).pderiv a = (p.pderiv a).pderiv b := by
  classical
  ext m
  -- Both coefficients are the same multiple of the coefficient of `p` at `m + eₐ + e_b`.
  obtain rfl | h_ne := eq_or_ne a b
  · rfl
  · simp [MvPolynomial.coeff_pderiv, add_right_comm m (Finsupp.single a 1), h_ne, h_ne.symm,
      mul_right_comm]

/-! ## Polynomials in two covering sets of variables -/

/-!
## Vanishing to order d and the cost of monomials

Each variable `u` has the cost `1/κ_u`, and a monomial costs the sum of the costs of its variables.
-/

/-! ## Homogenization with respect to a linear form -/

/-! ## The weak Nullstellensatz for finite type algebras -/

/-! ## Nakayama's lemma in tangent form -/

/-! ## Hensel's lemma in several variables -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.EtaleCharts
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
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

/-- Affine d-space: the functor A ↦ A^d on k-algebras. -/
def affineSpace : CommAlg k ⥤ Type 1 where
  obj A := ULift (Fin d → A)
  map f := ↾fun v ↦ ⟨f ∘ v.down⟩

end Definitions

end New.Variety

end OpenSubfunctors

/-!
## Calculus of étale charts and covers by pieces étale over tori

* `New.Variety.EtaleChart.exists_eq_iff_coordinate_eq`: two points of a chart are equal iff their
  coordinates agree and a fixed element of `a.coordRing ⊗ a.coordRing` maps to a unit.
-/

/-!
## Closed classes of bijective comparisons and charted schemes

The functors `N` (first arguments of `Extⁿ`) on which a comparison of cohomologies is bijective form
a closed class, as used in the definition of charting subfunctors; a scheme is charted if it has
such a subfunctor. A comparison `c` (`New.Variety.Comparison`) is a functor `φ : C' ⥤ C` with a map
`φ ⋙ F ⟶ F'`. `c.IsBijective α` says that `Extⁿ(N, F) → Extⁿ(N', F')` along `α : N' ⟶ φ ⋙ N` is
bijective for all `n`. Both sides lie over a category `D` through `ψ`, `ψ'` and `η : ψ' ⟶ φ ⋙ ψ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GeometricPoints
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry.Scheme _root_.CategoryTheory.Over _root_.CategoryTheory.Limits.pullback _root_.Pullback _root_.AlgebraicGeometry.Scheme.Pullback _root_.Set

namespace New

/-- A nonempty locally closed subset of a scheme `X` locally of finite type over an algebraically
closed field `k` contains the image of a `k`-point, that is, of a section `x : Spec k ⟶ X` of the
structure morphism `s`. -/
lemma exists_section_mem {k : Type*} {X : Scheme} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {S : Set X} (hS : IsLocallyClosed S)
    (hS_ne : S.Nonempty) :
    ∃ x : Spec (.of k) ⟶ X, x ≫ s = 𝟙 (Spec (.of k)) ∧ x (default : Spec (.of k)) ∈ S := by
  -- `X` is a Jacobson space, so `S` contains a closed point; over `k` a closed point is a
  -- `k`-point.
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x, hxS, hx : IsClosed {x}⟩ := nonempty_inter_closedPoints hS_ne hS
  exact ⟨pointOfClosedPoint s x hx, pointOfClosedPoint_comp s x hx,
    by simpa [pointOfClosedPoint] using hxS⟩

/-- Let `X` be a scheme over `Spec k`, locally of finite type, with `k` an algebraically closed
field. A nonempty locally closed subset `S` of `X` contains the image of a `k`-point, that is, of a
morphism over `Spec k` from the unit object `𝟙_` (`Spec k` over itself) to `X`. This is
`New.exists_section_mem` in the category of schemes over `Spec k`. -/
lemma exists_point_mem {k : Type*} [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] {S : Set X.left} (hS : IsLocallyClosed S) (hS_ne : S.Nonempty) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X, x.left (default : Spec (.of k)) ∈ S := by
  obtain ⟨x, hx_section, hx_mem⟩ := exists_section_mem X.hom hS hS_ne
  exact ⟨homMk x hx_section, hx_mem⟩

/-- Let `X` be a commutative group scheme (`grp`, a `New.AddObj` structure) locally of finite type
over an algebraically closed field `k`, with structure morphism `s`, and let `P` be a property of
morphisms of schemes induced by a property `Q` of ring maps. If a nonempty open subscheme
`i : Y ⟶ X` has `P` over `k`, so does `X`. -/
lemma AddObj.property_of_isOpenImmersion {k : Type} {X : Scheme} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {P : MorphismProperty Scheme}
    {Q : {R S : Type} → [CommRing R] → [CommRing S] → (R →+* S) → Prop} [HasRingHomProperty P Q]
    (grp : AddObj (Over.mk s)) {Y : Scheme} (i : Y ⟶ X) [IsOpenImmersion i] (hY : Nonempty Y)
    (hP : P (i ≫ s)) : P s := by
  -- The translates of `i` (for the group structure `grp`) cover `X`, each has `P` over `k`, and
  -- `P` is local on the source.
  let Pt : Type := 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk s
  let c : Spec (.of k) := default
  have : LocallyOfFiniteType (Over.mk s).hom := inferInstanceAs (LocallyOfFiniteType s)
  obtain ⟨y, a, ha⟩ : ∃ y : Pt, y.left c ∈ range i :=
    exists_point_mem (Over.mk s) i.isLocallyClosed_range (range_nonempty i)
  let t (z : Pt) : Y ⟶ X := i ≫ (translation z).left
  let U : X.Opens := ⨆ z : Pt, (t z).opensRange
  have h_cover (x : X) : ∃ (z : Pt) (b : Y), t z b = x := by
    suffices x ∈ U by simpa [U]
    -- Otherwise the closed complement of `U` has a `k`-point `z`; but translation by `z - y`
    -- carries `y`, which lies in the image of `i`, to `z`.
    by_contra hx
    obtain ⟨z, hz⟩ : ∃ z : Pt, z.left c ∈ (U : Set X)ᶜ :=
      exists_point_mem (Over.mk s) U.isOpen.isClosed_compl.isLocallyClosed ⟨x, hx⟩
    refine hz (TopologicalSpace.Opens.mem_iSup.2 ⟨z - y, a, ?_⟩)
    have h_yz : y ≫ translation (z - y) = z := by simp [Pt, comp_add]
    show (translation (z - y)).left (i a) = z.left c
    rw [ha, ← Hom.comp_apply, ← comp_left, h_yz]
  refine IsZariskiLocalAtSource.of_openCover (.mkOfCovers _ _ t h_cover) fun z ↦ ?_
  -- Translations are morphisms over `k`.
  show P ((i ≫ (translation z).left) ≫ (Over.mk s).hom)
  rwa [Category.assoc, (translation z).w]

/-- A standard smooth ring map is standard smooth of some relative dimension. -/
lemma exists_isStandardSmoothOfRelativeDimension {R T : Type} [CommRing R] [CommRing T]
    {φ : R →+* T} (hφ : φ.IsStandardSmooth) : ∃ n : ℕ, φ.IsStandardSmoothOfRelativeDimension n := by
  algebraize [φ]
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hφ
  exact ⟨P.dimension, ι, σ, hσ, hι, P, rfl⟩

/-- Let `f : X ⟶ S` map the affine open `V` into the affine open `U`. If the ring map
`Γ(S, U) ⟶ Γ(X, V)` is standard smooth of relative dimension `n`, then `Spec Γ(X, V) ⟶ S` is smooth
of relative dimension `n`. -/
lemma smoothOfRelativeDimension_fromSpec_comp {X S : Scheme} {f : X ⟶ S} {U : S.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) {n : ℕ}
    (hn : (f.appLE U V hVU).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (hV.fromSpec ≫ f) := by
  rw [← hU.SpecMap_appLE_fromSpec f hV hVU]
  have : SmoothOfRelativeDimension n (Spec.map (f.appLE U V hVU)) := HasRingHomProperty.Spec_iff.2
    (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hn)
  -- The open immersion `hU.fromSpec` has relative dimension `0`.
  exact smoothOfRelativeDimension_comp n 0 (Spec.map (f.appLE U V hVU)) hU.fromSpec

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

section AbelianIntegral

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Algebra _root_.CategoryTheory.Algebra _root_.CategoryTheory.MorphismProperty _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Set _root_.AlgebraicGeometry.LocallyOfFiniteType

namespace New.Variety

/-- An étale algebra over an integral domain is reduced. -/
lemma isReduced_of_algebra_etale (A B : Type*) [CommRing A] [CommRing B] [IsDomain A]
    [Algebra A B] [Algebra.Etale A B] : IsReduced B := by
  -- `B` is flat over `A`, so it embeds in `K ⊗[A] B`, which is unramified over the field `K`.
  let K : Type _ := FractionRing A
  have : IsReduced (K ⊗[A] B) := FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective _ (includeRight_injective (IsFractionRing.injective A K))

/-- The form of `New.Variety.isReduced_of_algebra_etale` in which étaleness of `B` over the domain
`A` is an explicit hypothesis, from which the algebra structure is inferred. -/
lemma isReduced_of_etale {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] {alg : Algebra A B}
    (h_etale : Algebra.Etale A B) : IsReduced B :=
  isReduced_of_algebra_etale A B

/-- A smooth morphism of schemes is geometrically reduced. -/
instance instGeometricallyReducedOfSmooth_solutions {X Y : Scheme.{0}} (s : X ⟶ Y) [hs : Smooth s] : GeometricallyReduced s := by
  -- The base change `t` to a field is smooth, so locally it is étale over a polynomial ring over
  -- the field, which is a domain; reducedness passes to the stalks.
  refine ⟨fun K _ y Z _ t h_pullback ↦ ?_⟩
  have : AlgebraicGeometry.Smooth t := of_isPullback h_pullback hs
  suffices ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) from isReduced_of_isReduced_stalk Z
  intro x
  obtain ⟨U, -, V, hV, hx, hVU, h_smooth⟩ := Smooth.exists_isStandardSmooth t x
  have : Nonempty U := ⟨⟨t x, hVU hx⟩⟩
  obtain ⟨n, g, -, h_etale : g.Etale⟩ := h_smooth.exists_etale_mvPolynomial
  have h_red : _root_.IsReduced Γ(Z, V) := isReduced_of_etale h_etale
  -- The stalk at `x` is a localization of `Γ(Z, V)`.
  let : Algebra Γ(Z, V) (Z.presheaf.stalk x) := Z.presheaf.algebra_section_stalk (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact isReduced_localizationPreserves (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ h_red

end New.Variety

end AbelianIntegral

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
-- module Solutions.GRHReadable.Lib.General.Groups.BesselGroups
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Block triangular groups, unipotent Bessel groups, Levi and parahoric subgroups

This file treats matrix groups over a commutative ring `R`, with an involution where unitary groups
are concerned. The space has the basis `e₁, …, e_ϱ`, then a middle block, then `e*₁, …, e*_ϱ`; the
index type is `New.SplitIndex ϱ μ`. The form `New.Shape.Form.splitGram T` consists of `ϱ` hyperbolic
planes and the middle Gram matrix `T`. In `New.Shape.BesselIndex` the middle block is `κ` and one
more vector `z`.

The file also defines the Kronecker product of a finite family of matrices and the character
`New.wave` of `ℂ`.

* `New.BesselIndex.level`, `New.Shape.besselFrame`, `New.Shape.Form.frameGram`: the levels of the
  basis vectors, the frame `(e₁, …, e_ϱ, z)`, and the products of the frame with its image under
  a matrix `γ`.
* `New.parabolic`, `New.agreeWithOneOn`, `New.unitriangular`: the block upper triangular matrices
  for a level function, the invertible matrices that agree with the identity on the entries picked
  out by a relation, and the block upper triangular matrices with all diagonal blocks `1`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`: subgroups of the unitary group
  `New.Shape.Form.G` cut out by such conditions, where `New.U` is the unitary group of a Gram
  matrix.
* `New.levi`, `New.parahoric`: the Levi subgroups and the parahoric subgroups of `GL_k` over a
  commutative local ring.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.FloorGroups` for sources.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S : Type*} [Fintype S]
  {a b c : S → Type} (A : ∀ s : S, Matrix (a s) (b s) R)
  {R' : Type*} [CommRing R'] (φ : R →+* R')

/-! ### Tensor products of matrices and a character -/

/-! ### The basis, its levels, the form and the frame -/

/-- The index, in the basis of the whole space, of the basis vector j of X₀. -/
abbrev Shape.indexX₀ (j : 𝔰.κ) : 𝔰.BesselIndex := Sum.inr (Sum.inl (Sum.inl j))

/-- The rank r of the whole space: the number of elements of the basis index set
`New.Shape.BesselIndex`. -/
abbrev Shape.r : ℕ := Fintype.card 𝔰.BesselIndex

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α] (lev : n → α)

variable {𝔰} (T : 𝔰.Form R)

/-! ### Block triangular groups -/

/-- If `d` is block upper triangular and `u` is block upper unitriangular, both for the level
function `lev`, then `d⁻¹ * u * d` is block upper unitriangular for `lev`. -/
lemma conj_mem_unitriangular {lev : n → α} {u d : GL n R} (hd : d.val.BlockTriangular lev)
    (hu : u ∈ unitriangular lev R) :
    d⁻¹ * u * d ∈ unitriangular lev R := by
  -- Compare `d⁻¹ * u * d` with `d⁻¹ * 1 * d` term by term: in a nonzero term `d⁻¹ i k * _ * d l j`
  -- we have `lev l ≤ lev j ≤ lev i ≤ lev k`, so that `u k l` is the entry of `1`.
  intro i j hij
  have hd_inv : d⁻¹.val.BlockTriangular lev := (parabolic lev).inv_mem hd
  have h_term : ∀ k l : n, d⁻¹.val i k * u.val k l * d.val l j =
      d⁻¹.val i k * (1 : Matrix n n R) k l * d.val l j := fun k l ↦ by
    grind [@hd_inv i k, @hd l j, hu k l, not_le]
  calc (d⁻¹ * u * d).val i j = (d⁻¹.val * (1 : Matrix n n R) * d.val) i j := by
        simp only [Units.val_mul, mul_apply, sum_mul, h_term]
    _ = (1 : Matrix n n R) i j := by simp

/-! ### Minors, diagonal scalings, frame matrices and the unitary group -/

/-! ### The Bessel groups, Levi and parahoric subgroups -/

export Shape (besselFrame middleGram)

export Shape.Form (splitGram frameGram )

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.ProfiniteCharacters
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# ℚ/ℤ, characters of profinite groups, and extension of homomorphisms

`New.QZ` is `ℚ/ℤ` with the discrete topology, and a character of a profinite group `G`
(`New.QZChar G`) is a continuous homomorphism `G → ℚ/ℤ`. The file first proves elementary facts:
the exponential embedding of `ℚ/ℤ` into `ℂˣ`, the embedding of `ZMod n` into `ℚ/ℤ`, extension of
homomorphisms into divisible groups, and equality of the orders of a finite abelian group and its
dual. It then shows that characters separate points of the topological abelianisation of `G`, and
that additive maps from characters to `ℚ/ℤ` are evaluations at its points; these facts are used to
build Artin maps from their values on characters. `New.QZChar.abelianLift χ` denotes the map
induced by `χ` on the abelianisation, with values written multiplicatively.

## Main definitions and results

* `New.QZ.exists_extend`: for abelian groups, homomorphisms to a divisible group extend along any
  homomorphism whose kernel they kill.
* `New.card_hom_QZ`: a finite abelian group and its dual have the same order.
* `New.QZChar.mem_of_forall_abelianLift`, `New.QZChar.abelianization_ext`: characters separate a
  point from a closed subgroup of the abelianisation, and hence separate points.
* `New.QZChar.exists_hom_abelianLift_eq`: every additive map from characters to `ℚ/ℤ` is evaluation
  at a point of the abelianisation, in a form that is multiplicative in a parameter.
* `New.QZChar.continuous_iff_forall_isOpen_ker_comp`: a homomorphism from a commutative topological
  group to the abelianisation is continuous exactly when its composite with each character has open
  kernel.
* `New.exists_monoidHom_extend`, deduced from `New.QZ.exists_extend`: a homomorphism
  `θ` from a commutative group into a divisible commutative group, trivial on the preimage of a
  subgroup `H` under a homomorphism `f` of commutative groups, factors through `f` by a homomorphism
  trivial on `H`.

Notions from other files:
* `New.Z1 ρ`: the continuous 1-cocycles of `ρ`, that is the continuous `f : G → M` with
  `f (g h) = f g + ρ g (f h)`; `New.QZChar G` is the case of the trivial action on `ℚ/ℤ`.
* `New.QZChar.toHom χ`: the character `χ` as a group homomorphism to `ℚ/ℤ` written
  multiplicatively; `New.QZChar.ker χ` is its kernel.
-/

noncomputable section

/-! ## ℚ/ℤ, embeddings of ZMod n and duals of finite abelian groups -/

section RatModInt

open _root_.GRHReadable.Nat _root_.Nat _root_.Function _root_.QuotientAddGroup _root_.AddCircle _root_.CharacterModule _root_.ZMod _root_.NeZero _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.AddMonoid

variable {n : ℕ}
  {G H A B W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid H]
  [TopologicalSpace H] [ContinuousMul H] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]


namespace New.QZ

/-- Every element of `ℚ/ℤ` is the class of a rational number. -/
lemma mk_surjective : Surjective mk := mk'_surjective (AddSubgroup.zmultiples 1)

/-- The class of a rational number in `ℚ/ℤ` is zero exactly when the number is an integer. -/
lemma mk_eq_zero_iff {x : ℚ} : mk x = 0 ↔ ∃ k : ℤ, x = k :=
  (coe_eq_zero_iff 1).trans (by simp [eq_comm])

/-- The group homomorphism from `ℚ/ℤ`, written multiplicatively, to `ℂˣ` sending the class of `x`
to `exp (2 π i x)`. -/
def expUnit : Multiplicative QZ →* ℂˣ :=
  Circle.toUnits.comp
    (toCircle_addChar.compAddMonoidHom
      (map (AddSubgroup.zmultiples 1) (AddSubgroup.zmultiples 1) (Rat.castHom ℝ)
        (by simp))).toMonoidHom

/-- The value of `expUnit` at the class of a rational number `x` is `exp (2 π i x)`. -/
lemma coe_expUnit_ofAdd_mk (x : ℚ) :
    (expUnit (.ofAdd (mk x)) : ℂ) = Complex.exp (x * (2 * Real.pi * Complex.I)) := by
  change Complex.exp ((2 * Real.pi / 1 * (x : ℝ) : ℝ) * Complex.I) = _
  congr 1
  push_cast
  ring

/-- The homomorphism `expUnit : x ↦ exp (2 π i x)` from `ℚ/ℤ` to `ℂˣ` has trivial kernel. -/
lemma expUnit_eq_one_iff {a : Multiplicative QZ} : expUnit a = 1 ↔ a = 1 := by
  obtain ⟨x, rfl⟩ : ∃ x : ℚ, Multiplicative.ofAdd (mk x) = a := mk_surjective a.toAdd
  -- `exp (2 π i x) = 1` exactly when the rational number `x` is an integer.
  rw [Units.ext_iff, coe_expUnit_ofAdd_mk, Units.val_one, Complex.exp_eq_one_iff, ofAdd_eq_one,
    mk_eq_zero_iff]
  simp only [mul_left_inj' Complex.two_pi_I_ne_zero]
  norm_cast

/-! ### The embedding of `ZMod n` -/

end New.QZ

end RatModInt

/-! ## Characters of a profinite group and its abelianisation -/

namespace New

open _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fact _root_.QuotientGroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.New.QZ _root_.DFunLike

attribute [instance] isClosed_topologicalClosure

end New

/-! ## Extension of homomorphisms into a divisible group -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermitianMatrices
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

attribute [local simp low] _root_.GRHReadable.New.principalMinor_eq_det
/-- A principal minor of the block diagonal matrix with blocks `x` and `y` is the product of the
principal minors of `x` and `y` on the indices of each block that satisfy `p`. -/
lemma principalMinor_fromBlocks {y : Matrix m m ℂ} {p : n ⊕ m → Prop} [DecidablePred p] :
    principalMinor (fromBlocks x 0 0 y) p =
      principalMinor x (fun i : n ↦ p (Sum.inl i)) *
        principalMinor y (fun j : m ↦ p (Sum.inr j)) := by
  -- by `principalMinor_eq_det` all three minors are determinants; the left matrix is block diagonal
  simp only [principalMinor_eq_det, ← det_fromBlocks_zero₂₁ _ 0]
  congr 1
  -- the two matrices agree entrywise
  aesop (add simp Matrix.one_apply)

/-! ### Special cases, products and reindexing -/

theorem principalMinor_submatrix (e : m ≃ n) :
    principalMinor (x.submatrix e e) (fun i : m ↦ p (e i)) = principalMinor x p :=
  det_submatrix_equiv_self e.subtypeEquivOfSubtype (x.toSquareBlockProp p)

/-! ### Indefinite unitary groups, and the bound for the determinant -/

end New

end PrincipalMinors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.EmbeddingsAndDifferent
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Embeddings, differents and the maximal real subfield of a CM field

The file collects general lemmas on differents and root discriminants of number fields. It then
compares a CM field `E` with its maximal real subfield E⁺ (`maximalRealSubfield E`), covering the
trace, the norm, the different and the discriminant.

* `star` is complex conjugation on the CM field `E` and on its integers `𝓞 E`.
* `Φ v` is the complex embedding chosen at the infinite place `v`: by `New.PlaceEmbedding` in
  general, and by `New.CMType`, which extends it, for CM fields.
* `New.volÔ E` is `2 ^ r₂ / √|disc E|`, with `r₂` the number of complex places of `E`.

## Main definitions and results

* `New.differentIdeal_eq_span_of_dvd`: a criterion for `f'(x)` to generate the different and for
  `𝓞 L = A[x]`.
* `New.mem_maximalRealSubfield_iff_star_eq`, `New.trace_maximalRealSubfield_eq_add_star`,
  `New.norm_maximalRealSubfield_eq_mul_star`: E⁺ is the fixed field of conjugation, and the trace
  and norm from `E` to E⁺ are `x + x̄` and `x x̄`.
* `New.differentIdeal_eq_top`, `New.abs_discr_eq_discr_maximalRealSubfield_sq`: under
  `New.HasPrimitiveRoot5040` the relative different is trivial and |disc E| = (disc E⁺)².
* `New.volÔ_eq`: the mass `New.volÔ` of the integral finite adeles in terms of the root
  discriminant.
* `New.exists_mixedEquiv_maximalRealSubfield`: the Minkowski space of E⁺ as real functions on the
  infinite places of `E`.
* `New.Variety.prod_embeddings_eq_prod_pairs`: a product over the complex embeddings of a totally
  complex field, grouped into conjugate pairs.
-/

/-! ## Differents and root discriminants -/

/-! ## The maximal real subfield: trace, norm, different and discriminant -/

section RealSubfield

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Algebra _root_.NumberField.InfinitePlace _root_.NumberField.IsCMField _root_.NumberField.IsTotallyReal _root_.Submodule _root_.GRHReadable.Finset _root_.Finset

namespace New

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The mass `volÔ E = 2 ^ r₂ / √|disc E|` of the integral finite adeles of a CM field `E` is
`(rd / 2) ^ (-r)`, with `rd` the root discriminant of `E` and `r` the number of its infinite
places. -/
lemma volÔ_eq : (volÔ E : ℝ) = ((rootDiscr E / 2) ^ Core.numInfPlaces E)⁻¹ := by
  have h_places : nrComplexPlaces E = Core.numInfPlaces E := by
    simp [card_eq_nrRealPlaces_add_nrComplexPlaces]
  have h_sqrt : √|(NumberField.discr E : ℝ)| = rootDiscr E ^ Core.numInfPlaces E := by
    simp [abs_discr_eq_rootDiscr_pow, (rootDiscr_pos E).le]
  simp [volÔ, Int.norm_eq_abs, h_places, h_sqrt, div_pow]

end New

end RealSubfield

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.AxTheorem
attribute [-instance] _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Period.frobEnd_algebraMap _root_.GRHReadable.New.Period.frobEnd_tau _root_.GRHReadable.New.Period.frobEnd_teichmuller _root_.GRHReadable.New.Period.smul_frobEnd _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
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

/-!
## Ax's theorem on invariants of subgroups of the Galois group

For Ax's theorem one halves a bound on the number of points of a `J`-stable set at each step,
replacing the set by the roots of `∑ t, (X - t) ^ 2 ^ k`, where `t` runs over some of its points.
The losses in distance multiply to at most a factor `16`.
-/

section AxTheorem

open _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.IsAlgClosed _root_.IsPrimitiveRoot _root_.IsUltrametricDist _root_.Multiset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Multiset.Nat _root_.PadicComplex _root_.Real _root_.UniformSpace.Completion _root_.IntermediateField _root_.InfiniteGalois _root_.Padic

namespace New.Period

variable {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] {ζ : F}

/-- In an ultrametric normed field, if `‖ζ‖ ≤ 1` then `‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖` for every `a`. -/
lemma norm_pow_sub_one_le_norm_sub_one (hζ_norm : ‖ζ‖ ≤ 1) (a : ℕ) : ‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖ :=
  -- `ζ - 1` divides `ζ ^ a - 1` in the ring of elements of norm at most one
  (Valuation.integer.integers NormedField.valuation).le_of_dvd
    (sub_one_dvd_pow_sub_one ⟨ζ, hζ_norm⟩ a)

/-- If `ζ` is a primitive `p ^ (m + 1)`-th root of unity in an ultrametric normed field `F`, then
`‖ζ - 1‖ ^ φ (p ^ (m + 1)) = ‖p‖`, where `φ (p ^ (m + 1)) = p ^ m (p - 1)`. -/
lemma norm_zeta_sub_one_pow {m : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (m + 1))) :
    ‖ζ - 1‖ ^ φ (p ^ (m + 1)) = ‖(p : F)‖ := by
  -- `p` is the value at `1` of the cyclotomic polynomial, the product of the `1 - ξ` over the
  -- primitive roots `ξ`. Two primitive roots are powers of each other, so `‖1 - ξ‖ = ‖ζ - 1‖`.
  have norm_le {ξ η : F} (hξ : IsPrimitiveRoot ξ (p ^ (m + 1)))
      (hη : IsPrimitiveRoot η (p ^ (m + 1))) : ‖η - 1‖ ≤ ‖ξ - 1‖ := by
    obtain ⟨a, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one hη.pow_eq_one
    exact norm_pow_sub_one_le_norm_sub_one (hξ.isOfFinOrder NeZero.out).norm_eq_one.le a
  have norm_eq (ξ : F) (hξ : ξ ∈ primitiveRoots (p ^ (m + 1)) F) : ‖1 - ξ‖ = ‖ζ - 1‖ := by
    rw [mem_primitiveRoots (NeZero.pos _)] at hξ
    rw [norm_sub_rev, (norm_le hζ hξ).antisymm (norm_le hξ hζ)]
  simp [← eval_one_cyclotomic_prime_pow m, cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod,
    prod_eq_pow_card norm_eq, hζ.card_primitiveRoots]

/-- Let K be algebraically closed, L a normed field over K, f in K[X] with leading coefficient
a, x in L, r ≥ 0. If ‖x − w‖ ≥ r for every root w of f, then ‖f(x)‖ ≥ ‖a‖ r^(deg f). -/
lemma pow_le_norm_aeval {K L : Type*} [Field K] [IsAlgClosed K] [NormedField L] [Algebra K L]
    (f : K[X]) (x : L) {r : ℝ} (hr_nonneg : 0 ≤ r)
    (h_roots_far : ∀ w ∈ f.roots, r ≤ ‖x - algebraMap K L w‖) :
    ‖algebraMap K L f.leadingCoeff‖ * r ^ f.natDegree ≤ ‖aeval x f‖ := by
  -- Factor `f` into linear factors and bound each of the `deg f` factors `x - w` below by `r`.
  have h_norm_aeval : ‖aeval x f‖ = ‖algebraMap K L f.leadingCoeff‖ *
      (f.roots.map fun w : K ↦ ‖x - algebraMap K L w‖).prod := by
    nth_rw 1 [(splits f).eq_prod_roots]
    simp [← normHom_apply, map_multiset_prod]
  have h_prod : r ^ f.roots.card ≤ (f.roots.map fun w : K ↦ ‖x - algebraMap K L w‖).prod := by
    simpa using prod_map_le_prod_map₀ (fun _ ↦ r) _ (fun _ _ ↦ hr_nonneg) h_roots_far
  grw [h_norm_aeval, ← card_roots_eq_natDegree, h_prod]

/-- The radii in the proof of Ax's theorem: `axRadius ε k = ε / 16 * 2 ^ ((2 * k + 4) / 2 ^ k)`.
Let `x ∈ ℂ_p` be fixed by a subgroup `J` of `G_p`, and let every point of `ℚ̄_p` fixed by `J` be
at distance at least `ε` from `x`. Then every point of a `J`-stable set with at most `2 ^ k`
elements is at distance at least `axRadius ε k` from `x` (`axRadius_le_norm_sub_of_mem`). -/
def axRadius (ε : ℝ) (k : ℕ) : ℝ := ε / 16 * 2 ^ ((2 * k + 4) / 2 ^ k : ℝ)

lemma axRadius_zero (ε : ℝ) : axRadius ε 0 = ε := by norm_num [axRadius]

/-- The radii satisfy `axRadius ε (k + 1) ^ 2 ^ k = (2 ^ (k + 1))⁻¹ * axRadius ε k ^ 2 ^ k`: both
sides are `(ε / 16) ^ 2 ^ k * 2 ^ (k + 3)`. -/
lemma axRadius_succ_pow (ε : ℝ) (k : ℕ) :
    axRadius ε (k + 1) ^ 2 ^ k = (2 ^ (k + 1))⁻¹ * axRadius ε k ^ 2 ^ k := by
  have h_succ : axRadius ε (k + 1) ^ 2 ^ k = (ε / 16) ^ 2 ^ k * 2 ^ (k + 3) := by
    rw [axRadius, mul_pow, ← rpow_mul_natCast zero_le_two, ← rpow_natCast 2 (k + 3)]
    congr 2
    push_cast
    field
  have h_k : axRadius ε k ^ 2 ^ k = (ε / 16) ^ 2 ^ k * 2 ^ (2 * k + 4) := by
    rw [axRadius, mul_pow, ← rpow_mul_natCast zero_le_two, ← rpow_natCast 2 (2 * k + 4)]
    simp
  rw [h_succ, h_k]
  field

lemma div_le_axRadius {ε : ℝ} (hε : 0 < ε) (k : ℕ) : ε / 16 ≤ axRadius ε k :=
  le_mul_of_one_le_right (by positivity) (one_le_rpow one_le_two (by positivity))

lemma axRadius_nonneg {ε : ℝ} (hε : 0 < ε) (k : ℕ) : 0 ≤ axRadius ε k :=
  le_trans (by positivity) (div_le_axRadius hε k)

/-- A positive integer `n ≤ m` has `p`-adic norm at least `1 / m`. -/
lemma inv_le_norm_natCast_padic {n m : ℕ} (hn_pos : 0 < n) (h_le : n ≤ m) :
    (m : ℝ)⁻¹ ≤ ‖(n : ℚ_[p])‖ := by
  -- `‖n‖ = p ^ (-v_p(n))`, and `p ^ v_p(n)` divides `n`
  have h_pow_le : (p : ℝ) ^ padicValNat p n ≤ m :=
    mod_cast (le_of_dvd hn_pos pow_padicValNat_dvd).trans h_le
  simpa [norm_eq_zpow_neg_valuation, hn_pos.ne'] using
    inv_anti₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) _) h_pow_le

/-- The induction step of Ax's theorem. Let `x ∈ ℂ_p` be fixed by a subgroup `J` of `G_p`, and let
`ε > 0`. If every point of a `J`-stable multiset of points of `ℚ̄_p` with at most `2 ^ k` distinct
elements is at distance at least `axRadius ε k` from `x`, then every point `z` of a `J`-stable
multiset `S` with at most `2 ^ (k + 1)` distinct elements is at distance at least
`axRadius ε (k + 1)` from `x`. -/
lemma axRadius_succ_le_norm_sub_of_mem [DecidableEq (PadicAlgCl p)]
    {J : Subgroup (Gp p)} {x : ℂ_[p]} (hx : ∀ g ∈ J, g • x = x) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (ih : ∀ S : Multiset (PadicAlgCl p), #S.toFinset ≤ 2 ^ k →
      (∀ g ∈ J, ∀ z : PadicAlgCl p, z ∈ S ↔ g z ∈ S) → ∀ z ∈ S, axRadius ε k ≤ ‖x - z‖)
    {S : Multiset (PadicAlgCl p)} (card_S : #S.toFinset ≤ 2 ^ (k + 1))
    (hS : ∀ g ∈ J, ∀ z : PadicAlgCl p, z ∈ S ↔ g z ∈ S) {z : PadicAlgCl p} (hz : z ∈ S) :
    axRadius ε (k + 1) ≤ ‖x - z‖ := by
  -- Take the set `T` of points of `S` as far from `x` as `z`: the roots of
  -- `f = ∑ t ∈ T, (X - t) ^ 2 ^ k` form a `J`-stable set of at most `2 ^ k` points.
  classical
  let T : Finset (PadicAlgCl p) := S.toFinset.filter (‖x - coe' ·‖ = ‖x - z‖)
  let f : (PadicAlgCl p)[X] := ∑ t ∈ T, (X + C (-t)) ^ 2 ^ k
  have hT : T.Nonempty := ⟨z, by simp [T, hz]⟩
  -- `f` has degree `2 ^ k` and leading coefficient `#T` (`-map_neg` keeps the factors in the form
  -- `X + C a` of `coeff_X_add_C_pow`)
  have coeff_f : f.coeff (2 ^ k) = (#T : ℚ_[p]) := by simp [f, coeff_X_add_C_pow, -map_neg]
  have deg_f_le : f.natDegree ≤ 2 ^ k := by simp [f, -map_neg, natDegree_sum_le_of_forall_le]
  have deg_f : f.natDegree = 2 ^ k :=
    natDegree_eq_of_le_of_coeff_ne_zero deg_f_le (by simp [coeff_f, hT.ne_empty])
  -- `J` fixes `x` and acts by isometries, so it permutes `T`, hence the roots of `f`
  have T_stable (g : Gp p) (hg : g ∈ J) (t : PadicAlgCl p) : t ∈ T ↔ g t ∈ T := by
    have h_norm : ‖x - (g t : ℂ_[p])‖ = ‖x - (t : ℂ_[p])‖ := by
      rw [← norm_smul_Cp g (x - t), smul_sub, hx g hg, smul_coe_Cp]
    simp only [T, Finset.mem_filter, Multiset.mem_toFinset, ← hS g hg t, h_norm]
  have eval_f (g : Gp p) (hg : g ∈ J) (w : PadicAlgCl p) : f.eval (g w) = g (f.eval w) := by
    simp only [f, eval_finsetSum, map_sum]
    exact (sum_bijective _ g.bijective (T_stable g hg) (by simp)).symm
  have card_roots : #f.roots.toFinset ≤ 2 ^ k := by grw [toFinset_card_le, card_roots', deg_f]
  have roots_stable : ∀ g ∈ J, ∀ w : PadicAlgCl p, w ∈ f.roots ↔ g w ∈ f.roots := by
    simp +contextual [eval_f]
  have roots_far : ∀ w ∈ f.roots, axRadius ε k ≤ ‖x - w‖ := ih f.roots card_roots roots_stable
  -- the leading coefficient `#T` of `f` is a positive integer that is at most `2 ^ (k + 1)`
  have norm_lead : (2 ^ (k + 1))⁻¹ ≤ ‖algebraMap _ ℂ_[p] f.leadingCoeff‖ := by
    have card_T : #T ≤ 2 ^ (k + 1) := (card_filter_le _ _).trans card_S
    -- the norm of `ℂ_p` extends the norm of `ℚ_p`; `-map_natCast` keeps `#T` in `ℚ_p`
    have h_norm_lead : ‖algebraMap _ ℂ_[p] f.leadingCoeff‖ = ‖(#T : ℚ_[p])‖ := by
      simp [leadingCoeff, deg_f, coeff_f, -map_natCast]
    rw [h_norm_lead]
    exact_mod_cast inv_le_norm_natCast_padic hT.card_pos card_T
  -- every term `(x - t) ^ 2 ^ k` of `f(x)` has norm `‖x - z‖ ^ 2 ^ k`, and the norm is ultrametric
  have norm_aeval_le : ‖aeval x f‖ ≤ ‖x - z‖ ^ 2 ^ k := by
    have h_aeval : aeval x f = ∑ t ∈ T, (x - (t : ℂ_[p])) ^ 2 ^ k := by
      simp [f, ← coe_eq, ← sub_eq_add_neg]
    rw [h_aeval]
    exact norm_sum_le_of_forall_le_of_nonneg (by positivity) (by simp +contextual [T])
  -- Compare `2 ^ k`-th powers: `‖f(x)‖` is large as `x` is far from the roots of `f`.
  refine le_of_pow_le_pow_left₀ k.two_pow_pos.ne' (norm_nonneg _) ?_
  calc axRadius ε (k + 1) ^ 2 ^ k
    _ = (2 ^ (k + 1))⁻¹ * axRadius ε k ^ f.natDegree := by rw [axRadius_succ_pow, deg_f]
    _ ≤ ‖algebraMap _ ℂ_[p] f.leadingCoeff‖ * axRadius ε k ^ f.natDegree :=
      mul_le_mul_of_nonneg_right norm_lead (pow_nonneg (axRadius_nonneg hε k) _)
    _ ≤ ‖aeval x f‖ := pow_le_norm_aeval f x (axRadius_nonneg hε k) roots_far
    _ ≤ ‖x - z‖ ^ 2 ^ k := norm_aeval_le

/-- The claim in the proof of Ax's theorem. Let `x ∈ ℂ_p` be fixed by a subgroup `J` of `G_p`, let
`ε > 0`, and let every point of `ℚ̄_p` fixed by `J` be at distance at least `ε` from `x`. Then every
point of a `J`-stable multiset `S` of points of `ℚ̄_p` with at most `2 ^ k` distinct elements is at
distance at least `axRadius ε k` from `x`. -/
lemma axRadius_le_norm_sub_of_mem [DecidableEq (PadicAlgCl p)] {J : Subgroup (Gp p)}
    {x : ℂ_[p]} (hx : ∀ g ∈ J, g • x = x) {ε : ℝ} (hε : 0 < ε)
    (h_far : ∀ y : PadicAlgCl p, (∀ g ∈ J, g y = y) → ε ≤ ‖x - y‖) (k : ℕ)
    (S : Multiset (PadicAlgCl p)) (card_S : #S.toFinset ≤ 2 ^ k)
    (hS : ∀ g ∈ J, ∀ z : PadicAlgCl p, z ∈ S ↔ g z ∈ S) (z : PadicAlgCl p) (hz : z ∈ S) :
    axRadius ε k ≤ ‖x - z‖ := by
  induction k generalizing S z with
  | zero =>
    -- `S` has at most one point, so its point `z` is fixed by `J`
    have hz_fixed (g : Gp p) (hg : g ∈ J) : g z = z :=
      Finset.card_le_one.mp card_S (g z) (by simpa using (hS g hg z).mp hz) z (by simpa using hz)
    rw [axRadius_zero]
    exact h_far z hz_fixed
  | succ k ih => exact axRadius_succ_le_norm_sub_of_mem hx hε ih card_S hS hz

/-- Ax's theorem (a known result), the nontrivial inclusion of the Ax–Sen–Tate theorem: let `J` be
a subgroup of `G_p`. Every `x ∈ ℂ_p` fixed by `J` lies in the closure of the image, under the
inclusion `coe'` of `ℚ̄_p` into its completion `ℂ_p`, of the fixed field of `J` in `ℚ̄_p`. -/
lemma ax_mem_closure_fixedField (J : Subgroup (Gp p)) {x : ℂ_[p]} (hx : ∀ g ∈ J, g • x = x) :
    x ∈ closure (coe' '' fixedField J) := by
  classical
  -- Suppose that every point fixed by `J` is at distance at least `ε` from `x`. Take `z ∈ ℚ̄_p` at
  -- distance less than `ε / 16` from `x`. Its conjugates form a finite `J`-stable set, so by the
  -- claim `axRadius_le_norm_sub_of_mem` they are all at distance at least `ε / 16` from `x`.
  refine SeminormedAddCommGroup.mem_closure_iff.mpr fun ε hε ↦ by_contra fun h_not ↦ ?_
  have far (y : PadicAlgCl p) (hy : ∀ g ∈ J, g y = y) : ε ≤ ‖x - y‖ :=
    not_lt.mp fun h_lt ↦ h_not ⟨y, ⟨y, (mem_fixedField_iff J y).mpr hy, rfl⟩, h_lt⟩
  obtain ⟨z, hz⟩ : ∃ z : PadicAlgCl p, ‖x - z‖ < ε / 16 := by
    simpa [dist_eq_norm] using denseRange_coe.exists_dist_lt x (ε := ε / 16) (by positivity)
  -- the conjugates of `z` are the roots of its minimal polynomial over `ℚ_p`
  let conj : Multiset (PadicAlgCl p) := (minpoly ℚ_[p] z).aroots (PadicAlgCl p)
  have conj_stable : ∀ g ∈ J, ∀ w : PadicAlgCl p, w ∈ conj ↔ g w ∈ conj := by
    simp [conj, aeval_algEquiv]
  have hz_conj : z ∈ conj := by simp [conj, minpoly.ne_zero_iff, IsGalois.integral]
  have conj_far : axRadius ε (Nat.log2 #conj.toFinset + 1) ≤ ‖x - z‖ :=
    axRadius_le_norm_sub_of_mem hx hε far _ conj lt_log2_self.le conj_stable z hz_conj
  exact hz.not_ge ((div_le_axRadius hε _).trans conj_far)

/-- If `x ∈ ℂ_p` is fixed by every `g` in some neighbourhood of the identity of `G_p`, then `x` is
the image `coe' y` of an element `y` of `ℚ̄_p` under the inclusion of `ℚ̄_p` into `ℂ_p`. -/
lemma exists_algebraic_of_fixed_near_one {x : ℂ_[p]} (hx : ∀ᶠ g : Gp p in nhds 1, g • x = x) :
    ∃ y : PadicAlgCl p, x = coe' y := by
  -- `x` is fixed by the subgroup of a finite extension `E`, so it lies in the closure of `E`, and
  -- the finite-dimensional space `E` is closed.
  obtain ⟨E, h_findim, hE⟩ : ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p),
      FiniteDimensional ℚ_[p] E ∧ (E.fixingSubgroup : Set (Gp p)) ⊆ {g : Gp p | g • x = x} :=
    (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) {g : Gp p | g • x = x}).mp hx
  have h_closure : x ∈ closure (coe' '' (E : Set (PadicAlgCl p))) := by
    simpa only [fixedField_fixingSubgroup] using ax_mem_closure_fixedField E.fixingSubgroup hE
  obtain ⟨y, -, hy⟩ : ∃ y ∈ E.toSubmodule, (toComplL y : ℂ_[p]) = x :=
    (E.toSubmodule.map toComplL.toLinearMap).closed_of_finiteDimensional.closure_subset h_closure
  exact ⟨y, hy.symm⟩

end New.Period

end AxTheorem

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.Ainf
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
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

variable {A R N S : Type*} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R]
  [CharP R p] [CommRing S] {M : Type*} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

/-! ### Frobenius, the Galois action and the ℤ_p-algebra structures -/

/-- For n ∈ ℕ and x in O^♭, the untilt (x^{1/p^n})^♯ in O_C of the p^n-th root of x. -/
def OFlat.untiltRoot : OC := untilt ((frobeniusEquiv (PreTilt OC p) p).symm^[n] x)

attribute [local simp] _root_.GRHReadable.New.Period.FrobGal.smul_def
/-- Modulo p, the untilt of the p^n-th root of x is the n-th coordinate of x. -/
lemma OFlat.mk_untiltRoot : ↑(untiltRoot n x) = x.coeff n := by simp [untiltRoot]

open _root_.algebraMap

end Ainf

/-!
## The kernel of θ on A_inf and divisibility by ξ, μ and τ

The method is successive approximation: a claim is checked modulo `p`, on the constant coefficient
in the valuation ring `O^♭`, and then lifted.
-/

section ThetaKernel

open _root_.WittVector _root_.IsLocalRing _root_.MulSemiringAction _root_.GRHReadable.New.Variety _root_.ZMod _root_.Set

variable {p : ℕ} [ThePrime p]

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

/-! ### Witt vectors over a perfect ring: lifting from the reduction modulo `p` -/

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period.Witt _root_.Function _root_.RingHom _root_.PadicComplex _root_.Pi _root_.GRHReadable.New.Period.OFlat _root_.NeZero _root_.Fact _root_.SModEq _root_.IsUltrametricDist

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

/-! ### The actions of Frobenius and Galois, units, and generators of the kernel of `θ` -/

/-- The untilt of `φ ^ n g t` is `(g t^♯) ^ p ^ n`. -/
lemma untilt_ofAdd_smul (n : ℕ) (g : Gp p) (t : OFlat) :
    ((Multiplicative.ofAdd n, g) • t).untilt = (g • t.untilt) ^ p ^ n := by
  -- `(n, g)` acts on `O^♭` by the map that `g` induces on the tilt, then by `x ↦ x ^ p ^ n`
  show (tiltMap (toRingHom (Gp p) OC g) t ^ p ^ n).untilt = _
  rw [map_pow, untilt_tiltMap, toRingHom_apply]

lemma untilt_frobGal_smul : (m • t).untilt = (m.2 • t.untilt) ^ p ^ m.1.toAdd := by
  simpa using untilt_ofAdd_smul m.1.toAdd m.2 t

variable {c a δ y : Ainf}

open _root_.GRHReadable.New.Period.Ainf _root_.Multiplicative

/-- Let `a ∈ A_inf` divide each of its conjugates `g' • a` under the Galois group `G_p`. Then
for every `g ∈ G_p` the conjugate `g • a` is associated to `a`. -/
lemma associated_smul_of_dvd (h : ∀ g : Gp p, a ∣ g • a) : Associated (g • a) a := by
  -- apply `g` to `a ∣ g⁻¹ • a`
  have h_inv : g • a ∣ g • (g⁻¹ • a) := map_dvd (toRingHom (Gp p) Ainf g) (h g⁻¹)
  rw [smul_inv_smul] at h_inv
  exact associated_of_dvd_dvd h_inv (h g)

/-! ### The elements `ξ`, `μ`, `τ` under `φ`, `θ` and reduction, and the kernel of `θ` -/

/-- `θ (φ ^ j ξ) = p` for all `j ≥ 1`. -/
lemma theta_iterate_frobEnd_xi (j : ℕ) : theta (frobEnd^[j + 1] xi) = p := by
  -- `φ ^ (j + 1) ξ = ∑_{i < p} [ε ^ p ^ j] ^ i`, and `θ [ε ^ p ^ j] = 1`, so the sum goes to `p`
  have h_iter :
      frobEnd^[j + 1] xi = ∑ i ∈ Finset.range p, teichmuller p (epsTilt ^ p ^ j) ^ i := by
    rw [xi, ← RingHom.coe_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    -- `φ ^ (j + 1) [ε^{1/p}] = [(ε^{1/p}) ^ p ^ (j + 1)] = [ε ^ p ^ j]`
    rw [map_pow, RingHom.coe_pow, iterate_frobEnd_teichmuller, epsTilt, ← pow_mul, ← pow_succ']
  simp [h_iter]

/-! ### Adic separation of `O^♭` and divisibility by `μ` and `τ` -/

/-! ### Primes and adic completeness of `A_inf` -/

end ThetaKernel

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.AppellHumbertData
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta functions on complex tori: Appell–Humbert data and factors of automorphy

This file defines theta functions on a finite-dimensional complex vector space `V` for a subgroup
`L` and a form `B`. The form has type `ThetaTori.LatticeForm L`, which is `RealComplexForm V`
tagged with `L` and imposes no condition. `B` is real linear in the first argument and complex
linear in the second, and is not assumed hermitian. The file also defines the Riemann form
`E = New.RealComplexForm.riemannForm B`, Appell–Humbert data, twisted translations and the dual
lattice, and proves their first properties. Under the assumption that `L` is a full lattice, it
treats factors of automorphy, positive Riemann forms and theta functions without zeros. Below,
`𝐞 t` is `exp (2πi t)` (`New.coe_fourierChar_eq_exp`).

## Main definitions and results

* `New.RealComplexForm.thetaSpace`: the entire `f` with
  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`. Products and powers of theta
  functions are theta functions (`New.thetaSpace.mul`, `New.thetaSpace.pow`).
* `New.IsAppellHumbert`: Appell–Humbert data; then `riemannForm B` is integral on `L`
  (`New.IsAppellHumbert.le_dualLattice`).
* `New.RealComplexForm.thetaShift`: translation by `a` twisted by `exp (-(B a z + B a a / 2))`. Two
  of these commute, for Appell–Humbert data, up to `𝐞 (E u v)`
  (`New.IsAppellHumbert.thetaShift_comm`). Those by vectors of the dual lattice
  `New.RealComplexForm.dualLattice` preserve, for such data, the theta functions
  (`New.IsAppellHumbert.thetaShift_mem_of_mem_dualLattice`).

## Relation to the literature

Known; see `Lib.Shimura.ComplexTheta.DimensionFormula` for sources.
-/

noncomputable section

/-!
## Theta functions, Riemann forms and Appell–Humbert data

The definitions (theta functions, the Riemann form, Appell–Humbert data, twisted translations and
the dual lattice) and their first properties.
-/

section ThetaSpace

namespace New

open _root_.Complex _root_.LinearMap _root_.Submodule _root_.FourierTransform
open scoped _root_.Real

variable {V V' : Type*} [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V}
  (φ : V' →L[ℂ] V) (B : RealComplexForm V) (χ : V → ℂ) (u v : V)

/-! ### Definitions -/

export RealComplexForm (pullForm pullForm_apply_apply riemannForm thetaShift thetaShift_apply
  thetaSpace)

variable {B} {B' : RealComplexForm V} {f g : V → ℂ} (n : ℕ)

variable {B B' : ThetaTori.LatticeForm L} {χ} {χ' : V → ℂ} {l : V} {m : ℕ}
  {a : V} [hB : IsAppellHumbert B χ]

include hB

/-! ### Consequences of the Appell–Humbert conditions -/

attribute [local simp] _root_.GRHReadable.New.differentiable_thetaShift
/-- The sum of the forms and the product of the multipliers of two Appell–Humbert data are again
Appell–Humbert data. -/
lemma IsAppellHumbert.add (hB' : IsAppellHumbert B' χ') : IsAppellHumbert (B + B') (χ * χ') where
  re_symm u v := by simp [hB.re_symm u v, hB'.re_symm u v]
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl, hB'.norm_eq_one l hl]
  semicharacter l hl m hm := by
    simp [hB.semicharacter l hl m hm, hB'.semicharacter l hl m hm, mul_add, exp_add]
    ring

/-- If `(B, χ)` are Appell–Humbert data, then so are `(-B, χ⁻¹)`. -/
lemma IsAppellHumbert.neg : IsAppellHumbert (-B) χ⁻¹ where
  re_symm u v := by simp [hB.re_symm u v]
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl]
  semicharacter l hl m hm := by simp [hB.semicharacter l hl m hm, exp_neg, mul_comm]

/-- For Appell–Humbert data, if n • a and m • b lie in L, then exp(πi E(a, b)) is a root of unity
of order dividing 2nm. -/
lemma IsAppellHumbert.exp_riemannForm_pow_eq_one {n m : ℕ} {b : V} (hna : n • a ∈ L)
    (hmb : m • b ∈ L) :
    exp (π * I * B.riemannForm a b) ^ (2 * n * m) = 1 := by
  -- `n * m * E(a, b) = E(n • a, m • b)` is an integer, `E` the Riemann form.
  obtain ⟨k, hk⟩ : ∃ k : ℤ, B.riemannForm (n • a) (m • b) = k := hB.le_dualLattice hna (m • b) hmb
  have h_int : (n : ℂ) * m * B.riemannForm a b = k := by
    rw [← ofReal_intCast, ← hk]
    simp [mul_assoc]
  rw [← exp_nat_mul, exp_eq_one_iff]
  refine ⟨k, ?_⟩
  push_cast
  linear_combination (2 * π * I) * h_int

/-! ### Translates, products and powers of a theta function -/

end New

end ThetaSpace

/-!
## Factors of automorphy, positive Riemann forms and theta functions without zeros

`L` is a full lattice in a finite-dimensional complex space `V`, and the form `B` is real-linear in
the first variable and complex-linear in the second.

* `New.exists_factor_of_automorphy`: if `f` has no zero and each quotient `w ↦ f (l + w) / f w` has
  constant logarithmic derivative, then for some `B` with symmetric real part
  `f (z + l) = f z * exp (B l z) * f l / f 0`.
* `New.IsPosRiemann.isDualFamily`: for a positive Riemann form `E` the characters
  `x ↦ exp (2πi E(x, a))`, `a` in the dual lattice, separate the points of `V ⧸ L`.
* `New.IsAppellHumbert.eq_exp_of_ne_zero`: a theta function without zeros is
  `f 0 * exp (B z z / 2)`.
-/

namespace New

open _root_.FourierTransform _root_.Complex _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.QuotientAddGroup _root_.Fintype _root_.Quotient _root_.Module.Quotient _root_.QuotientAddGroup.Quotient _root_.LinearMap.BilinForm _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

/-! ### Positive Riemann forms and the dual lattice -/

include hB hf

omit hp

/-! ### Theta functions on complex lines -/

/-- Let (B, χ) be Appell–Humbert data (instance `hB`) and f a theta function of that type
(hypothesis `hf`). Then the values ‖thetaShift u f 0‖ = |exp(−B(u, u)/2)·f(u)|, for u in V, form a
compact set. -/
lemma IsAppellHumbert.isCompact_range_norm_thetaShift :
    IsCompact (Set.range fun u : V ↦ ‖B.thetaShift u f 0‖) := by
  have hf_cont : Continuous f := (differentiable_of_mem_thetaSpace hf).continuous
  refine isCompact_range_of_periodic L _ ?_ fun u l hl ↦ ?_
  · simp only [thetaShift_apply_apply]
    fun_prop
  · -- A shift by a lattice vector multiplies `B.thetaShift u f` by a factor of absolute value one.
    have h_factor : ‖exp (-((Real.pi : ℂ) * I * B.riemannForm u l)) * χ l‖ = 1 := by
      simp [norm_exp, hB.norm_eq_one l hl]
    rw [thetaShift_add_eq_smul_of_mem hf u hl, Pi.smul_apply, smul_eq_mul, norm_mul, h_factor,
      one_mul]

/-- Let f be a theta function (hypothesis `hf`) for Appell–Humbert data (B, χ) (instance `hB`) on
the full lattice L in V. If the Riemann form E of B satisfies E(u, iu) ≤ 0, then
f(tu) = exp(t²B(u, u)/2)·f(0) for every complex t. -/
lemma IsAppellHumbert.apply_smul_of_nonpos (u : V) (h_nonpos : B.riemannForm u (I • u) ≤ 0)
    (t : ℂ) :
    f (t • u) = exp (t * t * B u u / 2) * f 0 := by
  -- Liouville's theorem for the entire function `g` on the line through `u`.
  let g (s : ℂ) : ℂ := exp (-(s * s * B u u / 2)) * f (s • u)
  have g_diff : Differentiable ℂ g := by
    have f_diff := differentiable_of_mem_thetaSpace hf
    fun_prop
  -- For `s = x + y I` the left side minus the right side is
  -- `2 π y ^ 2 * B.riemannForm u (I • u) ≤ 0`.
  have re_le (s : ℂ) : (B (s • u) (s • u)).re ≤ (s * s * B u u).re := by
    obtain ⟨x, y⟩ := s
    have h_im : (B u u).re ≤ (B (I • u) u).im := by
      simpa [mul_smul, hB.re_symm, riemannForm, fieldLe] using h_nonpos
    have h_expand :
        ((⟨x, y⟩ : ℂ) * ⟨x, y⟩ * B u u).re - (B ((⟨x, y⟩ : ℂ) • u) ((⟨x, y⟩ : ℂ) • u)).re =
          y ^ 2 * ((B (I • u) u).im - (B u u).re) := by
      simp [mul_smul, hB.re_symm, mk_eq_add_mul_I, add_smul, mul_add]
      ring
    linarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h_im)]
  -- Hence `g` is bounded by the normalised absolute value of `f`, which is bounded on `V`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C ∈ upperBounds (Set.range fun v : V ↦ ‖B.thetaShift v f 0‖) :=
    (isCompact_range_norm_thetaShift hf).bddAbove
  have g_le (s : ℂ) : ‖g s‖ ≤ C :=
    calc
      ‖g s‖ = Real.exp (-((s * s * B u u).re / 2)) * ‖f (s • u)‖ := by simp [g, norm_exp]
      _ ≤ Real.exp (-((B (s • u) (s • u)).re / 2)) * ‖f (s • u)‖ := by grw [re_le s]
      _ = ‖B.thetaShift (s • u) f 0‖ := by simp [thetaShift, norm_exp]
      _ ≤ C := hC ⟨s • u, rfl⟩
  have g_const : g t = g 0 := g_diff.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, Set.forall_mem_range.mpr g_le⟩) t 0
  simpa [g, field, exp_neg] using g_const

/-- If a theta function f (hypothesis `hf`) for Appell–Humbert data (B, χ) (instance `hB`) has no
zero on V, then the Riemann form of B vanishes identically, χ is 1 on L, and
f(z) = f(0)·exp(B(z, z)/2) for all z. -/
lemma IsAppellHumbert.eq_exp_of_ne_zero (hf_ne : ∀ z : V, f z ≠ 0) :
    B.riemannForm = 0 ∧ (∀ l ∈ L, χ l = 1) ∧ ∀ z : V, f z = exp (B z z / 2) * f 0 := by
  -- On each complex line, `apply_smul_of_nonpos` applies to `f` or, if
  -- `B.riemannForm z (I • z) ≥ 0`, to `f⁻¹`.
  have hf_auto : ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * exp (B l z + B l l / 2) * f z := hf.2
  have on_line (z : V) (t : ℂ) : f (t • z) = (t * t * B z z / 2).exp * f 0 := by
    rcases le_total (B.riemannForm z (I • z)) 0 with hle | hge
    · exact apply_smul_of_nonpos hf z hle t
    · -- `f⁻¹` is a theta function of type `(-B, χ⁻¹)`, and its Riemann form is `≤ 0` on `z`.
      have h_inv_auto : ∀ l ∈ L, ∀ w : V,
          f⁻¹ (w + l) = χ⁻¹ l * exp ((-B) l w + (-B) l l / 2) * f⁻¹ w := by
        simp_all [exp_add, exp_neg, field, neg_div]
      have inv_mem : f⁻¹ ∈ (-B).thetaSpace χ⁻¹ := ⟨hf.1.inv hf_ne, h_inv_auto⟩
      simpa [exp_neg, field, hf_ne, neg_div] using
        (hB.neg.apply_smul_of_nonpos inv_mem z (by simpa using hge) t).symm
  -- Compare the two formulas for `‖f (I • z)‖`, from the points `(I • z, 1)` and `(z, I)`.
  have re_eq (z : V) : (B z z).re = (B (I • z) z).im := by
    have h_norm : ‖f ((1 : ℂ) • I • z)‖ = ‖(1 * 1 * B (I • z) (I • z) / 2).exp * f 0‖ := by
      rw [on_line (I • z) 1]
    simpa [on_line, hf_ne, norm_exp] using h_norm
  refine ⟨LinearMap.ext₂ fun u v ↦ ?_, fun l hl ↦ ?_, fun z ↦ by simpa using on_line z 1⟩
  · -- Polarise: `re_eq` at `u + I • v` leaves `(B u v).im = (B v u).im`.
    have polar : (B (u + I • v) (u + I • v)).re = (B (I • (u + I • v)) (u + I • v)).im :=
      re_eq (u + I • v)
    have h_im : (B u v).im = (B v u).im := by
      simp [smul_smul, re_eq, hB.re_symm] at polar
      linarith
    simp [riemannForm_def, h_im]
  · have at_l : f l = (B l l / 2).exp * f 0 := by simpa using on_line l 1
    simpa [hf_ne, at_l] using hf_auto l hl 0

end New

end
end GRHReadable
end


