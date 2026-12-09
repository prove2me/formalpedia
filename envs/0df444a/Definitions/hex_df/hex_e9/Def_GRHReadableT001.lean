-- Prove2me | Definitions.hex_df.hex_e9.Def_GRHReadableT001
-- name    : GRHReadableT001
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:13:40.492467+00:00
-- url     : https://prove2.me/theorems/dfe97ebe-2b2e-5d3a-8ee2-56cc8856dfa7
-- title:
--   Definitions bundle GRHReadableT001 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 292 declarations of that development: 85 definitions, 9 inductive types or structures, 36 instances, 160 theorems and 2 other declarations. The definitions and types are `GRHReadable.DirichletLNonvanishingRightOfHalf`, `GRHReadable.HasUniqueDiv`, `GRHReadable.Matrix.IsAccretive`, `GRHReadable.New.BasisTableau`, `GRHReadable.New.BesselIndex.level`, `GRHReadable.New.DiscreteUnits`, `GRHReadable.New.Exchange.IsPrimitiveMulChar`, `GRHReadable.New.FinComplexSpace`, `GRHReadable.New.FitsRanks`, `GRHReadable.New.Floors.hyperbolicGram`, `GRHReadable.New.Fock.normalizedVolume`, `GRHReadable.New.GL.ColouredTableau`, `GRHReadable.New.GL.HasLeadingTerm`, `GRHReadable.New.GL.IsStdMinorFamily`, `GRHReadable.New.GL.alternant`, `GRHReadable.New.GL.columnOrder`, `GRHReadable.New.GL.columnWeight`, `GRHReadable.New.GL.evalMatrix`, `GRHReadable.New.GL.genericMatrixAt`, `GRHReadable.New.GL.interlacing`, `GRHReadable.New.GL.minorProduct`, `GRHReadable.New.GL.rowEquivFin`, `GRHReadable.New.GL.rowExpansion`, `GRHReadable.New.HasCutoff`, `GRHReadable.New.HasFundDomain`, `GRHReadable.New.IsAppellHumbert`, `GRHReadable.New.IsAppellHumbert.poincareSeries`, `GRHReadable.New.IsAppellHumbert.poincareTerm`, `GRHReadable.New.IsAppellHumbert.thetaShiftEnd`, `GRHReadable.New.IsContPeriodic`, `GRHReadable.New.IsCovolOneLattice`, `GRHReadable.New.IsCutoff`, `GRHReadable.New.IsDualFamily`, `GRHReadable.New.IsFullRankLattice`, `GRHReadable.New.IsHermitianInvolution`, `GRHReadable.New.IsPosRiemann`, `GRHReadable.New.IsTableauBasis`, `GRHReadable.New.MatrixPoly`, `GRHReadable.New.PrincipalCompletion`, `GRHReadable.New.QuadField` and 54 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.QuotientMeasure.Basic`, `Lib.Base`, `Lib.ClassField.Places.GaloisDefs`, `Lib.GLn.SchurModule.Basic`, `Lib.GLn.SchurModule.MinorBasis`, `Lib.GLn.SchurModule.SchurMatrix`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.FiniteFourier`, `Lib.General.Analysis.FourierTransforms`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.BesselGroups`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.LinearAlgebra.HermitianMatrices`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Measure.IntegralOperators`, `Lib.General.NumberTheory.EmbeddingsAndDifferent`, `Lib.General.NumberTheory.FrobeniusOrbits`, `Lib.General.NumberTheory.ImaginaryQuadraticField`, `Lib.General.Topology`, `Lib.PortCompat`, `Lib.PortCompatTensor`, `Lib.PortShims`, `Lib.Shimura.AbelianScheme.Basic`, `Lib.Shimura.ComplexTheta.AppellHumbertData`, `Lib.Weil.DualPair.Kronecker`, `Statements`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT005`, `GRHReadableT006`, `GRHReadableT007`, `GRHReadableT009`, `GRHReadableT010`, `GRHReadableT011`, `GRHReadableT012` and `GRHReadableT194`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib

section
-- module Solutions.GRHReadable.Lib.PortCompat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-! # Port compatibility, part 2 (Lean v4.33.1 / Mathlib 0df444a360ea)

Names that the port's source (Mathlib 56a00585) uses and the site's older Mathlib lacks, stated
here in terms of the older equivalents. Imported only by the files that need them. -/

/-- Newer Mathlib's name for `IsAddTorsionFree` (same single field `nsmul_right_injective`). -/
abbrev HasUniqueDiv (M : Type*) [AddMonoid M] := IsAddTorsionFree M

alias HasUniqueDiv.of_isTorsionFree := IsAddTorsionFree.of_isTorsionFree

open _root_.Finset in
alias Finset.prod_le_prod₀ := Finset.prod_le_prod

open _root_.MonoidHom in
alias MonoidHom.tendsto_coe_cofinite_of_isDiscrete := MonoidHom.tendsto_coe_cofinite_of_discrete

open _root_.PowerSeries in
alias PowerSeries.order_zero_of_isUnit := PowerSeries.order_zero_of_unit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PortCompatTensor
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
Port shim: newer Mathlib's `TensorProduct.inductionOn` (induction without a zero case),
absent from the site Mathlib, where only `TensorProduct.induction_on` (with a zero case) exists.
Kept in its own module so that adding it does not rebuild everything importing `Lib.PortCompat`.
-/

namespace TensorProduct
open _root_.TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N]

@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive <| x ⊗ₜ[R] y)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add

end TensorProduct
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PortShims
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-! # Port compatibility shims (Lean v4.33.1 / Mathlib 0df444a360ea)

Names the readable edition (written for Mathlib 56a00585) uses and the older Mathlib lacks, proved
from their older equivalents. Every module imports this file through `Lib.Speed`. -/

theorem ite_eq_left {α : Sort*} {p : Prop} {_ : Decidable p} {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} {_ : Decidable p} {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

theorem dite_eq_left {α : Sort*} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : p) :
    dite p a b = a h := dif_pos h
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Base
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The adjoint of a matrix for the Hermitian dot product

The other files of `Lib` and `New`, except `Lib.Speed`, import this file, directly or not, and
with it the speed settings of `Lib.Speed`.
-/

variable {A : Type*} [Semiring A]

open _root_.Matrix in
/-- `Bᴴ` is the adjoint of `B` for the standard Hermitian form. -/
lemma star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n] [StarRing A] (B : Matrix m n A)
    (x : n → A) (y : m → A) :
    star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Bᴴ *ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.Basic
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

open _root_.NumberField _root_.Ideal _root_.NumberField.Ideal _root_.IsDedekindDomain _root_.Ideal.IsDedekindDomain _root_.Filter _root_.Valued _root_.NumberField.IsCMField _root_.RestrictedProduct _root_.Set _root_.NumberField.Set _root_.IsLocalRing _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.WithZeroTopology _root_.WithZero _root_.IsDedekindDomain.HeightOneSpectrum.adicCompletion _root_.UniformSpace.Completion
open scoped _root_.Classical

namespace New

variable (E : Type*) [Field E]

variable [NumberField E]

instance instDecidableEqInfinitePlace_solutions : DecidableEq (InfinitePlace E) := Classical.decEq _

/-! ### Valuations on the completions -/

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.IdempotentKernel
attribute [-instance] _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fubini and convolution lemmas; idempotent kernels

General lemmas of measure and integration, and the notion of an idempotent kernel on a group.

* `New.IsBoundedMeasurable`: a strongly measurable function whose norm is bounded by a constant.
* `MeasureTheory.MeasurePreserving.integral_integral_comp`: Fubini's theorem along a
  measure-preserving map from a product; `MeasureTheory.MeasurePreserving.fubini` adds the
  integrability on the product.
* `New.integrable_integral_skew_product`, `New.integral_integral_skew_product`: Fubini's theorem
  after a substitution that preserves the measure on the space where it acts;
  `New.integral_skew_product` is the conjunction of the two.
* `New.integral_smul_integral_swap`, `New.integral_smul_integral_eq_integral_conv_smul`: the
  integral `∫ x, k x • ∫ g, α g • F (j x * g)`, for `g` in a group, in the opposite order and as a
  pairing with a convolution; `New.integral_conv` is the conjunction of the two.
* `New.IsIdempotentKernel`: a continuous integrable function `e` on a group with
  `e g⁻¹ = conj (e g)`, `e 1 ≠ 0` and `∫ e z * e ((z * x)⁻¹ * y) dz = e x⁻¹ / e 1 * e y`; in
  particular `e * e = e` (`New.IsIdempotentKernel.convolution_self`).

## Relation to the literature

The results of this file are standard. The lemmas on iterated integrals and on convolution on a
group are forms of Fubini's theorem, and `New.sq_lintegral_le` is the Cauchy–Schwarz inequality for
lower integrals, deduced from Hölder's inequality.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.ComplexConjugate

namespace New

variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [NormedAddCommGroup X] {F : Z → X}

variable [SFinite μ] [SFinite ν]

/-- Fubini's theorem along a map `T` carrying `ν × μ` (both s-finite) to `ρ`: for a `ρ`-integrable
`f`, one has `∫∫ f (T (k, g)) dμ(g) dν(k) = ∫ f dρ`. -/
lemma _root_.GRHReadable.MeasureTheory.MeasurePreserving.integral_integral_comp {Y : Type*}
    [MeasurableSpace Y] [NormedSpace ℝ X] {ρ : Measure Y} {T : W × Z → Y} {f : Y → X}
    (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = ∫ y : Y, f y ∂ρ :=
  calc ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = ∫ z : W × Z, f (T z) ∂(ν.prod μ) :=
        (integral_prod (f ∘ T) (hT.integrable_comp_of_integrable hf)).symm
    _ = ∫ y : Y, f y ∂ρ := hT.hasLaw.integral_comp hf.aestronglyMeasurable

/-- Fubini's theorem along a map `T` carrying `ν × μ` (both s-finite) to `ρ`: for a `ρ`-integrable
`f`, the function `f ∘ T` is integrable and `∫∫ f (T (k, g)) dμ(g) dν(k) = ∫ f dρ`. -/
lemma _root_.GRHReadable.MeasureTheory.MeasurePreserving.fubini {Y : Type*} [MeasurableSpace Y]
    [NormedSpace ℝ X] {ρ : Measure Y} {T : W × Z → Y} {f : Y → X}
    (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    Integrable (f ∘ T) (ν.prod μ) ∧
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = integral ρ f :=
  ⟨hT.integrable_comp_of_integrable hf, hT.integral_integral_comp hf⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.QuotientMeasure.Basic
attribute [-instance] _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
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

section QuotientMeasureDefs

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure

variable {H X G : Type*} [MeasurableSpace H] [MeasurableSpace X] [SMul H X] (ν : Measure H)
  (μ : Measure X) [Group G] (N : Subgroup G)

open _root_.Subgroup in
/-- The subgroup N of G is cocompact: there is a compact C ⊂ G such that every g has a translate
γg in C with γ ∈ N. -/
@[to_additive AddSubgroup.IsCocompact]
abbrev Subgroup.IsCocompact [TopologicalSpace G] : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ γ ∈ N, γ * g ∈ C

open _root_.Subgroup in
/-- The function F on G is left invariant under the subgroup N: F(γg) = F(g) for all γ ∈ N and g
∈ G. -/
@[simp]
abbrev Subgroup.FixesLeft {W : Sort*} (F : G → W) : Prop := ∀ γ ∈ N, ∀ g : G, F (γ * g) = F g

namespace New

/-- The property that β: X → [0, ∞] is measurable and ∫_H β(hx) dν(h) = 1 for every x in X. -/
@[to_additive IsAddCutoff]
def IsCutoff (β : X → ENNReal) : Prop := Measurable β ∧ ∀ x : X, ∫⁻ h : H, β (h • x) ∂ν = 1

/-- A chosen weight for the action of `H`, with measure `ν`, on `X`. It is a cutoff when the action
has one (`New.isCutoff_chosenCutoff`); otherwise it is an unspecified function. -/
@[to_additive chosenAddCutoff]
noncomputable abbrev chosenCutoff : X → ENNReal := Classical.epsilon (IsCutoff ν)

/-- The measure βμ on X for the weight β = `New.chosenCutoff ν`. When a cutoff exists
(`New.HasCutoff`), ν is inversion invariant and μ is H-invariant, both s-finite, integrating an
H-invariant function against it gives the integral over H\X, for every choice of cutoff. -/
@[to_additive addOrbitMeasure]
noncomputable abbrev orbitMeasure : Measure X := μ.withDensity (chosenCutoff ν)

/-- The hypothesis that the action of H, with measure ν, on X admits a cutoff: a measurable
weight with integral one over each orbit. -/
@[to_additive HasAddCutoff]
abbrev HasCutoff (X : Type*) [MeasurableSpace X] [SMul H X] : Prop :=
  Fact (∃ β : X → ENNReal, IsCutoff (X := X) ν β)

/-- If the action of `H`, with measure `ν`, on `X` has a cutoff, the chosen weight is a cutoff. -/
@[to_additive isAddCutoff_chosenAddCutoff]
lemma isCutoff_chosenCutoff [h_cutoff : HasCutoff ν X] :
    IsCutoff ν (chosenCutoff ν : X → ENNReal) :=
  Classical.epsilon_spec h_cutoff.out

/-- If the action has a cutoff, the chosen weight is measurable. -/
@[to_additive measurable_chosenAddCutoff]
lemma measurable_chosenCutoff [HasCutoff ν X] : Measurable (chosenCutoff ν : X → ENNReal) :=
  (isCutoff_chosenCutoff ν).1

/-- If the action has a cutoff, the chosen weight has integral one over each orbit. -/
@[to_additive lintegral_chosenAddCutoff_vadd]
lemma lintegral_chosenCutoff_smul [HasCutoff ν X] (x : X) :
    ∫⁻ h : H, chosenCutoff ν (h • x) ∂ν = 1 :=
  (isCutoff_chosenCutoff ν).2 x

/-- Shortcut: the `MulAction` instance of a subgroup `N` on its ambient group `G`. -/
@[to_additive]
instance (priority := high) mulActionSubgroupSelf : MulAction N G := inferInstance

/-- Shortcut: the `SMul` instance of a subgroup `N` on its ambient group `G`. -/
@[to_additive]
instance (priority := high) smulSubgroupSelf : SMul N G := inferInstance

/-- The measure on G that computes integrals over N\G, when N with counting measure has a cutoff
(for example when N is discrete) and μ is invariant under N. It is μ weighted by a cutoff chosen for
the action of N, with counting measure, on G. By default μ is `volume`. -/
@[to_additive _root_.GRHReadable.AddSubgroup.quotMeasure]
noncomputable abbrev _root_.GRHReadable.Subgroup.quotMeasure [MeasurableSpace G]
    (μ : Measure G := by volume_tac) : Measure G :=
  orbitMeasure (@count N _) μ

end New

end QuotientMeasureDefs

/-!
## Independence of the cutoff and unfolding

* `New.lintegral_orbitMeasure_lintegral`: unfolding for lower integrals,
  `∫_{H\X} ∫_H f(h • x) = ∫_X f`.
-/

section QuotientMeasure

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory

variable {H X W Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [BorelSpace W]
  {F : X → Y} {f : X → W}

namespace New

to_additive_name_hint Quot AddQuot

/-- A measure that unfolds to `μ` computes the quotient measure. Suppose that the action of `H` on
`X` has a cutoff for `ν` (a weight with integral one over each orbit), let `σ` carry `ρ` to `ν`, and
let `(z, l) ↦ σ l • T z` carry `m × ρ` to `μ`, with `T` measurable. Then a measurable `H`-invariant
function `F` has the same distribution under `New.orbitMeasure ν μ` (`μ` weighted by a chosen
cutoff) as `F ∘ T` under `m`. -/
@[to_additive identDistrib_addOrbitMeasure_of_unfold]
lemma identDistrib_orbitMeasure_of_unfold [SMul H X] [MeasurableSMul₂ H X] {ν : Measure H}
    {μ : Measure X} {Z L : Type*} [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L}
    [SFinite ρ] [c : HasCutoff ν X] {σ : L → H} (hσ_pres : MeasurePreserving σ ρ ν) {T : Z → X}
    {m : Measure Z} [SFinite m]
    (h_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 • T p.1) (m.prod ρ) μ) (hF : Measurable F)
    (hT : Measurable T) (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F (F ∘ T) (orbitMeasure ν μ) m := by
  -- Test both laws against a measurable `f`. Unfold `μ` along `(z, l) ↦ σ l • T z`: as `F` is
  -- invariant, the integral over `l` is that of the chosen cutoff `β` over an orbit, which is `1`.
  let β : X → ENNReal := chosenCutoff ν
  have ⟨hβ_meas, hβ_one⟩ : IsCutoff ν β := isCutoff_chosenCutoff ν
  have hσ : Measurable σ := hσ_pres.measurable
  refine ⟨by fun_prop, by fun_prop, ext_of_lintegral _ fun f hf ↦ ?_⟩
  have h_orbit (x : X) : ∫⁻ l, β (σ l • x) ∂ρ = 1 := by
    rw [← hβ_one x, ← hσ_pres.lintegral_comp (by fun_prop)]
  calc
    _ = ∫⁻ x, β x * f (F x) ∂μ := by
      rw [lintegral_map hf hF]
      exact lintegral_withDensity_eq_lintegral_mul _ hβ_meas (by fun_prop)
    _ = ∫⁻ p, β (σ p.2 • T p.1) * f (F (T p.1)) ∂m.prod ρ := by
      simp (disch := fun_prop) [← h_unfold.lintegral_comp, h_inv]
    _ = ∫⁻ z, ∫⁻ l, β (σ l • T z) * f (F (T z)) ∂ρ ∂m := lintegral_prod _ (by fun_prop)
    _ = ∫⁻ z, f (F (T z)) ∂m := by simp (disch := fun_prop) [lintegral_mul_const, h_orbit]
    _ = ∫⁻ y, f y ∂m.map (F ∘ T) := (lintegral_map hf (hF.comp hT)).symm

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] {β : X → ENNReal}

@[to_additive]
instance instMeasurableSMul₂SubtypeMemSubgroup_solutions {S : Subgroup H} : MeasurableSMul₂ S X := ⟨.smul (by fun_prop) measurable_snd⟩

/-! ### Unfolding with a given cutoff -/

/-- Let a group H act measurably on X, ν an s-finite measure on H, μ an s-finite H-invariant
measure on X, β : X → [0,∞] measurable. Then (x,h) ↦ hx pushes (βμ) × ν forward to the measure
with density x ↦ ∫ β(h⁻¹x) dν(h) with respect to μ. -/
@[to_additive]
lemma measurePreserving_smul_prod (hβ : Measurable β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν)
      (μ.withDensity fun x : X ↦ ∫⁻ h : H, β (h • x) ∂ν.inv) := by
  have h_smul : Measurable fun p : X × H ↦ p.2 • p.1 := by fun_prop
  refine ⟨h_smul, ext fun s hs ↦ ?_⟩
  -- Both sides are integrals over `h`; for fixed `h` substitute `x ↦ h • x`, which preserves `μ`.
  have h_slice (h : H) : μ.withDensity β ((h • ·) ⁻¹' s) = ∫⁻ x in s, β (h⁻¹ • x) ∂μ := by
    rw [← (measurePreserving_smul h μ).setLIntegral_comp_preimage hs (by fun_prop)]
    simp (disch := measurability)
  rw [map_apply h_smul hs, prod_apply_symm (h_smul hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ h, ∫⁻ x in s, β (h⁻¹ • x) ∂μ ∂ν := lintegral_congr h_slice
    _ = ∫⁻ x in s, ∫⁻ h, β (h⁻¹ • x) ∂ν ∂μ := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x in s, ∫⁻ h, β (h • x) ∂ν.inv ∂μ := by
      simp (disch := fun_prop) [Measure.inv, lintegral_map]

/-- Unfolding: for an inversion invariant s-finite measure `ν` on `H`, an s-finite invariant measure
`μ` on `X` and a cutoff `β`, the map `(x, h) ↦ h • x` carries `(β μ) × ν` to `μ`. -/
@[to_additive]
lemma IsCutoff.measurePreserving [IsInvInvariant ν] (hβ : IsCutoff ν β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ := by
  -- The density in `measurePreserving_smul_prod` is `1`: `ν` is invariant under inversion and the
  -- integral of `β` over each orbit is `1`.
  have ⟨hβ_meas, hβ_one⟩ := hβ
  simpa [hβ_one] using measurePreserving_smul_prod (ν := ν) (μ := μ) hβ_meas

/-- Independence of the cutoff. Let `ν` be an s-finite, inversion-invariant measure on the group `H`
and `μ` an s-finite, `H`-invariant measure on `X`. If `β` is a cutoff (measurable, with
`∫⁻ h, β (h • x) ∂ν = 1` for every `x`), then every measurable `H`-invariant `F` has the same
distribution under `μ.withDensity β` as under `orbitMeasure ν μ`, which is `μ` weighted by a fixed
chosen cutoff and stands in on `X` for the quotient measure on `H \ X`. -/
lemma identDistrib_orbitMeasure [IsInvInvariant ν] (hβ : IsCutoff ν β) (hF : Measurable F)
    (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F (orbitMeasure ν μ) (μ.withDensity β) :=
  identDistrib_orbitMeasure_of_unfold (c := ⟨β, hβ⟩) (.id ν) hβ.measurePreserving hF measurable_id
    h_inv

/-! ### Unfolding with the chosen cutoff -/

/-- Unfolding for the quotient measure (Weil's formula): let `ν` be an s-finite, inversion-invariant
measure on `H`, and `μ` an s-finite, `H`-invariant measure on `X`. Suppose the action of `H` on `X`
has a cutoff, meaning a measurable weight on `X` whose `ν`-integral over each orbit is one. Then
`(x, h) ↦ h • x` carries `orbitMeasure ν μ × ν` to `μ`. Here `orbitMeasure ν μ` is `μ` weighted by a
chosen cutoff, a measure on `X` standing in for the quotient measure on `H \ X`. -/
@[to_additive measurePreserving_addOrbitMeasure]
lemma measurePreserving_orbitMeasure [IsInvInvariant ν] [c : HasCutoff ν X] :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((orbitMeasure ν μ).prod ν) μ :=
  (isCutoff_chosenCutoff ν).measurePreserving

/-- Unfolding for `lintegral`: let `ν` be an s-finite, inversion-invariant measure on `H`, and `μ`
an s-finite, `H`-invariant measure on `X`. Suppose the action has a cutoff, meaning a measurable
weight on `X` whose `ν`-integral over each orbit is one. Then for measurable `f : X → [0, ∞]`,
integrating the orbit integral `x ↦ ∫⁻ h, f (h • x) ∂ν` against `orbitMeasure ν μ` gives
`∫⁻ x, f x ∂μ`. Here `orbitMeasure ν μ` is `μ` weighted by a chosen cutoff, a measure on `X`
standing in for the quotient measure on `H \ X`. -/
@[to_additive lintegral_addOrbitMeasure_lintegral]
lemma lintegral_orbitMeasure_lintegral [IsInvInvariant ν] [c : HasCutoff ν X] {f : X → ENNReal}
    (hf : Measurable f) :
    ∫⁻ x : X, ∫⁻ h : H, f (h • x) ∂ν ∂orbitMeasure ν μ = ∫⁻ x : X, f x ∂μ := by
  rw [← (measurePreserving_orbitMeasure (ν := ν)).lintegral_comp hf]
  exact lintegral_lintegral (by fun_prop)

end New

end QuotientMeasure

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

/-- The integral of a complex function against the counting measure of a countable set is its sum
(both are zero when the function is not summable). -/
lemma integral_count_eq_tsum (f : I → ℂ) : ∫ x : I, f x ∂count = ∑' x : I, f x := by
  simpa [count] using integral_sum_dirac (f := f) (c := 1) (x := id) fun _ ↦ ENNReal.one_ne_top

variable (Γ N : Subgroup G) [DiscreteTopology Γ] [Group H] [MulAction H X] [MeasurableMul H]
  [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν] [IsMulRightInvariant ν] [TopologicalSpace H]

/-! ### Existence of cutoffs -/

open scoped _root_.Classical in
/-- A proper action of `H` on a σ-compact Hausdorff space `X` has a cutoff (a measurable weight with
integral one over each orbit) for every nonzero s-finite right-invariant measure `ν` on `H` that is
finite on compact sets. -/
@[to_additive hasAddCutoff_of_proper]
instance hasCutoff_of_proper [TopologicalSpace X] [c : SigmaCompactSpace X] [T2Space X]
    [OpensMeasurableSpace X] [ProperSMul H X] [IsFiniteMeasureOnCompacts ν] [NeZero ν] :
    HasCutoff ν X := by
  -- Exhaust `X` by compact sets `K n` and let `t n x = ν {h | h • x ∈ K n}`, finite by properness
  -- and constant on orbits. On the orbit of `x` take the least `n` with `t n x > 0`; the cutoff is
  -- `(t n x)⁻¹` on `K n` and `0` elsewhere.
  obtain ⟨K, hK, h_cover⟩ : ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ ⋃ n, K n = univ :=
    c.isSigmaCompact_univ
  let t (n : ℕ) (x : X) : ℝ≥0∞ := ν {h : H | h • x ∈ K n}
  have h_pos (x : X) : ∃ n : ℕ, 0 < t n x := by
    -- the sets `{h | h • x ∈ K n}` cover `H`, and `ν ≠ 0`
    by_contra! h_null
    have h_union : ⋃ n : ℕ, {h : H | h • x ∈ K n} = univ := by
      simp [← ofPred_exists, ← mem_iUnion, h_cover]
    have h_zero : ν univ = 0 := by
      rw [← h_union]
      exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (h_null n)
    exact NeZero.ne ν (measure_univ_eq_zero.1 h_zero)
  have h_fin (n : ℕ) (x : X) : t n x ≠ ∞ := by
    -- properness: the elements of `H` that move `x` into a compact set form a compact set
    have h_compact : IsCompact {h : H | h • x ∈ K n} := by
      simpa using ProperSMul.isCompact_setOfPred_inter_nonempty (G := H)
        (isCompact_singleton (x := x)) (hK n)
    exact h_compact.measure_ne_top
  have h_inv (n : ℕ) (x : X) (g : H) : t n (g • x) = t n x := by
    simpa [mul_smul] using measure_preimage_mul_right ν g {h | h • x ∈ K n}
  have h_meas (n : ℕ) : Measurable (t n) :=
    measurable_measure_prodMk_right (measurable_smul (hK n).measurableSet)
  let β (x : X) : ℝ≥0∞ := (K (Nat.find (h_pos x))).indicator (t (Nat.find (h_pos x)))⁻¹ x
  have hβ_meas : Measurable β :=
    .find (fun n ↦ (h_meas n).inv.indicator (hK n).measurableSet)
      (fun n ↦ h_meas n measurableSet_Ioi) h_pos
  refine ⟨β, hβ_meas, fun x ↦ ?_⟩
  set n : ℕ := Nat.find (h_pos x) with hn
  have hβ (h : H) : β (h • x) =
      ((fun g : H ↦ g • x) ⁻¹' K n).indicator (fun _ ↦ (t n x)⁻¹) h := by
    simp [β, indicator, h_inv, hn]
  simp only [hβ]
  rw [lintegral_indicator_const (measurable_smul_const x (hK n).measurableSet)]
  exact ENNReal.inv_mul_cancel (Nat.find_spec (h_pos x)).ne' (h_fin n x)

/-- On a discrete group `H` with measurable singletons, the counting measure is a Haar measure. -/
@[to_additive /-- On a discrete additive group with measurable singletons, the counting measure is
a Haar measure. -/]
instance instIsHaarMeasureCountOfDiscreteTopology_solutions [DiscreteTopology H] : IsHaarMeasure (count (α := H)) where
  lt_top_of_isCompact _ hK := count_apply_lt_top.2 hK.finite_of_discrete
  map_mul_left_eq_self := map_mul_left_eq_self count
  open_pos _ _ hU := count_ne_zero hU

/-! ### Cosets of a subgroup and subgroups of discrete subgroups -/

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ]

@[to_additive]
instance instCountableSubtypeMemSubgroup_solutions : Countable Γ := countable_of_Lindelof_of_discrete

/-! ### Discrete subgroups of a locally compact group -/

/-- A discrete subgroup `Γ` of `G`, with counting measure, acting on `G` by left translation has a
cutoff. -/
@[to_additive addCutoff]
instance hasCutoff_count : HasCutoff (count (α := Γ)) G := inferInstance

/-- For the trivial subgroup of `G` and a left Haar measure `μ`, the quotient measure is `μ`. -/
lemma quotMeasure_bot : Subgroup.quotMeasure ⊥ μ = μ := by
  -- The constant `1` is a cutoff for the trivial group, and the quotient measure does not depend
  -- on the cutoff.
  have h_cut : IsCutoff (count : Measure (⊥ : Subgroup G)) (1 : G → ℝ≥0∞) :=
    ⟨measurable_one, by simp⟩
  have h_map : (Subgroup.quotMeasure ⊥ μ).map id = (μ.withDensity 1).map id :=
    (identDistrib_orbitMeasure h_cut measurable_id (by simp)).map_eq
  simpa using h_map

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

section QuotientTransport

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ProbabilityTheory _root_.GRHReadable.New

variable {H X H' Y Z : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace H']
  [MeasurableSpace Y] [MeasurableSpace Z] [Group H] [MulAction H X] [MeasurableInv H]
  [MeasurableSMul₂ H X] {ν : Measure H} [SFinite (α := H) ν] [ν.IsInvInvariant]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] [HasCutoff ν X]

/-- Change of variables on quotients. Let `σ : H → H'` and `T : X → Y` preserve the measures, with
`T (h • x) = σ h • T x`. For a measurable `H'`-invariant `F` on `Y`, the function `F ∘ T` on `H \ X`
and the function `F` on `H' \ Y` have the same distribution. -/
@[to_additive identDistrib_addOrbitMeasure_comp]
lemma New.identDistrib_orbitMeasure_comp [SMul H' Y] [MeasurableSMul₂ H' Y] {ν' : Measure H'}
    {μ' : Measure Y} [HasCutoff ν' Y] {σ : H → H'} (hσ : MeasurePreserving σ ν ν') {T : X → Y}
    (hT : MeasurePreserving T μ μ') (h_equiv : ∀ (a : H) (x : X), T (a • x) = (σ a : H') • T x)
    {F : Y → Z} (hF_inv : ∀ (a : H') (y : Y), F (a • y) = F y) (hF : Measurable F := by fun_prop) :
    IdentDistrib (fun x : X ↦ F (T x)) F (orbitMeasure ν μ) (orbitMeasure ν' μ') := by
  -- `orbitMeasure ν μ` unfolds to `μ`, and `T` is equivariant, so along `σ` and `T` it unfolds to
  -- `μ'`.
  have h_eq : (fun p : X × H ↦ σ p.2 • T p.1) = T ∘ fun p : X × H ↦ p.2 • p.1 :=
    funext fun p ↦ (h_equiv p.2 p.1).symm
  have h_unfold : MeasurePreserving (fun p : X × H ↦ σ p.2 • T p.1)
      ((orbitMeasure ν μ).prod ν) μ' := by
    rw [h_eq]
    exact hT.comp measurePreserving_orbitMeasure
  exact (identDistrib_orbitMeasure_of_unfold hσ h_unfold hF hT.measurable hF_inv).symm

end QuotientTransport

/-!
## Unimodularity and finite covolume of cocompact discrete subgroups

* `New.isFiniteMeasure_quotMeasure_of_cocompact`: a cocompact discrete subgroup has finite covolume.
-/

section Unimodular

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Set _root_.Measure _root_.MeasureTheory.Measure _root_.NeZero

namespace New

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ]

@[to_additive ne_addQuot]
instance instNeZeroMeasureQuotMeasure : NeZero (Γ.quotMeasure μ) :=
  -- Unfolding carries `Γ.quotMeasure μ ⊗ count` to `μ`, which is not zero.
  ⟨fun h_zero ↦ by
    have h_map : ((Γ.quotMeasure μ).prod count).map (fun p : G × Γ ↦ p.2 • p.1) = μ :=
      measurePreserving_orbitMeasure.map_eq
    simp [h_zero, ne'] at h_map⟩

/-- A group with a lattice is unimodular: if Γ is discrete in the locally compact second
countable Hausdorff group G and Γ\G has finite volume for the left Haar measure μ, then μ is
right invariant. -/
lemma isMulRightInvariant_of_finite_covolume (_h_finite : IsFiniteMeasure (Γ.quotMeasure μ)) :
    IsMulRightInvariant μ := by
  -- Right translation by `g` scales `μ` by the modular character. It commutes with the left action
  -- of `Γ`, so the quotient has the same volume for `μ` and for the scaled measure.
  refine ⟨fun g ↦ ?_⟩
  have h_mod : μ.map (· * g) = modularCharacterFun g • μ :=
    map_right_mul_eq_modularCharacterFun_smul μ g
  have h_equiv (γ : Γ) (x : G) : γ • x * g = γ • (x * g) := smul_mul_assoc γ x g
  have h_translate : MeasurePreserving (· * g) μ (modularCharacterFun g • μ) :=
    ⟨measurable_mul_const g, h_mod⟩
  have h_vol : ∫⁻ _ : G, 1 ∂Γ.quotMeasure (modularCharacterFun g • μ) =
      ∫⁻ _ : G, 1 ∂Γ.quotMeasure μ :=
    (identDistrib_orbitMeasure_comp (.id (count : Measure Γ)) h_translate h_equiv
      (fun _ _ ↦ rfl) measurable_one).symm.lintegral_eq
  -- The volume is finite and nonzero, so the factor is one. (`withDensity_apply` would expand the
  -- quotient measures, so it is removed from `simp`.)
  have h_scale : (modularCharacterFun g : ENNReal) * Γ.quotMeasure μ univ =
      Γ.quotMeasure μ univ := by
    simpa [← coe_nnreal_smul, -withDensity_apply, withDensity_smul_measure] using h_vol
  have h_one : modularCharacterFun g = 1 := by
    simpa [ne, ENNReal.mul_eq_right, -withDensity_apply] using h_scale
  rw [h_mod, h_one, one_smul]

instance instIsMulRightInvariantOfCompactSpace_solutions [CompactSpace G] : IsMulRightInvariant μ := by
  -- The trivial subgroup is a lattice of a compact group.
  apply isMulRightInvariant_of_finite_covolume (Γ := ⊥)
  rw [quotMeasure_bot]
  infer_instance

variable (μ)

/-- A cocompact discrete subgroup `Γ` of `G` has finite covolume: if some compact set `C` meets
every orbit `Γ g`, the quotient measure of the left Haar measure `μ` on `Γ \ G` is finite. -/
@[to_additive isFiniteMeasure_addOrbitMeasure]
lemma isFiniteMeasure_quotMeasure_of_cocompact :
    Γ.IsCocompact → IsFiniteMeasure (Γ.quotMeasure μ) := by
  -- Unfolding: the mass of the quotient is at most the integral over it of the number of `γ` with
  -- `γ • x ∈ C` (that number is at least one), and this integral is at most `μ C < ∞`.
  rintro ⟨C, hC, h_meets⟩
  set σ : Measure G := Γ.quotMeasure μ
  let E : Set (G × Γ) := (fun p : G × Γ ↦ p.2 • p.1) ⁻¹' C
  have h_one_le (x : G) : 1 ≤ count (Prod.mk x ⁻¹' E) := by
    obtain ⟨γ, hγ, hγC⟩ := h_meets x
    have h_mem : (⟨γ, hγ⟩ : Γ) ∈ Prod.mk x ⁻¹' E := hγC
    exact (ENNReal.le_tsum ⟨⟨γ, hγ⟩, h_mem⟩).trans le_count_apply
  constructor
  calc σ univ = ∫⁻ _, 1 ∂σ := lintegral_one.symm
    _ ≤ ∫⁻ x, count (Prod.mk x ⁻¹' E) ∂σ := lintegral_mono h_one_le
    _ = σ.prod count E := (prod_apply (hC.measurableSet.preimage (by fun_prop))).symm
    -- unfolding: `(x, γ) ↦ γ • x` carries the product measure to `μ`
    _ ≤ μ C := measurePreserving_orbitMeasure.measure_preimage_le C
    _ < ⊤ := hC.measure_lt_top

end New

end Unimodular

namespace New

/-!
## The mean of a periodic function over a compact quotient

The mean of a periodic function on a topological abelian group `B` over a compact quotient `B ⧸ B₀`,
for the Haar probability measure. Functions stay on `B`; they are read on the quotient through
chosen representatives `q.out`.

* `New.quotMean_quotMean`: the mean may be computed in two steps, along a continuous homomorphism
  from a product `A × A'` onto `B`.
-/

section PeriodicMean
/- `B₀` and `A₀` are subgroups with compact quotient, `F` is a function on `B` and `φ` is a
homomorphism from `A` to `B`. -/
variable {B A : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  (B₀ : AddSubgroup B) [CompactSpace (B ⧸ B₀)]
  (F : B → ℂ) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  (A₀ : AddSubgroup A) [CompactSpace (A ⧸ A₀)] (φ : A →+ B)

/-- The property that a function F on a topological abelian group B is continuous and satisfies
F(γ+x)=F(x) for all γ in the subgroup B₀ and all x. -/
def IsContPeriodic : Prop := Continuous F ∧ ∀ᵉ (γ ∈ B₀) (x : B), F (γ + x) = F x

/-- The Borel σ-algebra on the quotient B/B₀ of a topological abelian group B by a subgroup B₀. -/
scoped instance IsDualFamily.quotMeasurableSpace : MeasurableSpace (B ⧸ B₀) := borel _

open _root_.GRHReadable.New.IsDualFamily _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.QuotientAddGroup _root_.Function

instance instBorelSpaceQuotientAddSubgroup_solutions : BorelSpace (B ⧸ B₀) := ⟨rfl⟩

instance instIsProbabilityMeasureQuotientAddSubgroupAddHaarMeasureTopPositiveCompacts_solutions : IsProbabilityMeasure (α := B ⧸ B₀) (Measure.addHaarMeasure ⊤) :=
  ⟨Measure.addHaarMeasure_self⟩

/-- The mean of a complex-valued function `F` over the compact quotient `B ⧸ B₀`. It is the integral
of `F q.out` against the Haar probability measure, where `q.out` is a chosen coset
representative. -/
noncomputable def quotMean : ℂ := ∫ q : B ⧸ B₀, F q.out ∂Measure.addHaarMeasure ⊤

variable {B₀ F}

@[simp]
lemma quotMean_const_mul (c : ℂ) (F : B → ℂ) :
    quotMean B₀ (fun x : B ↦ c * F x) = c * quotMean B₀ F :=
  integral_const_mul c _

@[simp]
lemma quotMean_const (c : ℂ) : quotMean B₀ (fun _ : B ↦ c) = c := by simp [quotMean]

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
/-- A continuous `B₀`-periodic function takes at the chosen representative of the coset of `x`
the same value as at `x`. -/
lemma IsContPeriodic.apply_out_mk (h : IsContPeriodic B₀ F) (x : B) :
    F (_root_.QuotientAddGroup.mk x : B ⧸ B₀).out = F x := by
  obtain ⟨γ, hγ⟩ : ∃ γ : B₀, (_root_.QuotientAddGroup.mk x : B ⧸ B₀).out = x + γ := mk_out_eq_add B₀ x
  rw [hγ, add_comm, h.2 γ γ.2 x]

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
/-- A continuous `B₀`-periodic function, read at coset representatives, is continuous on
`B ⧸ B₀`. -/
lemma IsContPeriodic.continuous_out (h : IsContPeriodic B₀ F) :
    Continuous fun q : B ⧸ B₀ ↦ F q.out := by
  -- the composite with the projection is `F`
  refine (isQuotientMap_mk B₀).continuous_iff.2 ?_
  simpa [comp_def, h.apply_out_mk] using h.1

/-- A continuous `B₀`-periodic function, read at coset representatives, is integrable on the
compact quotient `B ⧸ B₀`. -/
lemma IsContPeriodic.integrable_out (h : IsContPeriodic B₀ F) :
    Integrable (fun q : B ⧸ B₀ ↦ F q.out) (Measure.addHaarMeasure ⊤) :=
  h.continuous_out.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A translate of a continuous `B₀`-periodic function has the same mean over `B ⧸ B₀`. -/
lemma quotMean_translate (h : IsContPeriodic B₀ F) (a : B) :
    quotMean B₀ (fun x : B ↦ F (x + a)) = quotMean B₀ F := by
  -- Haar measure on the quotient is invariant under translation by the class of `a`
  calc
    _ = ∫ q : B ⧸ B₀, F (q + a).out ∂.addHaarMeasure ⊤ := by simp [quotMean, ← h.apply_out_mk]
    _ = _ := integral_add_right_eq_self (fun q : B ⧸ B₀ ↦ F q.out) ↑a

/-- Let `φ : A × A' → B` be a continuous surjective homomorphism that sends `A₀ × A₁` into `B₀`; all
three quotients are compact and `A` is second countable. For `F` continuous and `B₀`-periodic, the
mean of `F (φ (a, a'))` over `A' ⧸ A₁` and then over `A ⧸ A₀` is the mean of `F` over `B ⧸ B₀`. -/
lemma quotMean_quotMean (h : IsContPeriodic B₀ F) [SecondCountableTopology A] {A' : Type*}
    [AddCommGroup A'] [TopologicalSpace A'] [IsTopologicalAddGroup A'] (A₁ : AddSubgroup A')
    [CompactSpace (A' ⧸ A₁)] (φ : A × A' →+ B) (hφ : Continuous φ)
    (h₀ : ∀ a ∈ A₀, ∀ b ∈ A₁, φ (a, b) ∈ B₀) (hs : Surjective φ) :
    quotMean A₀ (fun a : A ↦ quotMean A₁ fun b : A' ↦ F (φ (a, b))) = quotMean B₀ F := by
  -- `φ` induces a continuous surjective homomorphism `ψ` of the compact quotients, so `ψ`
  -- preserves the Haar probability measures; then Fubini.
  have h_le : A₀.prod A₁ ≤ B₀.comap φ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact h₀ a ha b hb
  let ψ : (A ⧸ A₀) × (A' ⧸ A₁) →+ B ⧸ B₀ :=
    (map (A₀.prod A₁) B₀ φ h_le).comp (prodAddEquiv A₀ A₁).symm.toAddMonoidHom
  have hψ_mk (x : A × A') : (φ x : B ⧸ B₀) = ψ (x.1, x.2) := rfl
  -- continuity of a map on a quotient is tested after composing with the projection
  have hψ_cont : Continuous ψ :=
    (isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).continuous_comp_iff.1
      (continuous_mk.comp hφ)
  have hψ_surj : Surjective ψ := fun q ↦ by
    obtain ⟨x, hx⟩ := (mk_surjective.comp hs) q
    exact ⟨(x.1, x.2), (hψ_mk x).symm.trans hx⟩
  have hψ_preserving : MeasurePreserving ψ
      ((Measure.addHaarMeasure ⊤).prod (.addHaarMeasure ⊤)) (.addHaarMeasure ⊤) :=
    ψ.measurePreserving hψ_cont hψ_surj (by simp)
  -- periodicity lets `F` be read at any representative
  have h_read (p : (A ⧸ A₀) × (A' ⧸ A₁)) : F (φ (p.1.out, p.2.out)) = F (ψ p).out := by
    rw [← h.apply_out_mk, hψ_mk]
    simp
  calc quotMean A₀ (fun a : A ↦ quotMean A₁ fun b : A' ↦ F (φ (a, b)))
      = ∫ p : A ⧸ A₀, ∫ q : A' ⧸ A₁, F (ψ (p, q)).out ∂.addHaarMeasure ⊤ ∂.addHaarMeasure ⊤ := by
        simp only [quotMean, ← h_read]
    _ = quotMean B₀ F := (hψ_preserving.fubini h.integrable_out).2

/-- The mean of a continuous `B₀`-periodic function may be computed after pull-back along a
continuous surjective homomorphism `φ : A → B` that sends `A₀` into `B₀`. -/
lemma quotMean_comp (h : IsContPeriodic B₀ F) (h₀ : ∀ a ∈ A₀, φ a ∈ B₀) (hs : Surjective φ)
    (hφ : Continuous φ := by
      simp
      fun_prop) :
    quotMean A₀ (fun a : A ↦ F (φ a)) = quotMean B₀ F := by
  -- `quotMean_quotMean` with the trivial group as first factor
  have h_surj : Surjective (φ.comp (AddMonoidHom.snd Unit A)) := hs.comp Prod.snd_surjective
  have h_two : quotMean (⊤ : AddSubgroup Unit) (fun _ : Unit ↦ quotMean A₀ fun a : A ↦ F (φ a)) =
      quotMean B₀ F :=
    quotMean_quotMean (A := Unit) ⊤ h A₀ (φ.comp (AddMonoidHom.snd Unit A)) hφ.snd'
      (fun _ _ ↦ h₀) h_surj
  -- the mean over the trivial quotient is evaluation of the constant
  rwa [quotMean_const] at h_two

end PeriodicMean

/-!
## The periodic mean as an average against the quotient measure

Let `B₀` be a discrete cocompact subgroup of a locally compact abelian group `B` with Haar measure
`μ`. The measure `B₀.quotMeasure μ` on `B`, assumed finite, plays the role of the restriction of
`μ` to a fundamental domain; its mass is the covolume of `B₀`.

* `New.average_quotMeasure_eq_quotMean`: the mean `New.quotMean` of a continuous periodic function
  over `B ⧸ B₀` is its average against `B₀.quotMeasure μ`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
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

open _root_.Function _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.MulOpposite _root_.Set _root_.Set.Notation _root_.Topology _root_.Units

open _root_.Finite in
/-- Well-founded induction on an integer weight `w` over a finite type: a property `P` holds
everywhere if it holds at each point as soon as it holds at all points of smaller weight. -/
lemma Finite.int_weight_induction {ι : Type*} [Finite ι] (w : ι → ℤ) {P : ι → Prop}
    (h_step : ∀ a : ι, (∀ b : ι, w b < w a → P b) → P a) (a : ι) : P a :=
  (wellFounded_of_trans_of_irrefl fun a b : ι ↦ w a < w b).induction a h_step

section Reindex

variable {F : Sort*} {α β : Type*} [EquivLike F α β]

/-- A statement `∀ y, p y` about `β` is reindexed along an equivalence `e` from `α` to `β`. -/
lemma New.forall_reindex_equiv (e : F) {p : β → Prop} : (∀ y : β, p y) ↔ ∀ x : α, p (e x) :=
  (EquivLike.surjective e).forall

/-- A statement `∃ y, p y` about `β` is reindexed along an equivalence `e` from `α` to `β`. -/
lemma New.exists_reindex_equiv (e : F) {p : β → Prop} : (∃ y : β, p y) ↔ ∃ x : α, p (e x) :=
  (EquivLike.surjective e).exists

/-- A finite sum over `β` is reindexed along an equivalence `e` from `α` to `β`. -/
lemma New.sum_reindex_equiv [Fintype α] [Fintype β] {M : Type*} [AddCommMonoid M] (e : F)
    (f : β → M) : ∑ i : β, f i = ∑ i : α, f (e i) := ((EquivLike.bijective e).sum_comp f).symm

/-- A finite product over `β` is reindexed along an equivalence `e` from `α` to `β`. -/
lemma New.prod_reindex_equiv [Fintype α] [Fintype β] {M : Type*} [CommMonoid M] (e : F)
    (f : β → M) : ∏ i : β, f i = ∏ i : α, f (e i) := ((EquivLike.bijective e).prod_comp f).symm

/-- For an equivalence `e` from `α` to `β`, statements `∀ y, p y` and `∃ y, p y` about `β`, and
finite sums and products over `β` of values in a type of universe 0, become those over `α` of the
composite with `e`. The four rules are joined so that `simp` takes them as one argument. -/
lemma New.reindex_equiv (e : F) :
    (∀ {p : β → Prop}, (∀ y : β, p y) ↔ ∀ x : α, p (e x)) ∧
    (∀ {p : β → Prop}, (∃ y : β, p y) ↔ ∃ x : α, p (e x)) ∧
    ∀ [Fintype α] [Fintype β] {M : Type} (f : β → M),
      (∀ [AddCommMonoid M], ∑ i : β, f i = ∑ i : α, f (e i)) ∧
      ∀ [CommMonoid M], ∏ i : β, f i = ∏ i : α, f (e i) :=
  ⟨New.forall_reindex_equiv e, New.exists_reindex_equiv e,
    fun f ↦ ⟨New.sum_reindex_equiv e f, New.prod_reindex_equiv e f⟩⟩

end Reindex

variable {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

open _root_.IsCompact in
/-- If K is compact and s is closed in a topological space, then s ∩ K is compact as a subset of
the subspace s. -/
lemma IsCompact.preimage_val (hK : IsCompact K) (hs : IsClosed s := by infer_instance) :
    IsCompact (s ↓∩ K) := hs.isProperMap_subtypeVal.isCompact_preimage hK

open _root_.IsCompact in
/-- The image of a compact set under a continuous map is compact; continuity is found by
automation unless supplied. -/
lemma IsCompact.image_of_continuous (hs : IsCompact s) (f : X → Y)
    (hf : Continuous f := by fun_prop) :
    IsCompact (f '' s : Set Y) := hs.image hf

open _root_.IsOpen in
/-- The preimage of an open set under a continuous map is open; continuity is found by
automation unless supplied. -/
lemma IsOpen.preimage_of_continuous (hs : IsOpen s) (hf : Continuous f := by fun_prop) :
    IsOpen (f ⁻¹' s) := hs.preimage hf

open _root_.IsClosed in
/-- The preimage of a closed set under a continuous map is closed; continuity is found by
automation unless supplied. -/
lemma IsClosed.preimage_of_continuous (hs : IsClosed s) (hf : Continuous f := by fun_prop) :
    IsClosed (f ⁻¹' s) := hs.preimage hf

variable {E : Type _} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {f : X → E}

open _root_.IsCompact in
/-- A continuous function f from a Hausdorff space to a normed group is integrable on a compact
set K, for a measure ν finite on compact sets. Continuity is proved automatically by
default. -/
lemma IsCompact.integrableOn [T2Space X] (hK : IsCompact K) (f : X → E)
    (hf : Continuous f := by fun_prop) : IntegrableOn f K ν :=
  hf.continuousOn.integrableOn_compact hK

open _root_.HasCompactSupport in
/-- A continuous function f of compact support with values in a normed group is integrable, for
a measure ν finite on compact sets. Continuity is proved automatically by default. -/
lemma HasCompactSupport.integrable (hc : HasCompactSupport f) (hf : Continuous f := by fun_prop) :
    Integrable f ν := hf.integrable_of_hasCompactSupport hc

namespace New

section Matrices

variable {m n R S : Type*} [DecidableEq n]

instance instMeasureSpaceMatrixOfFintype_solutions [Fintype m] [Fintype n] [MeasureSpace R] : MeasureSpace (Matrix m n R) := .pi

/-! ### Special matrices -/

/-! ### Integral matrices and congruence subgroups -/

end Matrices

/-! ### Unitary groups -/

/-! ### Topology of unitary groups -/

section Topology

variable {m n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

variable {J : Matrix n n R} [T2Space R]

variable {A : Type*} [Fintype m] [AddGroup A] [TopologicalSpace A] [MeasureSpace A]
  [(volume (α := A)).IsAddHaarMeasure] [SigmaFinite (volume (α := A))] [MeasurableAdd A]

instance instSigmaFiniteMatrixVolume_solutions : SigmaFinite (volume (α := Matrix m n A)) := Measure.pi.sigmaFinite _

/-- The product measure on functions from `n` to `A` is an additive Haar measure. -/
instance isAddHaarMeasure_pi : (volume (α := n → A)).IsAddHaarMeasure where

instance instIsAddHaarMeasureMatrixVolume_solutions : (volume (α := Matrix m n A)).IsAddHaarMeasure := isAddHaarMeasure_pi

end Topology

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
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

section FundamentalDomain

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField _root_.NumberField.mixedEmbedding _root_.ZSpan _root_.nonZeroDivisors

open scoped _root_.Classical in
/-- Let `j : I →+ V × W` be additive on the number field `I`. Assume that the second component of
`j` lies in the subgroup `O` exactly on the fractional ideal `J`, and that `W` is the sum of the
second components and `O`. Assume also that the first component is the Minkowski embedding followed
by a measure-preserving linear isomorphism `e`. Then there is a bounded measurable set `F` in `V`
such that (a) `F` has volume `N(J) 2^(-r₂) √|disc I|`, with `r₂` the number of complex places, and
(b) for each `x` exactly one `a : I` has `j a + x ∈ F ×ˢ O`. -/
lemma New.exists_fundDomain_prod {I V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasureSpace V] [BorelSpace V] [AddCommGroup W] [Field I] [NumberField I] (j : I →+ V × W)
    (O : AddSubgroup W) (J : (FractionalIdeal (𝓞 I)⁰ I)ˣ) (hO : ∀ a : I, (j a).2 ∈ O ↔ a ∈ J.val)
    (h_approx : ∀ w : W, ∃ a : I, w - (j a).2 ∈ O)
    (e : mixedSpace I ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : I, e (mixedEmbedding I a) = (j a).1) :
    ∃ F : Set V,
      MeasurableSet F ∧
      Bornology.IsBounded F ∧
      -- (a)
      volume F =
        ENNReal.ofReal J.val.absNorm * (2⁻¹ ^ InfinitePlace.nrComplexPlaces I * ‖discr I‖₊.sqrt) ∧
      -- (b)
      ∀ x : V × W, ∃! a : I, j a + x ∈ F ×ˢ O := by
  -- `F` is the fundamental domain of the lattice `J`, moved to `V` by `e`.
  let b : Module.Basis (Module.Free.ChooseBasisIndex ℤ J) ℝ V :=
    (fractionalIdealLatticeBasis I J).map e
  refine ⟨fundamentalDomain b, by measurability, fundamentalDomain_isBounded b, ?_, fun x ↦ ?_⟩
  · -- `e` preserves the measure; Mathlib has the covolumes of `J` and of the ring of integers
    have h_preimage : e ⁻¹' fundamentalDomain b =
        fundamentalDomain (fractionalIdealLatticeBasis I J) := by
      simp [b, ← map_fundamentalDomain, e.injective.preimage_image]
    rw [← he.measure_preimage (by measurability), h_preimage,
      volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis]
  · -- First move the second component into `O` by subtracting some `j a`. The elements that keep
    -- it in `O` are those of `J`, and exactly one of them moves the first component into `F`.
    obtain ⟨a, ha⟩ := h_approx x.2
    have h_span (v : V) : v ∈ Submodule.span ℤ (Set.range b) ↔ ∃ c ∈ J.val, (j c).1 = v := by
      simp [b, ← map, ← h_emb, mem_span_fractionalIdealLatticeBasis]
    have h_inj : Function.Injective fun c : I ↦ (j c).1 := by
      simpa [← h_emb, Function.comp_def] using e.injective.comp (mixedEmbedding_injective I)
    have h_unique : ∃! c : I, (j c).1 + (x - j a).1 ∈ fundamentalDomain b ∧ c ∈ J.val := by
      obtain ⟨⟨v, hv⟩, h_mem, h_uniq⟩ := exist_unique_vadd_mem_fundamentalDomain b (x - j a).1
      obtain ⟨c, hc, rfl⟩ := (h_span v).1 hv
      exact ⟨c, ⟨h_mem, hc⟩, fun d ⟨hd_mem, hd⟩ ↦ h_inj <|
        congrArg Subtype.val (h_uniq ⟨(j d).1, (h_span _).2 ⟨d, hd, rfl⟩⟩ hd_mem)⟩
    -- the translate sought is `c - a`
    refine (Equiv.subRight a).existsUnique_congr_right.1 ?_
    simpa [add_comm_sub, add_mem_cancel_right ha, hO] using h_unique

end FundamentalDomain

/-!
## The standard additive character and the Haar measures on adeles

Instances give the topological and measurable structure of the adeles, the finite adeles, the
completions `New.LocField w` and the unitary groups `New.U J` of complex matrices.
-/

section AdditiveCharDefs

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.FourierTransform _root_.Algebra _root_.AddChar _root_.QuotientAddGroup

namespace New

variable (E : Type*) [Field E] [NumberField E]

/-! ### The standard additive character and the mass of the integral adeles -/

/-- The character `𝐞 t = exp (2πi t)` is trivial exactly at the integers. -/
lemma fourierChar_eq_one_iff {t : ℝ} : 𝐞 t = 1 ↔ ∃ n : ℤ, t = n :=
  Circle.exp_eq_one.trans (by field_simp)

/-- For an algebraic integer `a` of `E`, the value `𝐞 (tr a) = exp (2πi Tr_{E/ℚ} a)` is one. -/
lemma fourierChar_trace_eq_one {a : E} (ha : IsIntegral ℤ a) : 𝐞 (trace ℚ E a) = 1 :=
  -- the trace of an algebraic integer is an integer
  fourierChar_eq_one_iff.mpr ⟨trace ℤ (𝓞 E) ⟨a, ha⟩, mod_cast (coe_trace_int ⟨a, ha⟩).symm⟩

/-! ### The finite character, and further instances -/

end New

end AdditiveCharDefs

/-! ## Rational points as a cocompact lattice of covolume one -/

section RationalLattice

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField.InfinitePlace _root_.NumberField.IsTotallyComplex _root_.Metric _root_.Matrix _root_.QuotientAddGroup
open scoped _root_.Pointwise

namespace New

variable (E : Type*)
  [Field E]
  [NumberField E]
  (m n : Type*)
  {B I : Type*}
  [AddCommGroup B]
  [AddCommGroup I]
  [TopologicalSpace B]
  (f : I →+ B)
  (C : Set B)
  [MeasureSpace B]

/-! ### Rational points, fundamental domains and lattices -/

/-- For an additive map `f : I →+ B` and a set `C` in `B`: `C` is compact and contains a measurable
set `D` of volume one such that every `x` in `B` has exactly one `a` in `I` with `f a + x ∈ D`. -/
def HasFundDomain : Prop :=
  IsCompact C ∧ ∃ D ⊆ C, MeasurableSet D ∧ volume D = 1 ∧ ∀ x : B, ∃! a : I, f a + x ∈ D

/-- A lattice of covolume one: a discrete subgroup `Λ` of `B` with `B ⧸ Λ` compact and of quotient
measure one, such that the translates of one compact set by `Λ` cover `B`. -/
class IsCovolOneLattice (Λ : AddSubgroup B) extends DiscreteTopology Λ, CompactSpace (B ⧸ Λ),
  IsProbabilityMeasure Λ.quotMeasure where
  /-- Some compact set meets every coset of `Λ`. -/
  exists_compact_cover (Λ) : Λ.IsCocompact

variable {E m n f C}

variable [IsTotallyComplex E] [Fintype n] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [LocallyCompactSpace B]
  [(volume (α := B)).IsAddHaarMeasure]

/-! ### From a fundamental domain to a lattice -/

omit [T2Space B] in
/-- If a compact set `C` contains a fundamental domain of volume one for `f : I →+ B`
(`HasFundDomain f C`), then for a finite index type `n` the power `C^n` contains one for the
coordinatewise map `(n → I) →+ (n → B)`. -/
lemma HasFundDomain.pi (h : HasFundDomain f C) :
    HasFundDomain (f.compLeft n) (Set.pi Set.univ fun _ : n ↦ C) := by
  -- A power of the fundamental domain `D ⊆ C` is a fundamental domain in the power of `C`.
  obtain ⟨hC, D, hDC, hD_meas, hD_vol, h_uniq⟩ := h
  refine ⟨isCompact_univ_pi fun _ ↦ hC, .pi .univ fun _ ↦ D, Set.pi_mono fun _ _ ↦ hDC,
    .univ_pi fun _ ↦ hD_meas, by simp [volume, hD_vol], fun x ↦ ?_⟩
  choose a ha ha_uniq using fun i : n ↦ h_uniq (x i)
  exact ⟨a, fun i _ ↦ ha i, fun b hb ↦ funext fun i ↦ ha_uniq i (b i) (hb i trivial)⟩

/-- Let `f : I →+ B` be additive, `B` a second countable locally compact Hausdorff abelian group
with Haar measure. If the compact set `C` contains a measurable `D` of volume one whose translates
by the `f a` partition `B` (`HasFundDomain f C`), then the image of `f` is a lattice of covolume
one: it is discrete and cocompact, with quotient measure of mass one. -/
lemma HasFundDomain.isCovolOneLattice [BorelSpace B]
    (h : HasFundDomain f C) : IsCovolOneLattice f.range := by
  obtain ⟨hC, D, hDC, hD_meas, hD_vol, h_uniq⟩ := h
  -- Discreteness: `D - D` is a neighbourhood of `0` (Steinhaus) and meets the image only in `0`.
  have h_disc : DiscreteTopology f.range := by
    have h_nhds : D - D ∈ nhds (0 : B) :=
      volume.sub_mem_nhds_zero_of_addHaar_pos D hD_meas (by simp [hD_vol])
    refine discreteTopology_of_isOpen_singleton_zero ((⊥ : AddSubgroup f.range).isOpen_of_mem_nhds
      ((mem_nhds_induced ((↑) : f.range → B) 0 _).2 ⟨D - D, h_nhds, ?_⟩))
    rintro ⟨_, a, rfl⟩ ⟨x, hx, y, hy, hxy : x - y = f a⟩
    have ha_mem : f a + y ∈ D := by rwa [← hxy, sub_add_cancel]
    simp [(h_uniq y).unique ha_mem (show f 0 + y ∈ D by simpa)]
  -- Every point is moved into `C` by the image; hence the quotient is the image of `C`.
  have h_cover (x : B) : ∃ γ ∈ f.range, γ + x ∈ C := by
    simpa using (h_uniq x).exists.imp fun a ha ↦ hDC ha
  have h_cpt : CompactSpace (B ⧸ f.range) := by
    have h_image : ((↑) : B → B ⧸ f.range) '' C = Set.univ := top_unique fun q _ ↦
      let ⟨γ, hγ, h_mem⟩ := h_cover q.out
      ⟨γ + q.out, h_mem, by simp [hγ]⟩
    rw [← isCompact_univ_iff, ← h_image]
    exact hC.image continuous_mk
  -- Each orbit meets `D` exactly once.
  have h_once (x : B) : ∫⁻ γ : f.range, D.indicator 1 (γ +ᵥ x) ∂.count = 1 := by
    obtain ⟨a, ha, ha_uniq⟩ := h_uniq x
    rw [lintegral_count, tsum_eq_single ⟨f a, a, rfl⟩]
    · simp [f.range.vadd_def, ha]
    · rintro ⟨_, b, rfl⟩ hb
      exact Set.indicator_of_notMem (fun h_mem ↦ hb (by simp [ha_uniq b h_mem])) _
  -- Unfolding the integral of the indicator of `D`: the quotient has the volume of `D`.
  have h_mass : f.range.quotMeasure volume Set.univ = 1 := by
    simpa [h_once, hD_meas, hD_vol] using
      lintegral_addOrbitMeasure_lintegral (ν := .count) (H := f.range) (μ := volume)
        (measurable_one.indicator hD_meas)
  exact
    { toDiscreteTopology := h_disc, toCompactSpace := h_cpt,
      toIsProbabilityMeasure := ⟨h_mass⟩, exists_compact_cover := ⟨C, hC, h_cover⟩ }

/-! ### The rational points of the adeles and finiteness in compact sets -/

variable [StarAddMonoid B] [ContinuousStar B]

instance instIsClosedCoeAddSubgroupSelfAdjoint_solutions : IsClosed (X := B) (selfAdjoint B) := isClosed_fixedPoints continuous_star

end New

end RationalLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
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

/-- The multiplicative group Ω^×, written additively; it is given the discrete topology. -/
abbrev DiscreteUnits : Type _ := Additive Ωˣ

/-! ### Profinite and local Galois groups -/

/-! ### Frobenius elements, places and inertia -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.Basic
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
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

open _root_.MvPolynomial _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.Matrix _root_.Nat _root_.Finset.Nat _root_.Sigma _root_.Finsupp _root_.Fintype _root_.Function

namespace New

variable {σ Φ m R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  (n n' : Φ → Type) [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] (c : m → Φ) (N e : Φ → ℕ)
  (κ : Φ → ℕ → ℕ) (τ : Φ)

/-- For a row colouring `c` and arrays `b` and `y`, the array `y b` has `(a, j)` entry
`Σ_{i≤j} y(a,i) b(c(a),i,j)`; here `x = (a, j)`. It uses the upper triangular part of `b` at the
colour of `a`. -/
def borelMul (b : Φ × ℕ × ℕ → R) (y : m × ℕ → R) (x : m × ℕ) : R :=
  ∑ i ∈ range (x.snd + 1), y (x.fst, i) * b (c x.fst, i, x.snd)

/-- For bounds `N` and column multiplicities `κ` (`κ τ h` columns of height `h` at `τ`, for
`h < N τ`), the finitely supported weight whose value at `(τ, i)`, columns numbered from 0, is the
sum of `κ τ h` over `i < h < N τ`. -/
def diagramWeight : Φ × ℕ →₀ ℕ :=
  ∑ τ : Φ, ∑ h ∈ range (N τ), κ τ h • ∑ i ∈ range h, Finsupp.single (τ, i) 1

variable (m R)

/-! ### Polynomial arrays, the Fock pairing, minors, semi-invariants and fillings -/

/-- Polynomials over `R` in an array of variables `X (a, i)`, with rows `a : m` and columns
`i : ℕ`. -/
abbrev MatrixPoly : Type := MvPolynomial (m × ℕ) R

/-- The type of fillings assigning, for each height h<N, to each of k(h) columns an h-tuple of
elements of m, with no ordering condition. -/
abbrev Tableau (N : ℕ) (k : ℕ → ℕ) : Type := ∀ h : Fin N, Fin (k h) → Fin h → m

variable {m} {h N : ℕ} {k : ℕ → ℕ}

/-- The bilinear pairing of a polynomial P with a formal power series F giving P(∂)F(0), the sum
over exponents d of d! times both d-th coefficients. -/
def jet : MvPolynomial σ R →ₗ[R] MvPowerSeries σ R →ₗ[R] R :=
  (basisMonomials σ R).constr ℕ fun d ↦ (d.prod fun _ j ↦ j !) • MvPowerSeries.coeff d

/-- The bilinear form on polynomials ⟨P,Q⟩ = P(∂)Q(0), for which monomials are orthogonal and
⟨x^d,x^d⟩ = d!. -/
@[local simp]
def fockPairing : LinearMap.BilinForm R (MvPolynomial σ R) :=
  (jet R).compl₂ (coeToMvPowerSeries.algHom R).toLinearMap

/-- For an h-tuple I of rows, the polynomial determinant of the h×h matrix of variables in rows
I and the first h columns. -/
def minor (I : Fin h → m) : MatrixPoly m R := det (of fun a b ↦ X (I a, b))

/-- For a row colouring `c : m → Φ` and a weight `l`, the module of Borel semi-invariants: the
polynomials `f` with `f(yβ) = ∏ β_{τ,ii}^{l(τ,i)} f(y)` for generic upper triangular matrices `β_τ`,
one per colour. -/
def nabla (l : Φ × ℕ →₀ ℕ) : Submodule R (MatrixPoly m R) :=
  -- Both maps go to polynomials over `R[b]`, in the entries `b (τ, i, j)` of a generic upper
  -- triangular matrix: right translation by `b`, and multiplication by the character of `l`.
  (aeval (borelMul c (C ∘ X (R := R)) X)).toLinearMap.eqLocus
    ((l.prod fun p j ↦ X (R := R) (p.fst, p.snd, p.snd) ^ j) • (aeval X).toLinearMap)

/-- For a filling `T` with entries in `σ` and a map `e : σ → m` to the rows, the product over
the columns of `T` of the minors `New.minor` whose rows are the `e`-images of the column's
entries. -/
def tableauPoly (e : σ → m) (T : Tableau σ N k) : MatrixPoly m R :=
  ∏ h : Fin N, ∏ j : Fin (k h), minor (m := m) R (e ∘ T h j)

/-- For x in ℂ^N and l : ℕ → ℕ, the alternant det(x_i^{l(N−1−j)+j}), 0 ≤ i, j < N, if l(N) = 0,
and zero otherwise. -/
def GL.alternant (x : Fin N → ℂ) (l : ℕ → ℕ) : ℂ :=
  if l N = 0 then det (of fun i j ↦ x i ^ (l j.rev + j)) else 0

/-- The set `s` of fillings is a standard set, in two parts: (a) over every commutative ring the
minor products of `s` form a basis of the span of all minor products; (b) for every enumeration `e`
of the rows and every `x : m → ℂ`, `(Σ_{T∈s} x^T) a_0(x) = a_λ(x)`. Here `x^T` is the product of `x`
over the entries of `T`, `a` is the alternant `New.GL.alternant`, and `λ(i)` is the sum of `k(h)`
over `i < h < N`. -/
def IsTableauBasis (s : Finset (Tableau m N k)) : Prop :=
  -- (a) the minor products of `s` are a basis of the span of all minor products
  (∀ (R : Type) [CommRing R],
    let v (T : Tableau m N k) := tableauPoly R id T
    LinearIndepOn R v s ∧ ∀ T : Tableau m N k, v T ∈ Submodule.span R (v '' s)) ∧
  -- (b) the Weyl character formula, for every enumeration `e` of the rows
  ∀ (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ),
    (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) * GL.alternant (x ∘ e) 0 =
      GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h

/-- For a standard set `s` (`IsTableauBasis`), over every commutative ring `R` the minor products
`tableauPoly R id T`, `T ∈ s`, are linearly independent. -/
lemma IsTableauBasis.linearIndepOn {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (R : Type) [CommRing R] :
    LinearIndepOn R (tableauPoly R id) (s : Set (Tableau m N k)) :=
  (hs.left R).left

/-- The standard fillings: the members of a chosen finite set of fillings that satisfies
`IsTableauBasis` as soon as some set does. This is the case for a finite alphabet `m`
(`isTableauBasis_epsilon`). They need not be semistandard tableaux. -/
def BasisTableau (m : Type) [DecidableEq m] (N : ℕ) (k : ℕ → ℕ) : Type :=
  {T : Tableau m N k // T ∈ (Classical.epsilon IsTableauBasis : Finset (Tableau m N k))}
deriving Fintype, DecidableEq

/-- The number of elements of the finite row type n_τ at the place τ. -/
abbrev rankAt : ℕ := Fintype.card (n τ)

/-- The fixed enumeration of the rows of n_τ by 0,…,|n_τ|−1, as an equivalence of n_τ with `Fin`
|n_τ|. -/
abbrev GL.rowEquivFin : n τ ≃ Fin (Fintype.card (n τ)) := Fintype.equivFin (n τ)

/-- The type of families choosing, for each place τ, a filling in the chosen standard set with
rows n_τ, heights below |n_τ| and multiplicities κ_τ. It indexes the basis `nablaBasis` of
`nablaFamily`; the Weyl module over `R` is the dual, `WeylIndexFamily n κ → R` in the dual basis. -/
abbrev WeylIndexFamily : Type := ∀ τ : Φ, BasisTableau (n τ) (rankAt n τ) (κ τ)

/-- For a family i of chosen standard fillings, the polynomial that is the product over places τ
of the minor product of i_τ in the rows of block τ. -/
def nablaBasis (i : WeylIndexFamily n κ) : MatrixPoly ((τ : Φ) × n τ) R :=
  ∏ τ : Φ, tableauPoly (m := Σ τ : Φ, n τ) R (Sigma.mk τ) (i τ).1

/-- For exponents `e : Φ → ℕ`, the product over places τ of the determinant of the variables in
all rows of block τ (fixed enumeration) and the first |n_τ| columns, raised to `e τ`. -/
def detPow : MatrixPoly ((τ : Φ) × n τ) R :=
  ∏ τ : Φ, minor (m := Σ τ : Φ, n τ) R (fun a ↦ ⟨τ, (Fintype.equivFin (n τ)).symm a⟩) ^ e τ

/-- The generic tuple of square matrices: the `(a, b)` entry at `τ` is the variable
`X ⟨τ, a, b⟩`. -/
def GL.genericMatrixAt : Matrix (n τ) (n τ) (MvPolynomial ((τ : Φ) × n τ × n τ) R) :=
  of fun a b ↦ X (R := R) (σ := Σ τ : Φ, n τ × n τ) ⟨τ, a, b⟩

/-- The natural number κ_τ(|n_τ|) if |n_τ| < |n'_τ|, and 0 otherwise, as a function of the place
τ. Under `FitsRanks` and for |n_τ| > 0 it is the length of row number |n_τ|, counted from 1, of the
diagram with κ_τ(h) columns of height h < |n'_τ|. -/
def schurDetExp : ℕ := if rankAt n τ < rankAt n' τ then κ τ (rankAt n τ) else 0

/-- The condition, at every place τ, that |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|:
the diagram with κ_τ(h) columns of height h < |n'_τ| has at most |n_τ| rows. -/
@[grind]
def FitsRanks : Prop :=
  ∀ τ : Φ, rankAt n τ ≤ rankAt n' τ ∧ ∀ h ∈ Ioo (rankAt n τ) (rankAt n' τ), κ τ h = 0

variable {R n n'} (y : (Σ τ : Φ, n τ) × ℕ → R) (α : σ →₀ ℕ) (a : R) (f g : MvPolynomial σ R) (i : σ)
  (F : MvPowerSeries σ R)

/-! ### Substitutions and evaluations -/

/-- For matrices z_τ of size n'_τ×n_τ, the algebra homomorphism f ↦ f(zy) sending variable
y_{(τ,b),i} to Σ_a z_τ(b,a) y_{(τ,a),i}; here `x = (⟨τ, b⟩, i)`. -/
def rowSubst (z : (τ : Φ) → Matrix (n' τ) (n τ) R) :
    MatrixPoly (Σ τ : Φ, n' τ) R →ₐ[R] MatrixPoly (Σ τ : Φ, n τ) R :=
  aeval fun x ↦ ∑ a : n x.fst.fst, z x.fst.fst x.fst.snd a • X (⟨x.fst.fst, a⟩, x.snd)

/-- For maps e_τ from rows to natural numbers, the array over R whose entry at row (τ,a), column
i is 1 if e_τ(a)=i and 0 otherwise. -/
def permArray (e : ∀ τ : Φ, n τ → ℕ) (x : ((τ : Φ) × n τ) × ℕ) : R :=
  if e x.fst.fst x.fst.snd = x.snd then (1 : R) else 0

/-- A numbering of the rows is read as a map to `ℕ`. -/
instance instCoeOutForallEquivFinRankAtForallForallNat : CoeOut (∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (∀ τ : Φ, n τ → ℕ) := ⟨(· · ·)⟩

/-- For square matrices `z τ`, the ring homomorphism from polynomials in variables (τ,a,b) to R
evaluating each variable at the matrix entry z_τ(a,b); here `x = ⟨τ, (a, b)⟩`. -/
abbrev GL.evalMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    MvPolynomial ((τ : Φ) × n τ × n τ) R →+* R :=
  MvPolynomial.eval (R := R) fun x : Σ τ : Φ, n τ × n τ ↦ z x.fst x.snd.fst x.snd.snd

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] in
@[simp]
lemma GL.genericMatrixAt_map_evalMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) :
    (genericMatrixAt R n τ).map (evalMatrix z) = z τ := by
  ext a b
  simp [genericMatrixAt]

/-- For a polynomial `f` and a power series `F`, the pairing `jet R f F`, that is `f(∂) F (0)`, is
the sum of `f.coeff d * d! * F.coeff d` over the monomials `d` of `f`, where `d!` is the product of
the factorials of the exponents. -/
@[local simp↓ low]
lemma jet_eq_sum :
    jet R f F = ∑ d ∈ f.support, f.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ ↑j !) * F.coeff d := by
  simp [jet, Basis.constr_apply]
  -- Both sides are the same sum; the factors of each term are in a different order.
  ac_rfl

/-- The pairing of the monomial `a * X ^ α` with the power series `F` is `a * α! * F.coeff α`,
where `α!` is the product of the factorials of the exponents. -/
lemma jet_monomial :
    jet R (monomial α a) F = a * (α.prod fun (_k : σ) (j : ℕ) ↦ ↑j !) * F.coeff α := by
  classical
  aesop

/-- Raising the exponent at `i` by one multiplies `d!` by `d i + 1`. -/
lemma prod_factorial_add_single (d : σ →₀ ℕ) (i : σ) :
    ((d + Finsupp.single i 1).prod fun (_k : σ) (j : ℕ) ↦ (j ! : R)) =
      ((d i : R) + 1) * d.prod fun (_k : σ) (j : ℕ) ↦ (j ! : R) := by
  rw [← mul_prod_erase' (d + Finsupp.single i 1) i _ (by simp), ← mul_prod_erase' d i _ (by simp),
    Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.add_apply, Finsupp.single_eq_same,
    factorial_succ]
  push_cast
  ring

/-- For the pairing `jet R f F = f(∂) F (0)` of a polynomial with a power series, multiplication of
`f` by `X i` is adjoint to the derivative of `F` in `X i`. -/
@[local simp↓]
lemma jet_mul_X : jet R (f * X i) F = jet R f (MvPowerSeries.pderiv R i F) := by
  -- The monomials of `f * X i` are those of `f` shifted by `X i`; compare term by term.
  rw [jet_eq_sum, jet_eq_sum, support_mul_X, sum_map]
  refine sum_congr rfl fun x _ ↦ ?_
  -- At the exponent `x + single i 1`: `(x i + 1)! = (x i + 1) * (x i)!` matches the derivative.
  rw [addRightEmbedding_apply, coeff_mul_X, prod_factorial_add_single, F.coeff_pderiv]
  ring

/-- For the Fock form, multiplication by `X i` is adjoint to the derivative in `X i`. -/
lemma fockPairing_mul_X : fockPairing R (f * X i) g = fockPairing R f (pderiv i g) := by
  simp [MvPowerSeries.pderiv_coe]

/-- The Schur matrix `S_κ(z)` of a family of matrices `z τ` of size `n' τ × n τ`. Let `b` and `b'`
be `nablaBasis` for `n` and `n'`, and let `d` be `schurDetExp n n' κ`. Row `i` holds chosen
coordinates of `b'_i(z y)` in the family `b_j(y) * ∏ τ, det(y_τ) ^ d τ`; see
`sum_schur_smul_eq_rowSubst_of_exists`. The row is unspecified if there are no such coordinates;
they exist under `FitsRanks n n' κ` (`sum_schur_smul_nablaBasis`). It is the map of Weyl modules
induced by `z`; for square `z` it is the restriction of the action on tensors
(`fillingMatrixOver_mul_schur`). -/
def schur (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) :
    Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R :=
  of (invFun
    (Fintype.linearCombination R fun j ↦ nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) ∘
      rowSubst z ∘ nablaBasis R n' κ)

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

open _root_.GRHReadable.Finset _root_.Finset _root_.MvPolynomial _root_.Matrix _root_.Sigma _root_.SetLike

namespace New

variable {σ : Type} {Φ m : Type} {R S : Type}
  {l : Φ × ℕ →₀ ℕ} [CommRing R] [CommRing S]
  {c : m → Φ} (φ : R →+* S) (p q : MvPolynomial σ R) {n n' : Φ → Type _}
  {n'' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) {f : MatrixPoly m R}

/-! ### Semi-invariants -/

/-- `f` lies in `New.nabla R c l` (it is a semi-invariant of weight `l` for the row colouring `c`)
iff for every `R`-algebra `S` and all arrays `b`, `y` over `S` we have
`f(y b) = ∏ b(τ, i, i) ^ l(τ, i) · f(y)`. Here `y b` is `New.borelMul c b y`, the array with
`(a, j)` entry `Σ_{i ≤ j} y(a, i) b(c a, i, j)`, so only the upper triangular part of `b` is
used. -/
lemma mem_nabla :
    f ∈ nabla R c l ↔
      ∀ (S : Type) [CommRing S] [Algebra R S] (b : Φ × ℕ × ℕ → S) (y : m × ℕ → S),
        aeval (borelMul c b y) f =
          (l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.fst, p.snd, p.snd) ^ k) * aeval y f := by
  -- By definition, membership is this identity for the generic arrays, whose entries are variables.
  simp only [nabla, LinearMap.mem_eqLocus, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
  constructor
  · intro h S _ _ b y
    -- Specialise both families of variables, to `b` and to `y`, by the evaluation `ψ`.
    let ψ : MatrixPoly m (MvPolynomial (Φ × ℕ × ℕ) R) →ₐ[R] S := aevalTower (aeval b) y
    simpa [ψ, comp_aeval_apply, borelMul.eq_unfold, smul_eq_C_mul, map_finsuppProd] using
      congr_arg ψ h
  · intro h
    -- The identity for the generic arrays `C ∘ X` and `X` is membership.
    simpa [smul_eq_C_mul, map_finsuppProd] using
      h (MatrixPoly m (MvPolynomial (Φ × ℕ × ℕ) R)) (C ∘ X) X

/-! ### Substitution and the Fock pairing -/

@[simp]
lemma rowSubst_one [∀ τ : Φ, DecidableEq (n τ)] (f : MatrixPoly (Sigma n) R) :
    rowSubst (fun τ : Φ ↦ (1 : Matrix (n τ) (n τ) R)) f = f := by
  simp [rowSubst, Matrix.one_apply]

/-- The Fock pairing `⟨p, q⟩` is the sum, over the monomials `d` of `p`, of
`p.coeff d * d! * q.coeff d`, where `d!` is the product of the factorials of the exponents. -/
lemma fockPairing_eq_sum : fockPairing R p q =
    ∑ d ∈ p.support, p.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ (j.factorial : R)) * q.coeff d := by
  simp [fockPairing, jet_eq_sum]

/-- The Fock pairing is symmetric. -/
lemma fockPairing_comm : fockPairing R p q = fockPairing R q p := by
  -- Both sides are sums of `p.coeff d * d! * q.coeff d`; the terms outside the common support
  -- vanish.
  rw [fockPairing_eq_sum, fockPairing_eq_sum]
  exact sum_congr_of_eq_on_inter (by simp +contextual) (by simp +contextual) fun d _ _ ↦ by ring

lemma map_jet (F : MvPowerSeries σ R) :
    φ (jet R p F) = jet S (MvPolynomial.map φ p) (MvPowerSeries.map φ F) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a => simp [jet_monomial, map_finsuppProd]
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]

/-- The Fock pairing commutes with a change of coefficients along a ring homomorphism `φ`. -/
lemma map_fockPairing :
    φ (fockPairing R p q) = fockPairing S (MvPolynomial.map φ p) (MvPolynomial.map φ q) := by
  -- Reading `q` as a power series commutes with `map φ`.
  have h_coe : MvPowerSeries.map φ (q : MvPowerSeries σ R) = MvPolynomial.map φ q := by
    ext d
    simp [coeff_map]
  simp [fockPairing, map_jet, h_coe]

variable [Fintype Φ] {N : Φ → ℕ} {κ κ' : Φ → ℕ → ℕ} {p}

/-- Over a star-ordered domain `R`, `⟨p̄, p⟩ > 0` for every nonzero polynomial `p`, where `p̄`
applies `star` to each coefficient. -/
lemma fockPairing_star_self_pos [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsDomain R]
    (hp : p ≠ 0) :
    0 < fockPairing R (MvPolynomial.map (starRingEnd R) p) p := by
  -- The value is `∑ d, p.coeff d * d! * star (p.coeff d)` over the nonempty support of `p`.
  rw [fockPairing_comm, fockPairing_eq_sum]
  refine sum_pos (fun d hd ↦ ?_) (support_nonempty.mpr hp)
  rw [coeff_map, starRingEnd_apply]
  exact star_right_conjugate_pos (by simp [Finsupp.prod, prod_pos, Nat.factorial_pos])
    (isRegular_iff_ne_zero.mpr (mem_support_iff.mp hd))

/-! ### The weight, and change of coefficients -/

@[simp]
lemma map_nablaBasis [∀ τ : Φ, DecidableEq (n τ)] (i : WeylIndexFamily n κ) :
    MvPolynomial.map φ (nablaBasis R n κ i) = nablaBasis S n κ i := by
  simp [nablaBasis, tableauPoly, minor, det_apply]

@[simp]
lemma map_detPow (e : Φ → ℕ) : MvPolynomial.map φ (detPow R n e) = detPow S n e := by
  simp [detPow, minor, det_apply]

@[simp]
lemma detPow_zero : detPow R n 0 = 1 := by simp [detPow]

end New

end Nabla

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.MinorBasis
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-- The lexicographic monomial order on variables indexed by ℕ that compares exponents at the
highest index first, so that x₀ ≺ x₁ ≺ …. -/
def columnOrder : MonomialOrder ℕ := lex (σ := ℕᵒᵈ)

/-- If the exponents `γ` and `δ` agree in the columns beyond `i` and `γ i < δ i`, then `γ` is
below `δ` in `New.GL.columnOrder`. -/
lemma columnOrder_lt_of_eq_above {γ : ℕ →₀ ℕ} (i : ℕ) (δ : ℕ →₀ ℕ) (h_eq : ∀ j > i, γ j = δ j)
    (h_lt : γ i < δ i) : γ ≺[columnOrder] δ :=
  ⟨OrderDual.toDual i, h_eq, h_lt⟩

/-- No monomial of F exceeds x^γ in the order `New.GL.columnOrder`, and the coefficient of x^γ in F
is G (G = 0 is allowed). -/
abbrev HasLeadingTerm (F : MvPolynomial ℕ R) (γ : ℕ →₀ ℕ) (G : R) : Prop :=
  columnOrder.degree F ≼[columnOrder] γ ∧ F.coeff γ = G

/-- If `F` has leading term `a * x ^ γ`, then no monomial of `F` exceeds `x ^ γ`. -/
lemma HasLeadingTerm.degree_le {F : MvPolynomial ℕ R} (hF : HasLeadingTerm F γ a) :
    columnOrder.degree F ≼[columnOrder] γ :=
  hF.1

lemma HasLeadingTerm.coeff_eq {F : MvPolynomial ℕ R} (hF : HasLeadingTerm F γ a) :
    F.coeff γ = a :=
  hF.2

/-- Leading terms multiply: if `F` has leading term `a * x ^ γ` and `F'` has leading term
`a' * x ^ γ'`, then `F * F'` has leading term `(a * a') * x ^ (γ + γ')`. -/
lemma HasLeadingTerm.mul {F F' : MvPolynomial ℕ R} {γ' : ℕ →₀ ℕ} {a' : R}
    (hF : HasLeadingTerm F γ a) (hF' : HasLeadingTerm F' γ' a') :
    HasLeadingTerm (F * F') (γ + γ') (a * a') := by
  constructor
  · grw [degree_mul_le, map_add, map_add, hF.degree_le, hF'.degree_le]
  · rw [coeff_mul_of_add_of_degree_le hF.degree_le hF'.degree_le, hF.coeff_eq, hF'.coeff_eq]

lemma HasLeadingTerm.of_monomial : HasLeadingTerm (monomial γ a) γ a :=
  ⟨degree_monomial_le a, by simp⟩

/-- Leading terms of finite products: if each `F i` has leading term `G i * x ^ δ i`, then the
product of the `F i` over `t` has leading term `(∏ G i) * x ^ (∑ δ i)`. -/
lemma HasLeadingTerm.prod (h_lead : ∀ i : ι, HasLeadingTerm (F i) (δ i) (G i)) :
    HasLeadingTerm (∏ i ∈ t, F i) (∑ i ∈ t, δ i) (∏ i ∈ t, G i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using of_monomial (γ := 0) (a := (1 : R))
  | cons i t hi ih => simpa only [Finset.prod_cons, Finset.sum_cons] using (h_lead i).mul ih

/-- Let each `F i` have leading term `G i * x ^ δ i`. If `δ j` exceeds every other exponent `δ i`
with `i ∈ t`, then the sum of the `F i` over `t` has leading term `G j * x ^ δ j`. The index `j`
may lie outside `t` when `G j = 0`. -/
lemma HasLeadingTerm.sum (h_lead : ∀ i : ι, HasLeadingTerm (F i) (δ i) (G i)) (j : ι)
    (h_lt : ∀ i ∈ t, i ≠ j → δ i ≺[columnOrder] δ j) (h_notMem : j ∉ t → G j = 0) :
    HasLeadingTerm (∑ i ∈ t, F i) (δ j) (G j) := by
  -- Every summand has degree at most `δ j`; all but the `j`-th have degree below `δ j`.
  have h_below (i : ι) (hi : i ∈ t) (hij : i ≠ j) :
      columnOrder.degree (F i) ≺[columnOrder] δ j :=
    (h_lead i).degree_le.trans_lt (h_lt i hi hij)
  have h_le (i : ι) (hi : i ∈ t) : columnOrder.degree (F i) ≼[columnOrder] δ j := by
    rcases eq_or_ne i j with rfl | hij
    · exact (h_lead i).degree_le
    · exact (h_below i hi hij).le
  have h_coeff : (F j).coeff (δ j) = G j := (h_lead j).coeff_eq
  have h_single : ∑ i ∈ t, (F i).coeff (δ j) = (F j).coeff (δ j) :=
    Finset.sum_eq_single j (fun i hi hij ↦ coeff_eq_zero_of_lt (h_below i hi hij))
      fun hj ↦ h_coeff.trans (h_notMem hj)
  refine ⟨degree_sum_le.trans (Finset.sup_le h_le), ?_⟩
  rw [coeff_sum, h_single, h_coeff]

variable [Fintype J] {c : m → Φ} {τ : J → Φ} {h : J → ℕ} {x : m} (l : ℕ →₀ ℕ)

/-! ### Columns, fillings and products of minors -/

/-- For a row x, the R-algebra isomorphism writing a polynomial in the y_{a,i} as a polynomial
in the y_{x,i}, i ∈ ℕ, over the polynomials in the other rows. -/
def rowExpansion (x : m) : MatrixPoly m R ≃ₐ[R] MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R) :=
  -- split the variables into those of row `x` and the others
  (renameEquiv R (((Equiv.optionSubtypeNe x).symm.prodCongr 1).trans optionProdEquiv)).trans
    (sumAlgEquiv R ℕ ({a // a ≠ x} × ℕ))

/-- The finite set of the `γ` with `γ i ≤ l i - l (i + 1)` (truncated subtraction) for all `i`. For
antitone `l` these are the `γ ≤ l` such that `μ = l - γ` interlaces `l`: `l (i + 1) ≤ μ i ≤ l i`. -/
def interlacing : Finset (ℕ →₀ ℕ) := Icc 0 (l - l.comapDomain Nat.succ (by simp))

lemma mem_interlacing_iff {γ : ℕ →₀ ℕ} : γ ∈ interlacing l ↔ ∀ i : ℕ, γ i ≤ l i - l (i + 1) := by
  simp [interlacing, Finsupp.le_def]

/-- For finitely many columns j with colour τ_j and height h_j, the weight whose value at (τ,i)
counts the columns of colour τ with height exceeding i. -/
def columnWeight (τ : J → Φ) (h : J → ℕ) : Φ × ℕ →₀ ℕ :=
  ∑ j : J, ∑ i ∈ range (h j), Finsupp.single ((τ j : Φ), i) 1

/-- The type of assignments giving each column j an h_j-tuple of rows, all of colour τ_j. -/
abbrev ColouredTableau (c : m → Φ) (τ : J → Φ) (h : J → ℕ) : Type :=
  ∀ j : J, Fin (h j) → {a // c a = τ j}

variable (S : Type) [CommRing S] (I : ColouredTableau c τ h)

/-- For a coloured column filling I, the polynomial over S that is the product over columns j of
the minor with rows I_j on the first h_j columns. -/
def minorProduct : MatrixPoly m S := ∏ j : J, minor S fun s ↦ (I j s).1

/-- The weight `New.diagramWeight N κ` equals the weight `New.GL.columnWeight` of the family having
`κ τ h` columns of colour `τ` and height `h`, for every `τ` and `h < N τ`: its columns are the
triples `⟨τ, h, j⟩` with `j < κ τ h`, of colour `τ` and height `h`. -/
lemma diagramWeight_eq_columnWeight [Fintype Φ] (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) :
    diagramWeight N κ =
      columnWeight (fun j : Σ τ : Φ, Σ h : Fin (N τ), Fin (κ τ h) ↦ j.fst)
        fun j : Σ τ : Φ, Σ h : Fin (N τ), Fin (κ τ h) ↦ (j.snd.fst : ℕ) := by
  -- `↓`: the sums over the sigma type must be split before the definitions unfold
  simp [↓Fintype.sum_sigma, diagramWeight, sum_range, columnWeight]

/-- Bordering one minor: take a tuple `I` of `k` rows other than `x` and append the row `x` if
`e = 1`. After `New.GL.rowExpansion x`, the new minor has leading term `X k ^ e` times the old
minor, where `X k` is the variable of row `x` in column `k`. -/
lemma hasLeadingTerm_rowExpansion_minor_border {k e : ℕ} (I : Fin k → {a : m // a ≠ x})
    (he_le_one : e ≤ 1) :
    HasLeadingTerm
      (rowExpansion x (minor S fun s : Fin (k + e) ↦ if hs : s < k then (I ⟨s, hs⟩).val else x))
      (Finsupp.single k e) (minor S I) := by
  interval_cases e
  · -- the minor does not involve row `x`
    have h_const : rowExpansion x (minor S fun s : Fin (k + 0) ↦
        if hs : s < k then (I ⟨s, hs⟩).val else x) = monomial (Finsupp.single k 0) (minor S I) := by
      simp [rowExpansion, (I _).prop, monomial_eq, minor, det_apply']
    rw [h_const]
    exact .of_monomial
  · -- Expand along the last row: column `s` contributes a cofactor times `X (x, s)`.
    let cofactor (s : Fin (k + 1)) : MatrixPoly {a // a ≠ x} S :=
      (-1) ^ (k + s.val) * det (of fun a t ↦ X (I a, (s.succAbove t).val))
    -- The variable of the last column is the largest.
    have h_lt (s : Fin (k + 1)) (hs : s ≠ last k) :
        Finsupp.single s.val 1 ≺[columnOrder] Finsupp.single k 1 := by
      grind [columnOrder_lt_of_eq_above k]
    have h_expand : rowExpansion x (minor S fun s : Fin (k + 1) ↦
        if hs : s < k then (I ⟨s, hs⟩).val else x) =
          ∑ s : Fin (k + 1), monomial (Finsupp.single s.val 1) (cofactor s) := by
      rw [minor, det_succ_row _ (last k), map_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      simp [cofactor, rowExpansion, (I _).prop, monomial_eq, mul_comm, mul_left_comm,
        mul_assoc, det_apply']
    have h_last : cofactor (last k) = minor S I := by simp [cofactor, minor]
    rw [h_expand, ← h_last]
    exact .sum (δ := fun s : Fin (k + 1) ↦ Finsupp.single s.val 1) (G := cofactor)
      (fun s ↦ .of_monomial) (last k) (fun s _ ↦ h_lt s) (absurd (mem_univ (last k)))

/-! ### The recursion for alternants -/

/-- Column reduction for a matrix of powers. Let `p` be a monotone family of exponents and `i` a
row. Subtracting from each column `j + 1` the power `x i ^ (p (j + 1) - p j)` times column `j`
keeps the determinant of `(x a ^ p j)`, and turns the entry `x a ^ p (j + 1)` into `x a - x i`
times the sum of `x a ^ k * x i ^ (p (j + 1) - 1 - k)` over `p j ≤ k < p (j + 1)`. -/
lemma _root_.GRHReadable.Matrix.det_pow_eq_det_sub_mul_geom_sum {N : ℕ} (x : Fin (N + 1) → R)
    (i : Fin (N + 1)) (p : Fin (N + 1) → ℕ) (h_mono : ∀ j : Fin N, p j.castSucc ≤ p j.succ) :
    det (of fun a j : Fin (N + 1) ↦ x a ^ p j) =
      det (of fun a : Fin (N + 1) ↦ vecCons (x a ^ p 0) fun j : Fin N ↦ (x a - x i) *
        ∑ k ∈ Ico (p j.castSucc) (p j.succ), x a ^ k * x i ^ (p j.succ - 1 - k)) := by
  refine det_eq_of_forall_col_eq_smul_add_pred (fun j ↦ x i ^ (p j.succ - p j.castSucc))
    (fun _ ↦ rfl) fun a j ↦ ?_
  simp only [of_apply, cons_val_succ, mul_geom_sum₂_Ico _ _ (h_mono j)]
  ring

/-- The branching rule for alternants. Here `alternant x l` for `x : Fin (N + 1) → ℂ` is
`det (x a ^ (l (N - j) + j))` over `0 ≤ a, j ≤ N`, or zero if `l (N + 1) ≠ 0`, and `interlacing l`
is the set of `γ` with `γ k ≤ l k - l (k + 1)` for all `k`, so that `l - γ` interlaces `l`. For
antitone `l` and an index `i`, the alternant of `l` is `(-1) ^ i * ∏ a ≠ i, (x a - x i)` times the
sum, over `γ ∈ interlacing l`, of `x i ^ |γ|` times the alternant of `l - γ` in the other `N`
variables. -/
lemma alternant_succ {N : ℕ} (hl_anti : Antitone l) (i : Fin (N + 1)) (x : Fin (N + 1) → ℂ) :
    alternant x l =
      (-1) ^ i.val * (∏ a : Fin N, (x (i.succAbove a) - x i)) *
        ∑ γ ∈ interlacing l, x i ^ Finsupp.degree γ * alternant (x ∘ i.succAbove) (l - γ) := by
  -- Column `j` has exponent `p j`. Subtract from each column but the first a power of `x i` times
  -- the column before: row `i` becomes `(x i ^ l N, 0, …, 0)` and the entry `(a, j + 1)` becomes
  -- `x a - x i` times a geometric sum. Expand along row `i`, then each geometric sum.
  -- used by `grind` in the bijection below
  have h_beyond {n : ℕ} (hn : N + 1 ≤ n) : l n ≤ l (N + 1) := hl_anti hn
  let p (j : Fin (N + 1)) : ℕ := l j.rev + j
  have h_mono (j : Fin N) : p j.castSucc ≤ p j.succ := add_le_add (hl_anti (by grind)) (by simp)
  rw [alternant, interlacing, det_pow_eq_det_sub_mul_geom_sum x i p h_mono, det_succ_row _ i]
  -- Write both sides as sums over permutations, the left side also over the exponents `g`.
  simp [p, alternant, sum_univ_succ, det_apply', prod_univ_sum, Finset.mul_sum,
    Equiv.prod_comp _ fun a ↦ x (i.succAbove a) - x i, -val_rev, prod_mul_distrib,
    prod_pow_eq_pow_sum]
  rw [univ.sum_comm, ite_sum_zero, ← sum_filter, ← sum_filter]
  -- Both sides are now sums over permutations `σ` of `Fin N`: on the left also over the exponents
  -- `g j` chosen from the geometric sums, on the right also over the interlacing `γ`.
  show ∑ g ∈ Fintype.piFinset (fun j : Fin N ↦ Ico (p j.castSucc) (p j.succ)) with l (N + 1) = 0,
      ∑ σ : Equiv.Perm (Fin N), (-1) ^ (i : ℕ) * x i ^ l N * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((∏ a : Fin N, (x (i.succAbove a) - x i)) * ((∏ j : Fin N, x (i.succAbove (σ j)) ^ g j) *
          x i ^ ∑ j : Fin N, (l (j.succ.rev : ℕ) + (j : ℕ) - g j)))) =
    ∑ γ ∈ interlacing l with l N - γ N = 0,
      ∑ σ : Equiv.Perm (Fin N), ((-1) ^ (i : ℕ) * ∏ a : Fin N, (x (i.succAbove a) - x i)) *
        (x i ^ Finsupp.degree γ * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ j : Fin N, x (i.succAbove (σ j)) ^ (l (j.rev : ℕ) - γ (j.rev : ℕ) + (j : ℕ))))
  -- A choice of one exponent `g j` from each geometric sum is the same as an interlacing `γ` with
  -- `γ N = l N`: the partition `μ = l - γ` has `μ (N - 1 - j) + j = g j`.
  -- (`alternant` of `μ` vanishes unless `μ N = 0`. If `l (N + 1) ≠ 0` there is no such `γ`, and
  -- the left side is zero too.)
  clear h_mono
  let μ (g : Fin N → ℕ) (n : ℕ) : ℕ := if hn : n < N then g (rev ⟨n, hn⟩) - rev ⟨n, hn⟩ else 0
  refine sum_bij' (fun g hg ↦ onFinset (range (N + 1)) (fun n ↦ l n - μ g n) ?support)
    (fun γ _ j ↦ (l - γ) j.rev + j) ?to_mem ?inv_mem ?left_inv ?right_inv ?terms
  case support => grind
  -- the four conditions of the bijection are one computation with `μ`
  case to_mem | inv_mem | left_inv | right_inv =>
    simp [μ, interlacing, le_tsub_iff_left (hl_anti _), -val_rev, Finsupp.le_def]
    grind
  case terms =>
    simp [μ, degree_eq_weight_one, weight_apply, sum_range_succ, sum_range,
      ← rev_bijective.sum_comp (l · - _), -val_rev]
    grind

end New.GL

end Bordering

/-!
## The leading term of a semi-invariant in one row

Throughout, `f` is a Borel semi-invariant and `G * X_x ^ γ` is its leading term in the variables
`X (x, i)` of one row `x`, where `X_x ^ γ` is the monomial of exponent `γ` in these variables.
-/

/-!
## The basis theorem and the character identity

The proof of `New.GL.exists_isStdMinorFamily` is an induction on the number of rows by leading
terms in one row.
-/

section MinorBasis

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.MonomialOrder _root_.Submodule _root_.Finsupp _root_.Nat _root_.Finset.Nat

namespace New.GL

/-- A standard family of fillings `I` for rows coloured by `c` and columns `j` of colour `τ j` and
height `h j`: each `I i` (a `ColouredTableau`) gives column `j` an `h j`-tuple of rows of colour
`τ j`; `minorProduct R (I i)` is the product of the minors on these rows and the first `h j`
columns. -/
structure IsStdMinorFamily {Φ J m ι : Type} [Fintype m] [Fintype J] [Fintype ι]
    {c : m → Φ} {τ : J → Φ} {h : J → ℕ} (I : ι → ColouredTableau c τ h) : Prop where
  /-- Over every commutative ring the products of minors are linearly independent. -/
  linearIndependent (R : Type) [CommRing R] :
    LinearIndependent R fun i : ι ↦ minorProduct R (I i)
  /-- Over every commutative ring the span of the products of minors contains the
  semi-invariants of weight `columnWeight τ h`. -/
  nabla_le_span (R : Type) [CommRing R] :
    nabla R c (columnWeight τ h) ≤ span R (Set.range fun i : ι ↦ minorProduct R (I i))
  /-- If `t` is the only colour and `e` enumerates the rows, then the sum over the fillings of the
  products of the `x a` over their entries `a`, times the alternant of the zero weight, is the
  alternant of the weight `columnWeight τ h (t, ·)`. -/
  character [Subsingleton Φ] (t : Φ) (N : ℕ) (e : Fin N ≃ m) (x : m → ℂ) :
    (∑ i : ι, ∏ j : J, ∏ s : Fin (h j), x (I i j s)) * alternant (x ∘ e) 0 =
      alternant (x ∘ e) fun k : ℕ ↦ columnWeight τ h (t, k)

/-- At each colour `t` the number of columns of height above `k` does not increase with `k`. -/
lemma antitone_columnWeight_curry {Φ J : Type} [Fintype J] (τ : J → Φ) (h : J → ℕ) (t : Φ) :
    Antitone ((columnWeight τ h).curry t) := by
  classical
  have h_count (k : ℕ) : (columnWeight τ h).curry t k = #{j : J | τ j = t ∧ k < h j} := by
    simp [columnWeight, card_filter, ite_and, single_apply]
  intro a b hab
  rw [h_count, h_count]
  -- A column of height above `b` also has height above any `a ≤ b`.
  gcongr

end New.GL

end MinorBasis

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurMatrix
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.Subgroup.FixesLeft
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

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- Over any commutative ring, the polynomial ∏_τ det(y_τ)^{e_τ} is a regular element (not a
zero divisor) of the polynomial ring. -/
lemma isRegular_detPow {e : Φ → ℕ} : IsRegular (detPow R n e) := by
  -- The involution `y ↦ 1 - y` of the polynomial ring (`1` the array of identity matrices) gives
  -- the product of determinants the constant term `1`, so that its image in the power series
  -- ring is not a zero divisor.
  let reflect : MatrixPoly (Σ τ, n τ) R →ₐ[R] MatrixPoly (Σ τ, n τ) R :=
    bind₁ (permArray (fun τ a ↦ rowEquivFin n τ a) - X)
  have h_reflect : Involutive reflect := fun f ↦ by simp [reflect, bind₁_bind₁, permArray]
  have h_inj : Injective ((coeToMvPowerSeries.algHom R).comp reflect) :=
    (coe_injective _ R).comp h_reflect.injective
  rw [isRegular_iff_mem_nonZeroDivisors]
  refine mem_nonZeroDivisors_of_injective h_inj
    (MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff ?_)
  -- The constant coefficient of the image is `1`.
  simp [reflect, map_pow, map_sub, detPow, minor, AlgHom.map_det, Matrix.map, permArray,
    ← Fin.ext_iff, RingHom.map_det, ← diagonal.eq_1]

variable [DecidableEq Φ]

/-! ### Characterisation of Schur matrices and diagonal matrices -/

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in
/-- A family of row types fits itself: no height lies strictly between |n_τ| and |n_τ|. -/
@[simp]
lemma FitsRanks.refl : FitsRanks n n κ := by grind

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
-- module Solutions.GRHReadable.Lib.General.Algebra.AdicCompletion
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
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

open _root_.Ideal _root_.Padic

/-! ### Normed fields over `ℚ_[p]` -/

variable {R : Type*}
  (N : Type*)
  [CommRing R]
  [AddCommGroup N]
  [Module R N]
  {π x y : R}
  {p n : ℕ}
  [Fact p.Prime]
  {F : Type*}
  [NormedField F]
  {S : Type*}
  [CommRing S]

/-! ### Divisibility by powers and adic completeness -/

/-- The operator `(x_j) ↦ (x_j - π x_{j+1})` on sequences in an `R`-module `N`. -/
def shiftDiff (π : R) (x : ℕ → N) (j : ℕ) : N := x j - π • x (j + 1)

lemma shiftDiff_apply (π : R) (u : ℕ → N) (j : ℕ) : shiftDiff N π u j = u j - π • u (j + 1) := rfl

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

open _root_.Ideal _root_.MulSemiringAction _root_.AdicCompletion _root_.IsLocalization _root_.Algebra _root_.Ideal.Algebra _root_.algebraMap

variable (M : Type*) {R : Type*} {S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R]
  [CommRing S] {I : Ideal R} {J : Ideal S} (f : R →+* S) {π : R}

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A R]
  (i : R →+* B) (f : M → B →+* B) (m : M)

/-! ### Actions of a monoid by ring endomorphisms -/

variable {M} [SMul M A]

instance instSMulDistribClass_solutions : SMulDistribClass M R R := ⟨smul_mul'⟩

/-- The `π`-adic completion of a ring `R`: its completion at the principal ideal `(π)`. -/
abbrev PrincipalCompletion.{u} (R : Type u) [CommRing R] (π : R) : Type u :=
  AdicCompletion (span {π}) R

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

/-- An element that is not divisible by every power of `π` is `π ^ n * c` for some `n` and some
`c` not divisible by `π`. -/
lemma exists_eq_pow_mul_of_not_forall_dvd (π x : R) (h : ¬∀ n : ℕ, π ^ n ∣ x) :
    ∃ (n : ℕ) (c : R), x = π ^ n * c ∧ ¬π ∣ c :=
  have h_fin : FiniteMultiplicity π x := FiniteMultiplicity.not_iff_forall.not_right.mpr h
  ⟨multiplicity π x, h_fin.exists_eq_pow_mul_and_not_dvd⟩

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.FiniteFourier
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orthogonality, Fourier inversion and matrix Gauss sums over a finite ring

Finite Fourier analysis on matrices over a finite commutative ring `R`, for a primitive additive
character `ψ` (no multiple `ψ (r * ·)` with `r ≠ 0` is trivial).

* `New.exists_isPrimitive_apply_eq_of_surjective`, `New.exists_primitive_residue_addChar`: a
  character of a ring `F` for which the subring `O` is self-dual induces a primitive character of a
  suitable quotient ring of `O`.
* `New.sum_addChar_dotProduct`, `New.sum_addChar_trace_mul`: orthogonality; the sum of `ψ` along
  a nonzero linear form on vectors or on matrices is `0`.
* `New.Exchange.matrixFourier`, `New.Exchange.matrixFourier_matrixFourier`: the transform
  `ρ ↦ ∑ v, f v * ψ (tr (ρ v))`, not normalised, and its inversion formula.
* `New.exists_sum_smul_addChar_trace_eq`: every function on matrices is a linear combination of
  the characters `y ↦ ψ (tr (y u))`.
* `New.Exchange.exists_matrixFourier_eq_mul_inv_det`: the transform of a function with
  `S (g d) = χ (det g) S d`, for a multiplicative character `χ` (zero off the units) that is
  primitive, `New.Exchange.IsPrimitiveMulChar`, and the modulus of the Gauss sum of `χ ∘ det`.

## Relation to the literature

Known; see `Lib.Weil.TameGaussSum` for sources.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.AddChar _root_.Function

namespace New

variable {R F a N : Type*} [CommRing R]

variable [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]

/-! ### The Fourier transform on matrices -/

variable (χ : MulChar R ℂ) in
/-- The multiplicative character `χ` of the finite ring `R` is primitive: for every `a ≠ 0` some
element `1 + c * a` has `χ`-value different from `0` (so it is a unit) and from `1`. That is,
for no nonzero `a` is `χ` trivial on the units congruent to `1` modulo `a`. -/
def Exchange.IsPrimitiveMulChar : Prop :=
  ∀ a ≠ (0 : R), ∃ c : R, χ (1 + c * a) ≠ 0 ∧ χ (1 + c * a) ≠ 1

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.FourierTransforms
attribute [-instance] _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fourier inversion for periodic functions and decay of Fourier transforms

This file develops Fourier analysis on a compact quotient `B ⧸ B₀` of a topological abelian group,
for a family of characters given in advance. `New.IsContPeriodic B₀ F` says that `F` is continuous
and `B₀`-periodic, and `New.quotMean B₀ F` is its mean over `B ⧸ B₀` for the Haar probability
measure.

## Main definitions and results

* `New.IsDualFamily`: a family `χ i` of characters of `B` trivial on `B₀`, multiplicative in the
  index, that separates the points of `B ⧸ B₀`.
* `New.IsDualFamily.tsum_coeff_eq_quotMean`: the mean of a series of characters with summable
  coefficients.
* `New.IsDualFamily.fourier_inversion`: Fourier inversion, from `New.stone_weierstrass_span`.
* `New.IsDualFamily.eq_zero_of_quotMean_mul_eq_zero`: a periodic function vanishes if its Fourier
  coefficients vanish at the characters that respect its quasi-periods (`New.RespectsQuasiPeriods`).
* `New.exists_pow_mul_norm_fourier_le`: for smooth `c` and `q`, with `c` supported in a compact set
  `K`, for `0 < ‖a‖ ≤ 1` and every `M`, the norm of the Fourier transform of `c · exp (q / a)` at
  `b` is at most a constant times the supremum over `K` of `‖exp (q / a)‖` divided by
  `(‖a‖ * (1 + ‖b‖)) ^ M`.

## Relation to the literature

The results of this file include the Stone–Weierstrass theorem for a monoid of functions, Fourier
inversion on a compact quotient of an abelian group, and the decay of Fourier transforms by
integration by parts.
-/

/-! ## Dual families of characters and Fourier inversion -/

section PeriodicFourier

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.Set _root_.Submodule _root_.Complex _root_.QuotientAddGroup _root_.DFunLike

namespace New

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B]

/-- `IsDualFamily B₀ χ` says that `i ↦ χ i` is an injective homomorphism from `I` to the group of
continuous unitary characters of `B` that are trivial on `B₀`, and that the common kernel of the
`χ i` lies in `B₀`. -/
class IsDualFamily {I : outParam Type*} [AddCommGroup I] (B₀ : AddSubgroup B)
    (χ : outParam (I → B → ℂ)) : Prop where
  /-- Each `χ i` is continuous and periodic under `B₀`. -/
  periodic (i : I) : IsContPeriodic B₀ (χ i)
  /-- `χ i x` is multiplicative in the index `i`. -/
  add_left (i j : I) (x : B) : χ (i + j) x = χ i x * χ j x
  /-- `χ i x` is multiplicative in the argument `x`. -/
  add_right (i : I) (x y : B) : χ i (x + y) = χ i x * χ i y
  /-- The values have absolute value one. -/
  norm_eq_one (i : I) (x : B) : ‖χ i x‖ = 1
  /-- A point at which all the characters are `1` lies in `B₀`. -/
  mem_of_forall_eq_one (x : B) : (∀ i : I, χ i x = 1) → x ∈ B₀
  /-- Only the index `0` can give the trivial character. -/
  eq_zero_of_forall_eq_one (i : I) : (∀ x : B, χ i x = 1) → i = 0

/-- A quasi-period of `F` is a pair `(a, c)` such that `c * F (x + a) = F x` for all `x`.
`RespectsQuasiPeriods ψ F` says that `ψ a = c` for every quasi-period `(a, c)` of `F`. -/
def RespectsQuasiPeriods (ψ F : B → ℂ) : Prop :=
  ∀ (a : B) (c : ℂ), (∀ x : B, c * F (x + a) = F x) → ψ a = c

/-- Stone–Weierstrass for monoids: let `M` be a submonoid of `C(K, ℂ)`, `K` compact, that is
closed under conjugation and separates points (two points at which all `f ∈ M` agree are
equal). Then the linear span of `M` is dense in `C(K, ℂ)`. -/
lemma stone_weierstrass_span {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (M : Submonoid C(K, ℂ)) (h_star : ∀ f ∈ M, star f ∈ M)
    (h_sep : ∀ x y : K, (∀ f ∈ M, f x = f y) → x = y) :
    Dense (span ℂ (M : Set C(K, ℂ)) : Set C(K, ℂ)) := by
  -- The span of `M` is the star subalgebra generated by `M`, as `M` is a monoid closed under
  -- `star`.
  have h_closure : Submonoid.closure (M ∪ star (M : Set C(K, ℂ))) ≤ M :=
    M.closure_le.2 (union_subset le_rfl (star_subset.2 h_star))
  have h_points : (StarAlgebra.adjoin ℂ (M : Set C(K, ℂ))).SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨f, hf, hf_ne⟩ : ∃ f ∈ M, f x ≠ f y := by simpa using mt (h_sep x y) hxy
    exact ⟨f, ⟨f, StarAlgebra.subset_adjoin ℂ _ hf, rfl⟩, hf_ne⟩
  have h_top : (StarAlgebra.adjoin ℂ (M : Set C(K, ℂ))).topologicalClosure = ⊤ :=
    starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ h_points
  intro f
  grw [← h_closure, ← StarAlgebra.adjoin_eq_span]
  simp [← StarSubalgebra.topologicalClosure_coe, h_top]

variable {I : Type*} [AddCommGroup I] {B₀ : AddSubgroup B} {F : B → ℂ} {χ : I → B → ℂ}

namespace IsDualFamily

/-! ### First properties of the characters -/

/-- The characters of a dual family do not vanish, having absolute value one. -/
lemma apply_ne_zero [hχ : IsDualFamily B₀ χ] (i : I) (x : B) : χ i x ≠ 0 := by
  simp [← norm_pos_iff, hχ.norm_eq_one]

lemma zero_apply [hχ : IsDualFamily B₀ χ] (x : B) : χ 0 x = 1 :=
  (left_eq_mul₀ (hχ.apply_ne_zero 0 x)).1 (by simpa using hχ.add_left 0 0 x)

lemma conj_apply [hχ : IsDualFamily B₀ χ] (i : I) (x : B) :
    starRingEnd ℂ (χ i x) = χ (-i) x := by
  rw [← RCLike.inv_eq_conj (hχ.norm_eq_one i x), inv_eq_of_mul_eq_one_left]
  simp [← hχ.add_left, hχ.zero_apply]

/-- The product of a character of a dual family with a continuous `B₀`-periodic function is again
continuous and `B₀`-periodic. -/
lemma isContPeriodic_mul [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) (i : I) :
    IsContPeriodic B₀ fun x : B ↦ χ i x * F x := by
  obtain ⟨hχ_cont, hχ_period⟩ := hχ.periodic i
  obtain ⟨hF_cont, hF_period⟩ := hF
  exact ⟨hχ_cont.mul hF_cont, fun γ hγ x ↦ by simp only [hχ_period γ hγ, hF_period γ hγ]⟩

/-- The characters of a dual family separate the points of `B ⧸ B₀` (evaluated at the chosen
representatives `p.out`, `q.out`). -/
lemma eq_of_forall_apply_out_eq [hχ : IsDualFamily B₀ χ] {p q : B ⧸ B₀}
    (hpq : ∀ i : I, χ i p.out = χ i q.out) : p = q := by
  refine p.out_equiv_out.1 (leftRel_apply.2 (hχ.mem_of_forall_eq_one _ fun i ↦ ?_))
  apply mul_left_cancel₀ (hχ.apply_ne_zero i p.out)
  rw [← hχ.add_right, add_neg_cancel_left, mul_one, hpq]

/-! ### Orthogonality of the characters -/

variable [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)]

/-- Orthogonality: for a dual family `χ` of characters of `B` modulo `B₀`, the mean of `χ i` over
`B ⧸ B₀` is `1` if `i = 0` and `0` otherwise. -/
lemma quotMean_eq_ite [hχ : IsDualFamily B₀ χ] [DecidableEq I] (i : I) :
    quotMean B₀ (χ i) = if i = 0 then 1 else 0 := by
  split_ifs with hi
  · simp [hi, quotMean, hχ.zero_apply]
  · -- The mean `m` satisfies `m * χ i a = m` for all `a`, and `χ i` is not trivial.
    have h_translate (a : B) : quotMean B₀ (χ i) * χ i a = quotMean B₀ (χ i) := by
      simpa [hχ.add_right, quotMean, integral_mul_const] using
        quotMean_translate (hχ.periodic i) a
    by_contra h_ne
    exact hi (hχ.eq_zero_of_forall_eq_one i fun a ↦ (mul_eq_left₀ h_ne).1 (h_translate a))

/-- Let `χ` be a dual family of characters of `B` modulo `B₀` (characters `χ i` trivial on `B₀`,
with `i ↦ χ i` an injective homomorphism, separating `B ⧸ B₀`). For a countable type `ι`, a map
`ξ : ι → I` that vanishes exactly on `S`, and summable coefficients `c`, the mean over `B ⧸ B₀` of
`x ↦ ∑' i, χ (ξ i) x * c i` is the sum of `c` over `S`. -/
lemma tsum_coeff_eq_quotMean [hχ : IsDualFamily B₀ χ] {ι : Type*} {c : ι → ℂ} [Countable ι]
    (ξ : ι → I) {S : Set ι} (hS : ∀ i : ι, ξ i = 0 ↔ i ∈ S) (hc : Summable c) :
    ∑' i : S, c i = quotMean B₀ fun x : B ↦ ∑' i : ι, χ (ξ i) x * c i := by
  classical
  -- Integrate term by term; by orthogonality only the terms with `ξ i = 0` have a nonzero mean.
  have h_term (i : ι) : quotMean B₀ (χ (ξ i)) * c i = S.indicator c i := by
    simp [quotMean_eq_ite, hS, indicator]
  rw [tsum_subtype, quotMean, ← integral_tsum_of_summable_integral_norm]
  · simp only [← h_term, quotMean, integral_mul_const]
  · exact fun i ↦ (hχ.periodic (ξ i)).integrable_out.mul_const (c i)
  · simpa [hχ.norm_eq_one] using hc.norm

/-! ### Fourier coefficients and Fourier inversion -/

/-- Let `χ` be a dual family of characters of `B` modulo `B₀` and `F` continuous and `B₀`-periodic.
Translating `F` by `a` divides its Fourier coefficient (the mean of `χ i * F` over `B ⧸ B₀`) by
`χ i a`. -/
lemma mul_quotMean_translate [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) (i : I) (a : B) :
    χ i a * quotMean B₀ (fun x : B ↦ χ i x * F (x + a)) = quotMean B₀ fun x : B ↦ χ i x * F x := by
  rw [← quotMean_translate (isContPeriodic_mul hF i) a, ← quotMean_const_mul]
  simp only [hχ.add_right, mul_assoc, mul_left_comm (χ i a)]

/-- Fourier inversion for a dual family `χ` of characters of `B` modulo `B₀` (characters `χ i`
trivial on `B₀`, with `i ↦ χ i` an injective homomorphism, separating `B ⧸ B₀`): if `F` is
continuous and `B₀`-periodic and its Fourier coefficients `a i` (the means of `χ i * F` over
`B ⧸ B₀`) are summable, then the series `∑' i, χ (-i) x * a i` has sum `F x` for every `x`. -/
lemma fourier_inversion [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) {a : I → ℂ}
    (ha : Summable a) (h_coef : ∀ i : I, a i = quotMean B₀ fun y : B ↦ χ i y * F y) (x : B) :
    HasSum (fun i : I ↦ χ (-i) x * a i) (F x) := by
  classical
  -- The conjugate characters `c i` on the compact quotient are orthonormal and, by
  -- Stone–Weierstrass, span a dense subspace: a Hilbert basis of `L²`. The `L²` expansion of `F`
  -- converges uniformly, as the coefficients are summable.
  let c : AddChar I C(B ⧸ B₀, ℂ) :=
    { toFun i := star ⟨fun q ↦ χ i q.out, (hχ.periodic i).continuous_out⟩
      map_zero_eq_one' := by simp [ext_iff, hχ.zero_apply]
      map_add_eq_mul' i j := by simp [ext_iff, hχ.add_left] }
  have c_apply (i : I) (q : B ⧸ B₀) : c i q = χ (-i) q.out := hχ.conj_apply i q.out
  let μ : Measure (B ⧸ B₀) := .addHaarMeasure ⊤
  let toL2 : C(B ⧸ B₀, ℂ) →L[ℂ] Lp ℂ 2 μ := toLp 2 μ ℂ
  -- The inner product with `c i` is the Fourier coefficient of index `i`.
  have inner_c (i : I) (f : C(B ⧸ B₀, ℂ)) :
      inner ℂ (toL2 (c i)) (toL2 f) = ∫ q : B ⧸ B₀, χ i q.out * f q ∂μ := by
    simp [toL2, inner_toLp, c_apply, hχ.conj_apply, mul_comm]
  -- The inner product of `c i` and `c j` is the mean of `χ (i - j)`.
  have h_orthonormal : Orthonormal ℂ (toL2 ∘ c) := orthonormal_iff_ite.2 fun i j ↦ by
    simpa [inner_c, c_apply, quotMean, hχ.add_left, μ, add_neg_eq_zero] using
      quotMean_eq_ite (B₀ := B₀) (i + -j)
  have h_dense : Dense (span ℂ (range c) : Set C(B ⧸ B₀, ℂ)) := by
    have star_c (i : I) : c (-i) = star (c i) := by simp [ext_iff, c_apply, hχ.conj_apply]
    have h_separates (p q : B ⧸ B₀) (hpq : ∀ i : I, c i p = c i q) : p = q :=
      hχ.eq_of_forall_apply_out_eq fun i ↦ by simpa [c_apply] using hpq (-i)
    exact stone_weierstrass_span (MonoidHom.mrange c.toMonoidHom)
      (by simpa using fun i ↦ ⟨-i, star_c i⟩) (by simpa using h_separates)
  have h_dense_L2 : ⊤ ≤ (span ℂ (range (toL2 ∘ c))).topologicalClosure := by
    -- The span of the image of `c` is the image of its dense span.
    rw [top_le_iff, ← dense_iff_topologicalClosure_eq_top, range_comp, ← toL2.coe_coe,
      span_image, map_coe]
    exact (toLp_denseRange ℂ μ ℂ (by simp)).dense_image toL2.continuous h_dense
  -- `F` as a function on the quotient; the terms of its Fourier series are `a i • c i`.
  let F' : C(B ⧸ B₀, ℂ) := ⟨fun q ↦ F q.out, hF.continuous_out⟩
  have h_summable : Summable fun i ↦ a i • c i :=
    .of_norm (by simp [c_apply, hχ.norm_eq_one, norm_eq_iSup_norm, ha.norm])
  have h_inner (i : I) : inner ℂ (toL2 (c i)) (toL2 F') = a i := by
    simp [inner_c, h_coef, quotMean, F', μ]
  have h_sum_L2 : HasSum (fun i ↦ toL2 (a i • c i)) (toL2 F') := by
    simpa [HilbertBasis.repr_apply_apply, h_inner] using
      (HilbertBasis.mk h_orthonormal h_dense_L2).hasSum_repr (toL2 F')
  simpa [F', c_apply, (hχ.periodic _).apply_out_mk, hF.apply_out_mk, mul_comm] using
    hasSum_apply (hasSum_of_hasSum_Lp h_summable h_sum_L2) (x : B ⧸ B₀)

/-- Let `χ` be a dual family of characters of `B` modulo `B₀`, and let `F` be continuous and
`B₀`-periodic. Suppose that the Fourier coefficient of `F` at `i` (the mean of `χ i * F` over
`B ⧸ B₀`) is zero whenever `χ i` respects the quasi-periods of `F` (that is, `χ i a = c` whenever
`c * F (x + a) = F x` for all `x`). Then `F = 0`. -/
lemma eq_zero_of_quotMean_mul_eq_zero [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F)
    (h_mean : ∀ i : I, RespectsQuasiPeriods (χ i) F → quotMean B₀ (fun y : B ↦ χ i y * F y) = 0)
    (x : B) : F x = 0 := by
  -- Every Fourier coefficient of `F` vanishes, so `F = 0` by `fourier_inversion`.
  have h_coef (i : I) : 0 = quotMean B₀ fun y ↦ χ i y * F y := by
    -- If the coefficient `m` is nonzero then `χ i` respects each quasi-period `(a, c)` of `F`,
    -- since `χ i a * m = c * m`.
    by_contra h_ne
    suffices h_respects : RespectsQuasiPeriods (χ i) F from h_ne (h_mean i h_respects).symm
    intro a c h_period
    apply mul_right_cancel₀ (Ne.symm h_ne)
    calc χ i a * quotMean B₀ (fun y ↦ χ i y * F y)
      _ = χ i a * quotMean B₀ (fun y ↦ c * (χ i y * F (y + a))) := by
        simp only [mul_left_comm c, h_period]
      _ = c * (χ i a * quotMean B₀ fun y ↦ χ i y * F (y + a)) := by
        rw [quotMean_const_mul, mul_left_comm]
      _ = c * quotMean B₀ fun y ↦ χ i y * F y := by rw [mul_quotMean_translate hF]
  -- So the inversion series of `F` at `x` is the zero series.
  simpa using (fourier_inversion hF summable_zero h_coef x).tsum_eq.symm

end IsDualFamily

end New

end PeriodicFourier

/-!
## Decay of Fourier transforms by integration by parts

The estimate `New.exists_pow_mul_norm_fourier_le` is proved by induction on the order of decay, with
one integration by parts at each step. Two lemmas prepare that step: a lower bound for the factor
by which the integration by parts multiplies the Fourier transform, and the product rule for
`g * exp (h / a)`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.GaussianIntegral
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matrix norm estimates, the Ostrowski–Taussky inequality, and the complex Gaussian integral

This file proves estimates for complex matrices and computes the complex Gaussian integral on
`ι → ℂ`. Here `‖A‖` is the `ℓ²` operator norm. For accretive `A`, the integral of
`exp (-x* A (x - a))` against normalised Lebesgue measure is `(det A)⁻¹`.

## Main definitions and results

* `New.norm_apply_le_l2_opNorm`, `New.l2_opNorm_le_of_apply`: the operator norm bounds the entries,
  and for an `m × n` matrix it is at most `|m| |n|` times a bound for the entries.
* `New.ostrowski_taussky`: the Ostrowski–Taussky inequality, in the form
  `|det H| ≤ 2 ^ card n |det Θ|` when `0 ≤ H ≤ Θ + Θᴴ`.
* `Matrix.IsAccretive`: the matrices `A` with `A + Aᴴ` positive definite. Positive definite matrices
  are accretive (`Matrix.PosDef.isAccretive`), and accretive matrices have nonzero determinant
  (`Matrix.IsAccretive.det_ne_zero`).
* `New.Fock.normalizedVolume`: Lebesgue measure divided by `π ^ card ι`, so that `exp (-|x|²)` has
  integral `1`.
* `New.Fock.map_mulVec_addHaar_eq_smul`, `New.lintegral_eq_norm_det_sq_mul_lintegral_mulVec`: the
  change of variables by an invertible complex matrix `u`, whose real Jacobian is `‖det u‖ ^ 2`.
* `New.Fock.integral_gauss`: if `A` is accretive, the integral of `exp (-x* A (x - a))` is
  `(det A)⁻¹`.

## Relation to the literature

The Ostrowski–Taussky inequality and the complex Gaussian integral are known results.
-/

/-! ## Operator norm, matrix entries and the Ostrowski–Taussky inequality -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype

variable {m n : Type _} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℂ}

/-- If `H` is positive definite and `Θ + Θᴴ - H` is positive semidefinite, then every eigenvalue
`l` of `H⁻¹ (Θ + Θ)` has real part at least `1`. -/
lemma one_le_re_of_mem_roots_charpoly_inv_mul {Θ H : Matrix n n ℂ} (hH : H.PosDef)
    (h_sub : (Θ + Θᴴ - H).PosSemidef) {l : ℂ} (hl : l ∈ (H⁻¹ * (Θ + Θ)).charpoly.roots) :
    1 ≤ l.re := by
  -- For an eigenvector `v`, `l.re * vᴴ H v = vᴴ (Θ + Θᴴ) v ≥ vᴴ H v > 0`.
  obtain ⟨v, hv_ne, hv⟩ : ∃ v : n → ℂ, v ≠ 0 ∧ l • v = (H⁻¹ * (Θ + Θ)) *ᵥ v := by
    simpa [eval_charpoly, ← exists_mulVec_eq_zero_iff, sub_mulVec, sub_eq_zero] using
      Polynomial.isRoot_of_mem_roots hl
  have h_eigen : l • H *ᵥ v = Θ *ᵥ v + Θ *ᵥ v := by
    simp [← mulVec_smul, hv, ← add_mulVec, hH.det_pos.ne']
  obtain ⟨h_pos, h_im⟩ : 0 < (star v ⬝ᵥ H *ᵥ v).re ∧ 0 = (star v ⬝ᵥ H *ᵥ v).im :=
    Complex.pos_iff.1 (hH.dotProduct_mulVec_pos hv_ne)
  have h_re : l.re * (star v ⬝ᵥ H *ᵥ v).re = 2 * (star v ⬝ᵥ Θ *ᵥ v).re := by
    simpa [← h_im, two_mul] using congrArg (fun w : n → ℂ ↦ (star v ⬝ᵥ w).re) h_eigen
  have h_le : (star v ⬝ᵥ H *ᵥ v).re ≤ 2 * (star v ⬝ᵥ Θ *ᵥ v).re := by
    simpa [add_mulVec, sub_mulVec, mulVec_conjTranspose, dotProduct_star, ← dotProduct_mulVec,
      two_mul] using h_sub.re_dotProduct_nonneg v
  exact le_of_mul_le_mul_right (by rwa [one_mul, h_re]) h_pos

/-- Ostrowski–Taussky inequality: if `H` and `Θ + Θᴴ - H` are positive semidefinite complex matrices
indexed by `n`, then `|det H| ≤ 2 ^ card n |det Θ|`. -/
lemma ostrowski_taussky {Θ H : Matrix n n ℂ} (hH : H.PosSemidef)
    (h_sub : (Θ + Θᴴ - H).PosSemidef) : ‖H.det‖ ≤ 2 ^ card n * ‖Θ.det‖ := by
  by_cases h_det : H.det = 0
  · simp [h_det]
  set M : Matrix n n ℂ := H⁻¹ * (Θ + Θ)
  have h_root (l : ℂ) (hl : l ∈ M.charpoly.roots) : 1 ≤ ‖l‖ :=
    (one_le_re_of_mem_roots_charpoly_inv_mul (hH.posDef_iff_det_ne_zero.2 h_det) h_sub hl).trans
      l.re_le_norm
  -- The determinant of `M` is the product of its eigenvalues.
  have h_prod : 1 ≤ ‖M.det‖ := by
    rw [det_eq_prod_roots_charpoly]
    exact Multiset.prod_induction (1 ≤ ‖·‖) _
      (fun a b ha hb ↦ by simpa using one_le_mul_of_one_le_of_one_le ha hb) norm_one.ge h_root
  have h_norm : ‖M.det‖ = 2 ^ card n * ‖Θ.det‖ / ‖H.det‖ := by simp [M, ← two_smul ℂ, field]
  rwa [h_norm, one_le_div (norm_pos_iff.2 h_det)] at h_prod

end New

/-! ## Accretive matrices, normalised measure on `ι → ℂ` and the complex Gaussian integral -/

section GaussianIntegral

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.MatrixOrder _root_.PiLp _root_.CStarAlgebra _root_.NNReal _root_.WithLp

variable {ι : Type _} [Fintype ι] (x : ι → ℂ) {A : Matrix ι ι ℂ}

open _root_.Matrix in
/-- A complex square matrix `A` is (strictly) accretive if `A + Aᴴ` is positive definite. -/
def Matrix.IsAccretive (A : Matrix ι ι ℂ) : Prop := (A + Aᴴ).PosDef

omit [Fintype ι] in
open _root_.Matrix _root_.Matrix.PosDef in
lemma Matrix.PosDef.isAccretive (hA : A.PosDef) : A.IsAccretive := hA.add hA.conjTranspose

open _root_.Matrix in
lemma Matrix.IsAccretive.det_ne_zero [DecidableEq ι]
    (hA : A.IsAccretive) : A.det ≠ 0 := fun h_det ↦ by
  have h_le : ‖(A + Aᴴ).det‖ ≤ 2 ^ Fintype.card ι * ‖A.det‖ :=
    New.ostrowski_taussky hA.posSemidef (by simpa using PosSemidef.zero)
  simp [h_det, hA.det_pos.ne'] at h_le

namespace New.Fock

/-- Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`. -/
noncomputable def normalizedVolume (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  NNReal.pi⁻¹ ^ Fintype.card ι • volume

instance instIsAddHaarMeasureForallComplexNormalizedVolume : (normalizedVolume ι).IsAddHaarMeasure := .nnreal_smul _ (by simp [pi_ne_zero])

/-- The image of an additive Haar measure `μ` on `ι → ℂ` under an invertible complex matrix `u` is
`|det u|⁻² μ`. -/
lemma map_mulVec_addHaar_eq_smul [DecidableEq ι]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {u : Matrix ι ι ℂ} (hu : det u ≠ 0) :
    μ.map (fun x : ι → ℂ ↦ u *ᵥ x) = (ENNReal.ofReal (‖u.det‖ ^ 2))⁻¹ • μ := by
  let f : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) := u.toLin'.restrictScalars ℝ
  -- the real determinant of the complex linear map `u` is `‖det u‖ ^ 2`
  have h_det : LinearMap.det f = ‖u.det‖ ^ 2 := by
    simp [f, LinearMap.det_restrictScalars, Algebra.norm_complex_eq, ← Complex.sq_norm]
  change μ.map f = _
  simp [μ.map_linearMap_addHaar_eq_smul_addHaar, h_det, hu]

lemma star_dotProduct_self_eq_sum : star x ⬝ᵥ x = (∑ i : ι, ‖x i‖ ^ 2 : ℝ) := by
  simp [dotProduct, conj_mul']

lemma star_dotProduct_self_eq_norm_sq : star x ⬝ᵥ x = (‖toLp 2 x‖ : ℂ) ^ 2 := by
  rw [star_dotProduct_self_eq_sum, ← ofReal_pow, norm_sq_eq_of_L2]

/-- The square of the sup norm of `x : ι → ℂ` is at most `x* x = ∑ |x i|²`. -/
lemma norm_sq_le_re_star_dotProduct_self : ‖x‖ ^ 2 ≤ (star x ⬝ᵥ x).re := by
  rw [star_dotProduct_self_eq_norm_sq, ← ofReal_pow, ofReal_re]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (toLp 2 x))

/-- An accretive matrix `A` (that is, `A + Aᴴ` is positive definite) is congruent to a diagonal
matrix whose entries have positive real part. -/
lemma exists_eq_conjTranspose_mul_diagonal_mul [DecidableEq ι] (hA : A.IsAccretive) :
    ∃ (p : GL ι ℂ) (d : ι → ℂ),
      A = (p : Matrix ι ι ℂ)ᴴ * diagonal d * (p : Matrix ι ι ℂ) ∧ ∀ i : ι, 0 < (d i).re := by
  -- Write `A + Aᴴ = Bᴴ B` and diagonalise `H = B⁻ᴴ (Im A) B⁻¹` by a unitary `U`, with real
  -- eigenvalues `λ`. Then `p = U⁻¹ B` and `d = i λ + 1 / 2`.
  obtain ⟨b, hb_unit, hb : A + Aᴴ = star b * b⟩ :=
    isStrictlyPositive_iff_eq_star_mul_self.mp hA.isStrictlyPositive
  lift b to GL ι ℂ using hb_unit with B
  set H : Matrix ι ι ℂ := star (B : Matrix ι ι ℂ)⁻¹ * imaginaryPart A * (B : Matrix ι ι ℂ)⁻¹
  have hH : H.IsHermitian := ((imaginaryPart A).prop.conjugate' B⁻¹).isHermitian
  set U : Matrix ι ι ℂ := ↑hH.eigenvectorUnitary
  have h_spectral : U * diagonal (ofReal ∘ hH.eigenvalues) * star U = H := by
    simpa using hH.spectral_theorem.symm
  let d : ι → ℂ := fun i ↦ I * hH.eigenvalues i + 2⁻¹
  have hd : diagonal d = I • diagonal (ofReal ∘ hH.eigenvalues) + (2⁻¹ : ℂ) • 1 := by
    simp [smul_one_eq_diagonal, ← diagonal_smul, d]
  refine ⟨Unitary.toUnits hH.eigenvectorUnitary⁻¹ * B, d, ?_, by simp [d]⟩
  calc
    A = I • (imaginaryPart A : Matrix ι ι ℂ) + (2⁻¹ : ℂ) • (A + Aᴴ) := by
      rw [imaginaryPart_apply_coe, smul_smul, mul_neg, I_mul_I, neg_neg, star_eq_conjTranspose]
      module
    _ = star (B : Matrix ι ι ℂ) * (I • H + (2⁻¹ : ℂ) • 1) * B := by
      simp [mul_add, add_mul, hb, H, ← mul_assoc, ← star_mul]
    _ = star (B : Matrix ι ι ℂ) * (U * diagonal d * star U) * B := by
      simp [hd, mul_add, add_mul, h_spectral, U]
    _ = _ := by simp [U, star_eq_conjTranspose, mul_assoc]

/-- The complex Gaussian integral in one variable: if `0 < re d`, then `exp (-z̄ d (z - a))` has
integral `π / d` over `ℂ`. -/
lemma integral_cexp_neg_star_mul {d : ℂ} (hd : 0 < d.re) (a : ℂ) :
    ∫ z : ℂ, exp (-(star z * (d * (z - a)))) = Real.pi / d := by
  -- With `z = v 0 + i v 1` the linear part `star z * (d a)` has the coefficients `d a` of `v 0`
  -- and `-i d a` of `v 1`; apply the Gaussian integral on `ℝ²`.
  let c : Fin 2 → ℂ := (d * a) • ![1, -I]
  let g (v : Fin 2 → ℝ) : ℂ := exp (-d * ∑ i : Fin 2, (v i : ℂ) ^ 2 + ∑ i : Fin 2, c i * v i)
  have h_exponent (z : ℂ) : -(star z * (d * (z - a))) =
      -d * ((z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) + (d * a * z.re - I * (d * a) * z.im) := by
    rw [show star z = z.re - z.im * I by simp [Complex.ext_iff]]
    linear_combination (z.re - z.im * I) * d * re_add_im z + d * z.im ^ 2 * I_sq
  have h_coeff : ∑ i : Fin 2, c i ^ 2 = 0 := by simp [c, mul_pow]
  calc
    _ = ∫ z : ℂ, g (measurableEquivPi z) := by
      simp only [h_exponent]
      simp [g, c, sub_eq_add_neg, mul_comm]
    _ = ∫ v : Fin 2 → ℝ, g v := volume_preserving_equiv_pi.integral_comp' g
    _ = Real.pi / d := by
      simpa [h_coeff, g] using GaussianFourier.integral_cexp_neg_mul_sum_add hd c

/-- The complex Gaussian integral: if `A` is accretive (that is, `A + Aᴴ` is positive definite),
then `exp (-x* A (x - a))` has integral `(det A)⁻¹` for `normalizedVolume ι`, Lebesgue measure on
`ι → ℂ` divided by `π ^ card ι`. -/
lemma integral_gauss [DecidableEq ι] (hA : A.IsAccretive) (a : ι → ℂ) :
    ∫ x : ι → ℂ, exp (-(star x ⬝ᵥ A *ᵥ (x - a))) ∂normalizedVolume ι = A.det⁻¹ := by
  -- Write `A = pᴴ diagonal d p`. After the change of variables `y = p x` the integrand is a
  -- product of Gaussians in one variable.
  obtain ⟨p, d, rfl, hd⟩ := exists_eq_conjTranspose_mul_diagonal_mul hA
  set P : Matrix ι ι ℂ := (p : Matrix ι ι ℂ)
  let g (i : ι) (z : ℂ) : ℂ := exp (-(star z * (d i * (z - (P *ᵥ a) i))))
  have h_form (x : ι → ℂ) :
      exp (-(star x ⬝ᵥ (Pᴴ * diagonal d * P) *ᵥ (x - a))) = ∏ i : ι, g i ((P *ᵥ x) i) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← star_mulVec_dotProduct, mulVec_sub]
    simp [g, dotProduct, mulVec_diagonal, ← exp_sum]
  have h_prod : ∫ y : ι → ℂ, ∏ i : ι, g i (y i) = ∏ i : ι, Real.pi / d i := by
    simp only [integral_fintype_prod_volume_eq_prod g, g, integral_cexp_neg_star_mul (hd _)]
  have h_det : (Pᴴ * diagonal d * P).det = ‖P.det‖ ^ 2 * ∏ i : ι, d i := by
    simp [← mul_conj', mul_comm, mul_left_comm]
  calc
    _ = ∫ y : ι → ℂ, ∏ i : ι, g i (y i) ∂(normalizedVolume ι).map (fun x : ι → ℂ ↦ P *ᵥ x) := by
      rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)), funext h_form]
    _ = (‖P.det‖ ^ 2 * Real.pi ^ Fintype.card ι)⁻¹ * ∏ i : ι, Real.pi / d i := by
      rw [map_mulVec_addHaar_eq_smul p.det_ne_zero]
      simp [normalizedVolume, P, h_prod, NNReal.smul_def, field]
    _ = (Pᴴ * diagonal d * P).det⁻¹ := by simp [h_det, field]

end New.Fock

end GaussianIntegral
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.BesselGroups
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.Subgroup.FixesLeft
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

/-- The shape of a hermitian space with ϱ hyperbolic planes, a summand X₀ and a vector z: the
number ϱ, a finite index set κ for X₀, and one index k₀ in κ. -/
structure Shape where
  /-- The number ϱ of hyperbolic planes. -/
  ϱ : ℕ
  /-- The index set of a basis of X₀. -/
  κ : Type
  /-- The instance that κ is finite. -/
  [fintypeIndex : Fintype κ]
  [decEqIndex : DecidableEq κ]
  /-- A distinguished index in κ. -/
  k₀ : κ

attribute [instance] Shape.fintypeIndex Shape.decEqIndex

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S : Type*} [Fintype S]
  {a b c : S → Type} (A : ∀ s : S, Matrix (a s) (b s) R)
  {R' : Type*} [CommRing R'] (φ : R →+* R')

/-! ### Tensor products of matrices and a character -/

/-! ### The basis, its levels, the form and the frame -/

/-- The index set made of ϱ indices, a middle set μ, and ϱ further indices, as a disjoint union. -/
abbrev SplitIndex (ϱ : ℕ) (μ : Type) : Type := Fin ϱ ⊕ μ ⊕ Fin ϱ

/-- The index set of a basis of X₀ ⊕ ⟨z⟩: the indices κ of X₀ and one more index for z. -/
abbrev Shape.MiddleIndex : Type := 𝔰.κ ⊕ Unit

/-- The index set of the basis e₁, …, e_ϱ, x_i (i in κ), z, e*₁, …, e*_ϱ, whose middle block is κ
plus one point. -/
abbrev Shape.BesselIndex : Type := SplitIndex 𝔰.ϱ 𝔰.MiddleIndex

/-- The index of z in the basis of the whole space. -/
abbrev Shape.z : 𝔰.BesselIndex := Sum.inr (Sum.inl (Sum.inr ()))

/-- The last position in the frame (e_1, …, e_ϱ, z), that of z. -/
abbrev Shape.top : Fin (𝔰.ϱ + 1) := last 𝔰.ϱ

/-- The square matrices over R indexed by `New.Shape.MiddleIndex`, used as Gram matrices on
X₀ ⊕ ⟨z⟩. -/
abbrev Shape.Form (R : Type*) : Type _ := Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R

/-- The natural-number level of a basis index: i for index i of the first block, ϱ on the middle
block, 2ϱ−i for index i of the last block. -/
def BesselIndex.level {ϱ : ℕ} {μ : Type} : SplitIndex ϱ μ → ℕ :=
  (fun a ↦ a) ⊕ᵥ ((fun _ ↦ ϱ) ⊕ᵥ fun a ↦ 2 * ϱ - a)

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α] (lev : n → α)

/-- The index of the basis vector e*_a, in the last of the three blocks. -/
@[match_pattern]
abbrev eStar {μ : Type} {ϱ : ℕ} (a : Fin ϱ) : SplitIndex ϱ μ := Sum.inr (Sum.inr a)

/-- The Gram matrix of hyperbolic planes indexed by σ plus the form T: identity blocks pair the
two copies of σ, and T is the middle block. -/
abbrev Floors.hyperbolicGram {μ : Type*} (σ : Type*) [DecidableEq σ] (T : Matrix μ μ R) :
    Matrix (σ ⊕ μ ⊕ σ) (σ ⊕ μ ⊕ σ) R :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (T.fromBlocks 0 0 0)

/-- The indices of the frame (e₁, …, e_ϱ, z) among the basis indices. -/
def Shape.besselFrame : Fin (𝔰.ϱ + 1) → 𝔰.BesselIndex := snoc Sum.inl 𝔰.z

/-- For N in R, the diagonal matrix on κ plus one point with entries 1 on κ and −N at the extra
point. -/
def Shape.middleGram (N : R) : 𝔰.Form R := fromBlocks 1 0 0 (of fun _ _ ↦ -N)

variable {𝔰} (T : 𝔰.Form R)

/-- The Gram matrix of ϱ hyperbolic planes and a middle space with Gram matrix T: identity
blocks pair the first and last ϱ indices, T is the middle block, all else is zero. -/
def Shape.Form.splitGram : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R := Floors.hyperbolicGram (Fin 𝔰.ϱ) T

/-! ### Block triangular groups -/

/-- The subgroup of GL_n(R) of matrices that are block upper triangular for the level function
lev. -/
def parabolic : Subgroup (GL n R) where
  carrier := {g : GL n R | g.val.BlockTriangular lev}
  mul_mem' := BlockTriangular.mul
  one_mem' := blockTriangular_one
  inv_mem' := by simp_all [blockTriangular_inv_of_blockTriangular]

open scoped _root_.Classical in
/-- Let r be a relation on the indices such that r i j implies r i k or r k j for every k. This is
the group of invertible matrices over R that agree with the identity matrix at every entry (i, j)
with r i j. -/
def agreeWithOneOn (r : n → n → Prop) (R : Type*) [CommRing R]
    (h_split : ∀ i k j : n, r i j → r i k ∨ r k j) : Subgroup (GL n R) :=
  Subgroup.ofDiv {u : GL n R | ∀ i j : n, r i j → u i j = (1 : Matrix n n R) i j} ⟨1, by simp⟩ <| by
    -- Compare `(x * y⁻¹) i j` with `(y * y⁻¹) i j` term by term. If `r i k` then `x i k = y i k`;
    -- otherwise `y⁻¹ k j = 0`, as `y` is block triangular for the level function that is `0` where
    -- `r i ·` holds and `1` elsewhere.
    intro x hx y hy i j hij
    have hy_inv : y⁻¹ ∈ parabolic fun k : n ↦ if r i k then 0 else 1 := by
      refine (parabolic _).inv_mem fun a b hab ↦ ?_
      obtain ⟨hib, hia⟩ : r i b ∧ ¬ r i a := by grind
      have hab_ne : a ≠ b := fun h_eq ↦ hia (by rwa [h_eq])
      exact (hy a b ((h_split i a b hib).resolve_left hia)).trans (one_apply_ne hab_ne)
    have h_term : ∀ k : n, x.val i k * y⁻¹.val k j = y.val i k * y⁻¹.val k j := fun k ↦ by
      by_cases hik : r i k
      · rw [hx i k hik, hy i k hik]
      · have h_zero : y⁻¹.val k j = 0 := hy_inv (by simp [hik, hij])
        rw [h_zero, mul_zero, mul_zero]
    calc (x.val * y⁻¹.val) i j = ∑ k : n, y.val i k * y⁻¹.val k j :=
          sum_congr rfl fun k _ ↦ h_term k
      _ = (y.val * y⁻¹.val) i j := rfl
      _ = (1 : Matrix n n R) i j := by rw [y.mul_inv]

/-- The group of block upper triangular matrices all of whose diagonal blocks are the identity. -/
abbrev unitriangular (R : Type*) [CommRing R] : Subgroup (GL n R) :=
  agreeWithOneOn (fun i j : n ↦ lev i ≥ lev j) R fun i k _ hij ↦
    (le_total (lev k) (lev i)).imp_right hij.trans

/-- A matrix lies in `agreeWithOneOn r R h_split` exactly when it agrees with the identity matrix
at every entry (a, b) with r a b. -/
lemma mem_agreeWithOneOn {r : n → n → Prop} {h_split : ∀ i k j : n, r i j → r i k ∨ r k j}
    {x : GL n R} :
    x ∈ agreeWithOneOn r R h_split ↔ ∀ a b : n, r a b → x a b = (1 : Matrix n n R) a b := .rfl

attribute [simp] mem_agreeWithOneOn

/-! ### Minors, diagonal scalings, frame matrices and the unitary group -/

variable [StarRing R] (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R)

/-- The (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f with its image under γ,
where h is the form `New.Shape.Form.splitGram T`. -/
def Shape.Form.frameGram : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  (T.splitGram * γ).submatrix 𝔰.besselFrame 𝔰.besselFrame

variable {T}

/-! ### The Bessel groups, Levi and parahoric subgroups -/

export Shape (besselFrame middleGram)

export Shape.Form (splitGram frameGram )

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermitianMatrices
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.Subgroup.FixesLeft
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

/-- The principal minor of the complex matrix `y` on the set of indices satisfying `p`. -/
noncomputable def principalMinor (y : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] : ℂ :=
  (toSquareBlockProp y p).det

variable {x b : Matrix n n ℂ}
  {p : n → Prop}
  [DecidablePred p]
  {ε : n → ℤˣ}

-- lets `aesop` reduce an equality of two determinants to an equality of the two matrices
attribute [local aesop 1%] congr

/-! ### Principal minors as determinants -/

/-- A principal minor is a full determinant: with `D` the diagonal projection onto the indices
satisfying `p`, the matrix `1 - D * (1 - x)` has the rows of `x` on `p` and the rows of `1` off
`p`, and its determinant is the principal minor of `x` on `p`. -/
@[local simp low]
theorem principalMinor_eq_det :
    principalMinor x p = (1 - diagonal (fun i : n ↦ if p i then 1 else 0) * (1 - x)).det := by
  -- The matrix is block triangular, with diagonal blocks the block of `x` on `p` and `1`.
  set A : Matrix n n ℂ := 1 - diagonal (fun i ↦ if p i then 1 else 0) * (1 - x) with hA
  have h_tri (i : n) (hi : ¬p i) (j : n) (hj : p j) : A i j = 0 := by
    aesop (add simp Matrix.one_apply)
  have h_on : A.toSquareBlockProp p = x.toSquareBlockProp p := by aesop
  have h_off : A.toSquareBlockProp (¬p ·) = 1 := by
    aesop (add simp [Matrix.one_apply, toSquareBlockProp])
  simp [twoBlockTriangular_det A p h_tri, h_on, h_off, principalMinor]

/-- A principal minor of the block diagonal matrix with blocks `u τ` is the product over `τ` of the
principal minors of `u τ` on the indices `i` for which `(τ, i)` satisfies `p`. -/
@[simp]
theorem principalMinor_blockDiagonal (u : m → Matrix n n ℂ) (p : m × n → Prop) [DecidablePred p] :
    principalMinor ((blockDiagonal u).submatrix Prod.swap Prod.swap) p =
      ∏ τ : m, principalMinor (u τ) fun i : n ↦ p (τ, i) := by
  -- by `principalMinor_eq_det` all minors are determinants; the left matrix is block diagonal
  simp only [principalMinor_eq_det]
  rw [← det_blockDiagonal, ← det_reindex_self (.prodComm m n)]
  congr 1
  aesop (add simp [Matrix.one_apply, blockDiagonal_apply, Matrix.ext_iff.symm])

@[fun_prop]
theorem continuous_principalMinor : Continuous fun y : Matrix n n ℂ ↦ principalMinor y p := by
  simp only [principalMinor_eq_det]
  fun_prop

/-! ### Special cases, products and reindexing -/

theorem principalMinor_of_forall (hp : ∀ i : n, p i) : principalMinor x p = x.det := by
  simp [principalMinor_eq_det, hp]

theorem DiscreteSeries.principalMinor_of_forall_not (hp : ∀ i : n, ¬p i) :
    principalMinor x p = 1 := by
  simp [principalMinor_eq_det, hp]

@[simp]
theorem principalMinor_one : principalMinor 1 p = 1 := by simp

@[simp]
theorem principalMinor_transpose : principalMinor xᵀ p = principalMinor x p := det_transpose _

@[simp]
theorem principalMinor_conjTranspose : principalMinor xᴴ p = conj (principalMinor x p) :=
  det_conjTranspose _

/-- Suppose `x i j * b j k` has a zero factor whenever `i`, `k` satisfy `p` and `j` does not. This
holds, for instance, when `x i j = 0` whenever `i` satisfies `p` and `j` does not. It also holds
when `b j k = 0` whenever `j` does not satisfy `p` and `k` does. Then the principal minor on `p` of
`x * b` is the product of those of `x` and `b`. -/
theorem principalMinor_mul (h_zero : ∀ i j k : n, p i → ¬p j → p k → x i j = 0 ∨ b j k = 0) :
    principalMinor (x * b) p = principalMinor x p * principalMinor b p := by
  -- the block of `x * b` on `p` is the product of the blocks plus a cross term, zero by `h_zero`
  have h_cross : x.toBlock p (¬p ·) * b.toBlock (¬p ·) p = 0 := by
    aesop (add simp [mul_apply, Matrix.ext_iff.symm]) (add simp sum_eq_zero)
  simp [principalMinor, toBlock_mul_eq_add p p, ← det_mul, h_cross, toSquareBlockProp]

/-! ### Indefinite unitary groups, and the bound for the determinant -/

end New

end PrincipalMinors

namespace New

/-!
## Hermitian involutions and coordinates on skew-hermitian matrices

* `New.skewOfReal`, `New.skewCoords`: real coordinates on skew-hermitian matrices. The `n²`
  coordinates are held in a real `n × n` matrix.
-/

section HermitianInvolution

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex

variable {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) (ε : n → ℤˣ)

/-- The complex matrix J is a hermitian involution: J* = J and J² = 1. -/
class IsHermitianInvolution where
  /-- The matrix `J` is hermitian. -/
  isHermitian : J.IsHermitian
  /-- The matrix `J` is an involution: `J² = 1`. -/
  mul_self : J * J = 1

instance instIsHermitianInvolutionOfNatMatrixComplex : IsHermitianInvolution (n := n) 1 where
  isHermitian := by simp
  mul_self := by simp

theorem IsHermitianInvolution.det_ne_zero [IsHermitianInvolution J] : J.det ≠ 0 :=
  det_ne_zero_of_left_inverse mul_self

/-- The skew-hermitian matrix `x` with real coordinates `y`: its entries are `I * y a a` on the
diagonal and `((1 + I) * y a b - (1 - I) * y b a) / √2` off it. The factor `√2` makes
`(y a b, y b a)` an orthogonal change of `(Re x a b, Im x a b)`, so Lebesgue measure in `y` is
Lebesgue measure in `Im x a a` and `Re x a b`, `Im x a b` for one of each pair `(a, b)`, `(b, a)`,
`a ≠ b`. -/
noncomputable def skewOfReal : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℂ where
  toFun y := of fun a b ↦ ((1 + I) * y a b - (1 - I) * y b a) / if a = b then 2 else √2
  map_add' := by
    simp [funext_iff]
    grind
  map_smul' := by
    simp [funext_iff]
    grind

/-- The real coordinates of a complex matrix `x`: the entries `Re x a b + Im x a b`, divided by `√2`
off the diagonal. It is a left inverse of `New.skewOfReal`, and a two-sided one on skew-hermitian
`x`. -/
noncomputable def skewCoords : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℝ where
  toFun x := of fun a b ↦ ((x a b).re + (x a b).im) / if a = b then 1 else √2
  map_add' := by
    simp [funext_iff]
    grind
  map_smul' := by
    simp [funext_iff]
    grind

end HermitianInvolution

/-!
## Norms and determinants in the unitary group of a hermitian involution

* `New.U.norm_det`: the determinant of `g` in `New.U J` has absolute value `1`.
-/

section UnitaryNorm

open _root_.GRHReadable.Matrix _root_.Matrix _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.IsHermitianInvolution

variable {n : Type*}
  [Fintype n]
  [DecidableEq n]
  {J : Matrix n n ℂ}
  [IsHermitianInvolution (n := n) J]

theorem IsHermitianInvolution.isUnit : IsUnit J := .of_mul_eq_one _ mul_self

end UnitaryNorm

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.IntegralOperators
attribute [-instance] _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Product measures, layer cake bounds, cocompact subgroups and L² bounds of integral operators

This file rearranges the coordinates of finite powers of a σ-finite measure space, bounds integrals
of negative powers under polynomial volume growth by a layer cake argument, shows that continuous
functions on a group G that are left invariant under a cocompact subgroup Γ are integrable for
finite measures on G, and passes L² bounds of integral operators with measurable, integrable kernels
to finite products. It also contains Tonelli's theorem for finite products, products of cocompact
subgroups, and two small constructions, `New.padTuple` and `New.unitOrOne`.

Among the imported notions in the statements are `Subgroup.FixesLeft Γ F`, meaning `F (γ g) = F g`
for `γ ∈ Γ`, and the following.

* `Subgroup.IsCocompact Γ`: some compact set `C ⊆ G` meets every orbit `Γg`.

## Main definitions and results

* `New.lintegral_rpow_neg_le_of_measure_sublevel_le`: if the sublevel sets `{u ≤ R}` of a measurable
  function `u ≥ 1` have measure at most `(K R^e)^d V`, with `K ≥ 0`, then the integral of `u^(-A)`
  has an explicit bound for `A > e d`. The measure is arbitrary, so the result also bounds sums
  (counting measure). For finite `V`, `New.integrable_rpow_neg_of_measure_sublevel_le` and
  `New.integral_rpow_neg_le_of_measure_sublevel_le` are the forms for the Bochner integral;
  `New.DiscreteSeries.integral_rpow_neg_le_of_measure_le` joins them.
* `New.integrable_of_isCocompact`: continuous left Γ-invariant functions are integrable for finite
  measures on G.
* `New.IsL2Contraction`: a finite family of kernels defines an operator of norm at most one between
  two `L²` spaces, tested on bounded measurable functions. By `New.IsL2Contraction.pi`, the bound
  passes to the product of finitely many such families, for σ-finite measures and measurable kernels
  that are integrable in the last variable.
-/

/-! ## Regrouping, currying and flipping coordinates of product measures -/

section ProductMeasure

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Sigma

variable {Y ι κ : Type*} {α : Type*} {n : ι → Type*} [Fintype Y] [Fintype ι] [Fintype κ]
  [∀ i : ι, Fintype (n i)] [MeasureSpace α] [SigmaFinite (volume : Measure α)]

/-- For a bijection `e` from the disjoint union of the finite types `n i` onto `Y`, the regrouping
map `α^Y → ∏ i, α^(n i)`, `x ↦ (x (e ⟨i, j⟩))_{i, j}`, preserves the product volume measures. -/
lemma New.measurePreserving_sigma (e : Sigma n ≃ Y) :
    MeasurePreserving fun (x : Y → α) (i : ι) (j : n i) ↦ x (e ⟨i, j⟩) := by
  -- The map is reindexing along `e` followed by currying, which preserves the volumes of boxes.
  have h_uncurry :
      MeasurePreserving (MeasurableEquiv.piCurry fun (i : ι) (_ : n i) ↦ α).symm := by
    refine ⟨by fun_prop, .symm (Measure.pi_eq fun s _ ↦ ?_)⟩
    have h_box : (uncurry : ((i : ι) → n i → α) → Sigma n → α) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : ι ↦ Set.univ.pi fun j : n i ↦ s ⟨i, j⟩ :=
      Set.ext fun x ↦ by simp [Sigma.forall, uncurry]
    rw [MeasurableEquiv.map_apply, MeasurableEquiv.coe_piCurry_symm, h_box]
    simp only [volume_pi_pi, Fintype.prod_sigma]
  exact h_uncurry.symm.comp (volume_measurePreserving_piCongrLeft (fun _ : Y ↦ α) e).symm

/-- Currying, `α^(ι × κ) → (α^κ)^ι`, preserves the product volume measures. -/
lemma New.measurePreserving_curry : MeasurePreserving (MeasurableEquiv.curry ι κ α) :=
  measurePreserving_sigma (.sigmaEquivProd ι κ)

end ProductMeasure

/-! ## A layer cake bound for negative powers -/

/-! ## Cocompact subgroups -/

/-! ## Tonelli for products, L² contractions, padded tuples and units -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.EmbeddingsAndDifferent
attribute [-instance] _root_.GRHReadable.New.instSMulDistribClass_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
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

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/

section Embeddings

open _root_.NumberField _root_.Polynomial _root_.NumberField.ComplexEmbedding _root_.NumberField.InfinitePlace _root_.GRHReadable.Finset _root_.Finset _root_.NumberField.IsTotallyComplex

namespace New.Variety

@[simp, grind]
lemma conjugate_ne_self {E : Type*} [Field E] [IsTotallyComplex E] (σ : E →+* ℂ) :
    conjugate σ ≠ σ :=
  complexEmbedding_not_isReal _

end New.Variety

end Embeddings
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.FrobeniusOrbits
attribute [-instance] _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.New end GRHReadable.New
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frobenius orbits of roots over finite fields and residue fields at self-conjugate places

This file collects arithmetic lemmas on finite fields and on finite places of a CM field `E`. For
`P` irreducible over a finite field with `q` elements and a root `x` of `P` in an extension `K`, the
roots of `P` in `K` are the Frobenius conjugates `x^(q^i)`, `i < deg P`. For a CM field `E` with a
primitive root of unity of order `5040`, a place fixed by conjugation has a norm that is a square,
so places of prime norm are split. The file also contains two summation lemmas.

* `New.FinPlace E`: the finite places `w` of `E`, that is, the nonzero primes of `𝓞 E`; `star w` is
  the complex conjugate of `w`.
* `w.q`: the norm of `w`, that is, the number of elements of its residue field.
* `w.IsSplit`: the statement `star w ≠ w`.

## Main definitions and results

* `New.card_selfAdjoint`: the size of a finite field with an involution that moves `√-1`.
* `New.two_notMem_of_star_eq`: if `E` contains an integer of trace `1` and even norm over its
  maximal real subfield, a place with `star w = w` does not lie above `2`;
  `New.HasPrimitiveRoot5040.isSplit_of_two_mem` is the case of the hypothesis
  `New.HasPrimitiveRoot5040 E`.
* `New.exists_sq_eq_q_of_star_eq`: if moreover `E` contains `√-1`, such a place has norm
  `w.q = r ^ 2` with `r % 4 = 3`; `New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert` is the case
  of the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.finite_prime_q_star_eq`, `New.isSplit_of_q_prime`: all but finitely many places of prime norm
  are moved by the conjugation, and all of them under the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.root_pow_card_pow_eq_self_iff`, `New.root_pow_card_pow_eq_iff_modEq`: `x^(q^n) = x` iff
  `deg P ∣ n`, and `x^(q^a) = x^(q^b)` iff `a ≡ b` modulo `deg P`.
* `New.aroots_eq_frobenius_orbit`, `New.aroots_pow_eq_frobenius_orbit`: with multiplicity, the roots
  of `P` in `K` are the `x^(q^i)` for `i < deg P`, and the roots of `P^j` are the `x^(q^i)` for
  `i < deg (P^j)`.

## Relation to the literature

Known: standard facts on finite fields and on residue fields of CM fields.
-/

/-! ## Integer powers with a sum as exponent -/

/-!
## Residue fields at self-conjugate places of a CM field

A count of the fixed points of an involution of a finite field, applied to the residue fields at
the finite places of a CM field `E` fixed by complex conjugation. If `E` has a primitive root of
unity of order `5040`, its integers contain a square root `i` of `-1` with `star i = -i`, and an `ω`
with `ω + star ω = 1` and `ω * star ω` even.
-/

section InertResidue

open _root_.Nat _root_.NumberField _root_.GRHReadable.New _root_.FiniteField _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.selfAdjoint

/-- A finite field with an involution that moves a square root of `-1` has `r ^ 2` elements,
where `r`, the number of fixed points, is `3` modulo `4`. -/
lemma New.card_selfAdjoint {k : Type*} [Field k] [StarRing k] [Finite k] {i : k}
    (hi_sq : i * i = -1) (hi_moved : star i ≠ i) :
    Nat.card (selfAdjoint k) ^ 2 = Nat.card k ∧ Nat.card (selfAdjoint k) % 4 = 3 := by
  -- `star i` is a square root of `-1` other than `i`, so it is `-i`, and `-i ≠ i` gives `2 ≠ 0`.
  have h_star : star i = -i := by grind [star_mul, star_neg, star_one, mul_self_eq_mul_self_iff]
  have h_two : (2 : k) ≠ 0 := by grind
  constructor
  · -- `(x, y) ↦ (x - i * y) / 2` is a bijection from pairs of fixed points onto `k`;
    -- its inverse sends `z` to the traces of `z` and of `i * z`.
    rw [sq, ← card_prod]
    refine card_congr
      { toFun := fun (x, y) ↦ (x - i * y) / 2
        invFun z := (⟨z + star z, .add_star_self z⟩, ⟨i * z + star (i * z), .add_star_self _⟩)
        left_inv := ?_
        right_inv z := by grind [star_mul'] }
    rintro ⟨⟨x, hx : star x = x⟩, ⟨y, hy : star y = y⟩⟩
    have h_conj : star ((x - i * y) / 2) = (x + i * y) / 2 := by simp [hx, hy, h_star]
    simp only [Prod.mk.injEq, Subtype.ext_iff]
    grind [star_mul']
  · -- `-1` is not a square in the field of fixed points: its square roots `±i` are moved.
    cases nonempty_fintype (selfAdjoint k)
    have h_not_square : ¬IsSquare (-1 : selfAdjoint k) := by
      rintro ⟨⟨x, hx : star x = x⟩, hx_sq⟩
      have hx_eq : x * x = i * i := by simpa [hi_sq, Subtype.ext_iff] using hx_sq.symm
      grind [mul_self_eq_mul_self_iff, star_neg]
    rwa [isSquare_neg_one_iff, not_not, Fintype.card_eq_nat_card] at h_not_square

end InertResidue

/-! ## Frobenius on the roots of polynomials over a finite field -/

/-! ## Sums over `ℤ/N` for `N` prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.ImaginaryQuadraticField
attribute [-instance] _root_.GRHReadable.New.instSMulDistribClass_solutions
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

open _root_.NumberField _root_.Complex _root_.Polynomial _root_.NumberField.InfinitePlace _root_.Module _root_.IntermediateField _root_.AddChar

namespace New

variable (d : ℕ)

/-! ### The field `K = ℚ(√-d)` -/

/-- The subfield K = ℚ(i√d) of ℂ. -/
def QuadField : IntermediateField ℚ ℂ := ℚ⟮I * √d⟯

namespace QuadField

/-- The generator √−d = i√d of K = ℚ(i√d). -/
@[simps! coe]
def sqrtNegD : QuadField d := AdjoinSimple.gen ℚ (I * √d)

@[local simp]
lemma sqrtNegD_sq : sqrtNegD d ^ 2 = -d := by
  ext
  simp [mul_pow, ← ofReal_pow]

lemma isIntegral_I_mul_sqrt : IsIntegral ℚ (I * (√d : ℂ)) :=
  .of_pow two_pos (by simp [isIntegral_natCast, mul_pow, ← ofReal_pow])

instance instNumberFieldSubtypeComplexMemIntermediateFieldRat : NumberField (QuadField d) where
  to_finiteDimensional := adjoin.finiteDimensional (isIntegral_I_mul_sqrt d)

variable [h : Fact (d % 4 = 3)]

instance instNeZeroNat : NeZero d := ⟨by grind [Fact]⟩

/-- For `d ≡ 3 mod 4`, the minimal polynomial of `i√d` over `ℚ` is `X ^ 2 + d`. -/
lemma minpoly_I_mul_sqrt : X ^ 2 - C (-d : ℚ) = minpoly ℚ (I * (√d : ℂ)) := by
  have h_irred : Irreducible (X ^ 2 - C (-d : ℚ)) := by
    -- `-d` is negative, hence not a square in `ℚ`
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb ↦ ?_
    simpa [hb, NeZero.ne] using sq_nonneg b
  exact minpoly.eq_of_irreducible_of_monic h_irred (by simp [mul_pow, ← ofReal_pow]) (by monicity!)

/-- For `d ≡ 3 mod 4`, the field `K = ℚ(√-d)` has degree `2` over `ℚ`. -/
lemma finrank_eq_two : finrank ℚ (QuadField d) = 2 := by
  rw [QuadField, adjoin.finrank (isIntegral_I_mul_sqrt d), ← minpoly_I_mul_sqrt]
  compute_degree!

instance instIsTotallyComplexSubtypeComplexMemIntermediateFieldRat : IsTotallyComplex (QuadField d) := by
  -- a real embedding would give `-d` a real square root
  refine ⟨fun w ↦ not_isReal_iff_isComplex.mp fun hw ↦ ?_⟩
  simpa [← map_pow, NeZero.ne] using sq_nonneg (embedding_of_isReal hw (sqrtNegD d))

open _root_.Subalgebra _root_.Int _root_.Algebra _root_.Ideal _root_.NumberField.Ideal _root_.ZMod

/-- For `d ≡ 3 mod 4`, `4` divides `d + 1`. -/
@[simp]
lemma four_dvd_d_add_one : 4 ∣ d + 1 := by grind [Fact]

instance instIsQuadraticExtensionRatSubtypeComplexMemIntermediateField : IsQuadraticExtension ℚ (QuadField d) := ⟨finrank_eq_two d⟩

/-! ### The ring of integers of `K` -/

end QuadField

end New

end QuadField

/-! ## Residue degrees, Frobenius, and 2-adic lifting the exponent -/

/-! ## Decomposition of rational primes in K -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Topology
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Open subgroups, a tube lemma, and procyclic images of ℓ-adic characters

This file collects auxiliary facts from topology and algebra. It characterises congruence modulo a
principal ideal `(a)` by divisibility of the difference by `a`.

## Main definitions and results

* `IsCompact.eventually_forall_mem`: a form of the tube lemma for a jointly continuous map of two
  variables, with the continuity hypothesis discharged by `fun_prop` by default.
* `New.Selmer.exists_procyclic_generator`: a continuous character of a compact group with values in
  1 + 4ℤ_ℓ has procyclic image.
* `MonoidHom.IsGeneratorModKer`: an element generates a topological group modulo the kernel of a
  homomorphism; `New.Selmer.exists_isGeneratorModKer` gives one for such a character of a profinite
  group.
-/

/-! ## Open subgroups, a tube lemma, and congruence modulo a principal ideal -/

open _root_.Subgroup in
/-- The subgroup U of G is an open subset of G. -/
@[to_additive AddSubgroup.IsOpen]
protected abbrev Subgroup.IsOpen {G : Type*} [Group G] [TopologicalSpace G] (U : Subgroup G) :
    Prop := IsOpen (X := G) U

open _root_.IsCompact in
/-- Tube lemma for a jointly continuous f: if W is a neighbourhood of f(x₀, y) for each y in a
compact set K, then f(x, y) ∈ W for all y in K and all x near x₀. -/
lemma IsCompact.eventually_forall_mem {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : Set Y} {x₀ : X} (hK : IsCompact K) (f : X → Y → Z) (W : Set Z)
    (h_nhds : ∀ y ∈ K, W ∈ nhds (f x₀ y)) (hf : Continuous f.uncurry := by fun_prop) :
    ∀ᶠ x : X in nhds x₀, ∀ y ∈ K, f x y ∈ W :=
  hK.eventually_forall_of_forall_eventually fun y hy ↦ hf.continuousAt (h_nhds y hy)

open _root_.Ideal in
/-- Two elements x and y have the same class modulo the principal ideal (a) if and only if a divides
x − y. -/
lemma Ideal.mk_span_eq_iff_dvd_sub {R : Type*} [CommRing R] {a x y : R} :
    Ideal.Quotient.mk (span {a}) x = Ideal.Quotient.mk (span {a}) y ↔ a ∣ x - y :=
  Ideal.Quotient.eq.trans mem_span_singleton

/-! ## Procyclic images of ℓ-adic characters of compact groups -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Abelian schemes: base change, finite kernels and constant functions

This file sets up abelian schemes over a base `S` in terms of `T`-points `T ⟶ A` in `Over S`,
written additively. It shows how points, sections and `O`-linear homomorphisms pass to a base
change. It proves that the kernel of a finite homomorphism into a separated commutative group scheme
over `Spec R` is `Spec S` for a finite `R`-algebra `S` (`New.Variety.exists_finite_kernel_ring`). It
also proves that global functions on the base change of an integral abelian scheme over a field to
an affine base are constant on the fibres (`New.Variety.hasConstFunctions_of_isPullback`).

## Main definitions and results

* `New.AddObj`, `New.ModuleObj O`: commutative group objects, and actions of a ring `O` on points.
* `New.IsGroupBaseChange`: base change, compatible with the group structure and the `O`-action;
  Mathlib's pullback carries both structures.
* `New.IsAbelianScheme`: smooth and proper, with surjective multiplication by every `m ≠ 0`.
  Divisibility is asked for where one usually asks for connected fibres.
* `New.Pic.atPoint`, `New.Pic.pairing`, `New.Pic.ParallelogramLaw`: for a class `c` in the Picard
  group `New.Pic` (written additively), its pull-back along a point, the pairing of two points, and
  the parallelogram law.

Notions from other files:
* `New.Pic.pull`: For p: Y → X, the homomorphism Pic X → Pic Y sending the class of a line bundle to
  the class of its pull-back.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

noncomputable section

/-! ## Abelian schemes, group base change and the Picard pairing -/

section AbelianScheme

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Adjunction _root_.CommRingCat _root_.CategoryTheory.Over _root_.Equiv _root_.CategoryTheory.Obj _root_.CategoryTheory.AddMonObj _root_.CategoryTheory.AddGrpObj _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor

namespace New

variable {S S' : Scheme.{0}} (b : S' ⟶ S) (O : outParam Type) [CommRing O] (A : Over S)

/-! ### Group objects, ring actions, base change, abelian schemes -/

attribute [instance] Hom.addCommGroup

export AddMonObj (comp_add add_comp comp_nsmul nsmul_comp comp_zero)

variable {A B T X Y : Over S}
  {R : outParam Type}
  [CommRing R]
  (c : R)
  (f : A ⟶ B)

/-! ### Homomorphisms -/

variable {f}

/-! ### Structures on the pullback, and properties of morphisms over the base -/

variable (x y : T ⟶ A)
  (f : X ⟶ Y)
  (z : 𝟙_ (Over S) ⟶ A)

/-- The spectrum of an R-algebra B, as a scheme over Spec R. -/
abbrev specOver (R B : Type) [CommRing.{0} R] [CommRing B] [Algebra R B] :
    Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (ofHom (algebraMap R B)))

/-! ### Translations -/

end New

end AbelianScheme

/-!
## Points, sections and homomorphisms under base change

Throughout, `h : New.IsGroupBaseChange b p` says that `p` presents the group object `A'` over `S'`
as the base change of `A` along `b : S' ⟶ S`.
-/

/-!
## Kernels of finite homomorphisms

`New.AddObj B` makes `B` a commutative group object with zero section `ζ[B]`, and `New.specOver R S`
is `Spec S` as a scheme over `Spec R`.
-/

/-!
## Global functions on a base change of an abelian variety

`New.HasConstFunctions s` says that global sections of `X`, viewed as functions on ring-valued
points (`New.PointFn.ofSection`), are constant on the fibres of `s`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.AppellHumbertData
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.instSMulDistribClass_solutions
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self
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

instance instSMulCommClassComplexReal_solutions : SMulCommClass ℂ ℝ ℂ := inferInstance

instance instContinuousAddComplex_solutions : ContinuousAdd ℂ := inferInstance

@[simp]
lemma coe_fourierChar_eq_exp (t : ℝ) : 𝐞 t = exp (2 * π * I * t) := by
  simp [Real.fourierChar_apply, mul_right_comm]

/-- A finite-dimensional complex normed space. -/
class FinComplexSpace (V : Type*) extends NormedAddCommGroup V, NormedSpace ℂ V, Module.Finite ℂ V

-- The projections rank low, so that direct instances (on `ℂ`, for example) are found first.
attribute [instance 100] FinComplexSpace.toNormedAddCommGroup FinComplexSpace.toNormedSpace

instance instFinComplexSpaceComplex : FinComplexSpace ℂ where

instance instFinComplexSpaceForallOfFintype {ι V : Type*} [Fintype ι] [FinComplexSpace V] : FinComplexSpace (ι → V) where

/-- The continuous complex-valued forms B(u, v) on V that are real-linear in u and
complex-linear in v. -/
abbrev RealComplexForm (V : Type*) [FinComplexSpace V] : Type _ := V →L[ℝ] V →L[ℂ] ℂ

instance instFinComplexSpaceProd {V V' : Type*} [FinComplexSpace V] [FinComplexSpace V'] : FinComplexSpace (V × V') where

/-- The subgroup `L` of `V` is a lattice of full rank: it is discrete and spans `V` over the
reals. -/
class abbrev IsFullRankLattice {V : Type*} [FinComplexSpace V] (L : Submodule ℤ V) :=
  DiscreteTopology L, IsZLattice ℝ L

variable {V V' : Type*} [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V}
  (φ : V' →L[ℂ] V) (B : RealComplexForm V) (χ : V → ℂ) (u v : V)

/-- The type `New.RealComplexForm` V of forms on V, tagged with a subgroup L of V (the lattice).
`New.RealComplexForm.thetaSpace` and `New.RealComplexForm.dualLattice` read L from the type. No
condition is imposed. -/
abbrev ThetaTori.LatticeForm (_ : Submodule ℤ V) : Type _ := RealComplexForm V

/-! ### Definitions -/

/-- The pull-back (u, v) ↦ B(φu, φv) of the form B along the complex-linear map φ. -/
@[simps! apply_apply]
def RealComplexForm.pullForm : V' →L[ℝ] V' →L[ℂ] ℂ :=
  (φ.precomp ℂ).restrictScalars ℝ ∘L B ∘L φ.restrictScalars ℝ

/-- The space of theta functions of type (B, χ) for L: entire f on V with
f(z + l) = χ(l)·exp(B(l,z) + B(l,l)/2)·f(z) for l in L. -/
def RealComplexForm.thetaSpace (B : ThetaTori.LatticeForm L) : Submodule ℂ (V → ℂ) :=
  ofLinearComb
    {f : V → ℂ |
      Differentiable ℂ f ∧
      ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * Complex.exp (B l z + B l l / 2) * f z}
    ⟨0, by simp⟩ (by
      simp +contextual [field]
      fun_prop)

/-- The Riemann form of B: the alternating real form E(u, v) = Im(B(u,v) − B(v,u))/(2π). It is
additive in B, as a map from forms to real bilinear forms on V. -/
def RealComplexForm.riemannForm : RealComplexForm V →+ LinearMap.BilinForm ℝ V :=
  AddMonoidHom.mk'
    (fun B ↦
      mk₂ ℝ (fun u v ↦ (B u v - B v u).im / (2 * π)) (by simp; grind) (by simp; grind)
        (by simp; grind) (by simp; grind))
    (by simp [ext_iff₂]; grind)

/-- The complex number exp(2πi E(u, v)) of modulus one, where E is the Riemann form
`New.RealComplexForm.riemannForm` of B. -/
abbrev RealComplexForm.riemannPhase : ℂ := 𝐞 (B.riemannForm u v)

lemma riemannForm_def : B.riemannForm u v = (B u v - B v u).im / (2 * π) := rfl

/-- Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B. -/
@[mk_iff]
class IsAppellHumbert (B : ThetaTori.LatticeForm L) (χ : V → ℂ) where
  /-- The real part of B is symmetric. -/
  re_symm (u v : V) : (B u v).re = (B v u).re
  /-- The multiplier χ has absolute value 1 on L. -/
  norm_eq_one : ∀ l ∈ L, ‖χ l‖ = 1
  /-- χ is a semicharacter of L for the Riemann form E of B:
  χ(l + m) = χ(l) χ(m) exp(π i E(m, l)). -/
  semicharacter : ∀ᵉ (l ∈ L) (m ∈ L), χ (l + m) = χ l * χ m * exp (π * I * B.riemannForm m l)

/-- The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0. -/
@[mk_iff pr_iff]
class IsPosRiemann : Prop where
  /-- E(u, iu) > 0 for every u ≠ 0. -/
  riemannForm_pos : ∀ u ≠ (0 : V), 0 < B.riemannForm u (I • u)

/-- The twisted translation by `a`, a complex-linear map on all functions `V → ℂ`:
`thetaShift B a f z = exp (-(B a z + B a a / 2)) * f (z + a)`. The factor is the inverse of the
exponential in `New.RealComplexForm.thetaSpace`, so for `a ∈ L` it multiplies a theta function by
`χ a`. -/
@[simps! -isSimp apply]
def RealComplexForm.thetaShift (a : V) : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (fun z ↦ Complex.exp (-(B a z + B a a / 2))) • funLeft ℂ ℂ (· + a)

/-- The dual of L for the Riemann form E of B: the v in V with E(v, l) an integer for all l in
L. -/
def RealComplexForm.dualLattice (B : ThetaTori.LatticeForm L) : Submodule ℤ V :=
  (B.riemannForm.dualSubmodule L).copy {v : V | ∀ l ∈ L, ∃ n : ℤ, B.riemannForm v l = n}
    (by simp [BilinForm.dualSubmodule, eq_comm])

export RealComplexForm (pullForm pullForm_apply_apply riemannForm thetaShift thetaShift_apply
  thetaSpace)

/-- A form B with B(u, v) = B(v, u) is complex linear in both arguments, hence holomorphic. -/
@[fun_prop]
lemma differentiable_of_symm (h_symm : ∀ u v : V, B u v = B v u) : Differentiable ℂ B :=
  -- `B` is complex linear in the second argument, hence by symmetry in the first.
  have h_smul (c : ℂ) (u : V) : B (c • u) = c • B u := by
    ext v
    rw [h_symm (c • u) v, map_smul, h_symm v u, _root_.smul_apply]
  ({ B with map_smul' := h_smul } : V →L[ℂ] V →L[ℂ] ℂ).differentiable

@[fun_prop, local simp]
lemma differentiable_thetaShift {f : V → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (B.thetaShift u f) := by
  exact Differentiable.mul (by fun_prop) (hf.comp (differentiable_id.add_const u))

variable {B} {B' : RealComplexForm V} {f g : V → ℂ} (n : ℕ)

lemma riemannForm_swap : B.riemannForm v u = -B.riemannForm u v := by simp [riemannForm, fieldEq]

@[simp] lemma riemannForm_self : B.riemannForm u u = 0 := by simp [riemannForm]

lemma thetaShift_apply_apply (a z : V) :
    B.thetaShift a f z = exp (-(B a z + B a a / 2)) * f (z + a) :=
  rfl

/-- A real linear form φ with 𝐞(φ x) = 1 for every x is zero. -/
lemma eq_zero_of_forall_fourierChar_eq_one {W : Type*} [AddCommGroup W] [Module ℝ W] (φ : W →ₗ[ℝ] ℝ)
    (h_exp : ∀ x : W, (𝐞 (φ x) : ℂ) = 1) :
    φ = 0 := by
  -- A nonzero `φ` is onto, so it takes the value `1 / 2`, where the exponential is `-1`.
  by_contra h_ne
  obtain ⟨x, hx⟩ : ∃ x : W, φ x = 2⁻¹ := φ.surjective h_ne 2⁻¹
  have h_neg : exp (2 * π * I * φ x) = -1 := by simp [hx, mul_right_comm _ _ (2⁻¹ : ℂ)]
  have h_one : exp (2 * π * I * φ x) = 1 := (coe_fourierChar_eq_exp (φ x)).symm.trans (h_exp x)
  norm_num [h_one] at h_neg

@[simp]
lemma thetaShift_zero : B.thetaShift 0 f = f := by
  simp [funext_iff, thetaShift_apply]

@[simp]
lemma thetaShift_mul : (B + B').thetaShift u (f * g) = B.thetaShift u f * B'.thetaShift u g := by
  simp [funext_iff, thetaShift_apply, add_div, add_right_comm, exp_add, exp_neg, fieldEq]

@[simp]
lemma thetaShift_pow : (n • B).thetaShift u (f ^ n) = B.thetaShift u f ^ n := by
  simp [funext_iff, thetaShift_apply, exp_add, exp_neg, mul_pow, ← exp_nsmul, mul_div]

/-- If Re B(u, u) > 0 for every u ≠ 0, the Riemann form of B is positive. -/
lemma isPosRiemann_of_re_pos (h_re_pos : ∀ u ≠ (0 : V), 0 < (B u u).re) : IsPosRiemann B := by
  refine ⟨fun u hu ↦ pos_of_mul_pos_right (a := 2 * π) ?_ (by positivity)⟩
  have h_two_pi : 2 * π * B.riemannForm u (I • u) = (B u u).re + (B (I • u) (I • u)).re := by
    simp [riemannForm_def, field, sub_eq_add_neg]
  rw [h_two_pi]
  exact add_pos (h_re_pos u hu) (h_re_pos (I • u) (smul_ne_zero I_ne_zero hu))

lemma IsPosRiemann.nsmul (h_pos : IsPosRiemann B) {n : ℕ} (hn : n ≠ 0) : IsPosRiemann (n • B) :=
  ⟨fun u hu ↦ by simpa using mul_pos (Nat.cast_pos.2 hn.bot_lt) (h_pos.riemannForm_pos u hu)⟩

instance instIsPosRiemannHSMulNatRealComplexFormOfNeZero [h : IsPosRiemann B] [NeZero n] : IsPosRiemann (n • B) := h.nsmul NeZero.out

variable {B B' : ThetaTori.LatticeForm L} {χ} {χ' : V → ℂ} {l : V} {m : ℕ}
  {a : V} [hB : IsAppellHumbert B χ]

/-- The term exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l) of the Poincaré series at (x, y), for
l in L. The unnamed argument is the Appell–Humbert data (B, χ), for dot notation. -/
def IsAppellHumbert.poincareTerm (_ : IsAppellHumbert B χ) (x y : V) (l : L) : ℂ :=
  Complex.exp (B x (y - x + l) - B l y - B l l / 2) / χ l

/-- The Poincaré series K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l) of
Appell–Humbert data (B, χ). -/
def IsAppellHumbert.poincareSeries (x y : V) : ℂ := tsum (hB.poincareTerm x y)

omit hB in
/-- Membership in the space of theta functions of type (B, χ), written out. -/
lemma mem_thetaSpace_iff :
    f ∈ B.thetaSpace χ ↔
      Differentiable ℂ f ∧ ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * exp (B l z + B l l / 2) * f z :=
  Iff.rfl

omit hB in
lemma differentiable_of_mem_thetaSpace (hf : f ∈ B.thetaSpace χ) : Differentiable ℂ f :=
  (mem_thetaSpace_iff.mp hf).left

omit hB in
/-- The automorphy law of a theta function of type (B, χ) at `z + l`, for `l` in `L`. -/
lemma apply_add_of_mem_thetaSpace (hf : f ∈ B.thetaSpace χ) (hl : l ∈ L) (z : V) :
    f (z + l) = χ l * exp (B l z + B l l / 2) * f z :=
  (mem_thetaSpace_iff.mp hf).right l hl z

lemma ThetaTori.mem_dualLattice_nsmul : a ∈ (m • B).dualLattice ↔ m • a ∈ B.dualLattice :=
  forall_congr' (by simp)

include hB

/-! ### Consequences of the Appell–Humbert conditions -/

/-- As `Re B` is symmetric, `B u v - B v u` is purely imaginary, equal to `2πi E(u, v)`. -/
lemma IsAppellHumbert.sub_eq_riemannForm : B u v - B v u = 2 * π * I * B.riemannForm u v := by
  apply Complex.ext
  · simp [hB.re_symm u v]
  · suffices (B u v - B v u).im = 2 * π * B.riemannForm u v by simpa
    rw [riemannForm_def]
    field_simp

/-- For Appell–Humbert data (`B`, `χ`) on `L`, the twisted translation
`thetaShift B a f z = exp (-(B a z + B a a / 2)) * f (z + a)` by `v` followed by the one by `u`
equals `exp (π i E(u, v))` times the twisted translation by `u + v`. Here E is the Riemann form of
`B`, and the identity holds for every function `f : V → ℂ`. -/
lemma IsAppellHumbert.thetaShift_thetaShift (u v : V) :
    B.thetaShift u (B.thetaShift v f) =
      exp (π * I * B.riemannForm u v) • B.thetaShift (u + v) f := by
  -- The exponents differ by `(B u v - B v u) / 2`, which `sub_eq_riemannForm` computes.
  have h_exponent (z : V) :
      -(B u z + B u u / 2) + -(B v (z + u) + B v v / 2) =
        π * I * B.riemannForm u v + -(B (u + v) z + B (u + v) (u + v) / 2) := by
    simp only [map_add, _root_.add_apply]
    linear_combination (hB.sub_eq_riemannForm u v) / 2
  funext z
  simp only [thetaShift_apply_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← exp_add, h_exponent z, exp_add, add_assoc]
  ring

/-- If `(B, χ)` are Appell–Humbert data, then so are `(n • B, χ ^ n)`. -/
instance IsAppellHumbert.nsmul : IsAppellHumbert (n • B) (χ ^ n) where
  re_symm u v := by simp [hB.re_symm u v]
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl]
  semicharacter l hl m hm := by
    simp [hB.semicharacter l hl m hm, mul_pow, ← exp_nat_mul, mul_left_comm]

/-- Multiplying `χ` by the unitary character `l ↦ exp (2πi E(l, a))`, with `E` the Riemann form of
any `C` (by default `B`), keeps the Appell–Humbert conditions. -/
instance IsAppellHumbert.mul_riemannPhase (a : V) (C : RealComplexForm V := B) :
    IsAppellHumbert B fun l : V ↦ χ l * C.riemannPhase l a where
  re_symm := hB.re_symm
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl, norm_exp]
  semicharacter l hl m hm := by
    simp [RealComplexForm.riemannPhase, hB.semicharacter l hl m hm, mul_add, exp_add]
    ring

/-- For Appell–Humbert data, two twisted translations commute up to the phase 𝐞(E(u, v)). -/
lemma IsAppellHumbert.thetaShift_comm (u v : V) :
    B.thetaShift u (B.thetaShift v f) = B.riemannPhase u v • B.thetaShift v (B.thetaShift u f) := by
  -- Both sides are multiples of the twisted translation by `u + v` (`thetaShift_thetaShift`).
  rw [hB.thetaShift_thetaShift, hB.thetaShift_thetaShift v u, add_comm v u, smul_smul,
    riemannForm_swap u v]
  have h_phase : exp (π * I * B.riemannForm u v) =
      B.riemannPhase u v * exp (π * I * ↑(-B.riemannForm u v)) := by
    rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← exp_add]
    push_cast
    ring_nf
  rw [h_phase]

lemma IsAppellHumbert.ne_zero (hl : l ∈ L) : χ l ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [hB.norm_eq_one l hl])

/-- For Appell–Humbert data, L lies in its dual lattice: the Riemann form is integral on L. -/
lemma IsAppellHumbert.le_dualLattice : L ≤ B.dualLattice := by
  -- Compare `χ (l + m)` with `χ (m + l)`; as the Riemann form `E` is alternating,
  -- `exp (2πi E(l, m)) = 1`.
  intro l hl m hm
  have h_exp : exp (π * I * B.riemannForm l m) = exp (π * I * B.riemannForm m l) := by
    refine mul_left_cancel₀ (mul_ne_zero (hB.ne_zero hl) (hB.ne_zero hm)) ?_
    rw [← hB.semicharacter l hl m hm, mul_comm (χ l) (χ m), ← hB.semicharacter m hm l hl, add_comm]
  obtain ⟨k, hk⟩ :
      ∃ k : ℤ, π * I * B.riemannForm l m = π * I * B.riemannForm m l + k * (2 * π * I) :=
    exp_eq_exp_iff_exists_int.mp h_exp
  refine ⟨k, ofReal_injective (mul_left_cancel₀ two_pi_I_ne_zero ?_)⟩
  rw [riemannForm_swap l m] at hk
  push_cast at hk ⊢
  linear_combination hk

/-- If `(B, χ)` and `(B', χ')` are Appell–Humbert data with the same Riemann form and the same
multiplier on `L`, then multiplication by `exp ((B' z z - B z z) / 2)` turns theta functions of the
first type into theta functions of the second. -/
lemma IsAppellHumbert.exp_mul_mem_thetaSpace (hB' : IsAppellHumbert B' χ')
    (h_riem : B.riemannForm = B'.riemannForm) (hχ : ∀ l ∈ L, χ l = χ' l) (hf : f ∈ B.thetaSpace χ) :
    (fun z : V ↦ Complex.exp ((B' z z - B z z) / 2) * f z) ∈ B'.thetaSpace χ' := by
  -- As both forms have symmetric real part and the same Riemann form, `B' - B` is symmetric, so
  -- it is complex bilinear and `z ↦ B' z z - B z z` is holomorphic.
  have h_symm (u v : V) : B' u v - B u v = B' v u - B v u := by
    have h_sub : B u v - B v u = 2 * π * I * B'.riemannForm u v := by
      rw [← h_riem]
      exact hB.sub_eq_riemannForm u v
    have h_sub' : B' u v - B' v u = 2 * π * I * B'.riemannForm u v := hB'.sub_eq_riemannForm u v
    linear_combination h_sub' - h_sub
  have h_diff : Differentiable ℂ fun z ↦ (B' - B) z z :=
    (differentiable_of_symm (B' - B) h_symm).clm_apply differentiable_id
  rw [mem_thetaSpace_iff]
  refine ⟨(h_diff.mul_const _).cexp.mul (differentiable_of_mem_thetaSpace hf), fun l hl z ↦ ?_⟩
  -- Compare the exponents: the cross terms `(B' - B) z l` and `(B' - B) l z` agree by `h_symm`.
  have h_exponent :
      (B' (z + l) (z + l) - B (z + l) (z + l)) / 2 + (B l z + B l l / 2) =
        B' l z + B' l l / 2 + (B' z z - B z z) / 2 := by
    simp only [map_add, _root_.add_apply]
    linear_combination h_symm z l / 2
  calc
    ((B' (z + l) (z + l) - B (z + l) (z + l)) / 2).exp * f (z + l) =
      χ l * ((B' (z + l) (z + l) - B (z + l) (z + l)) / 2 + (B l z + B l l / 2)).exp * f z := by
      rw [apply_add_of_mem_thetaSpace hf hl z,
        exp_add ((B' (z + l) (z + l) - B (z + l) (z + l)) / 2) (B l z + B l l / 2)]
      ring
    _ = χ' l * (B' l z + B' l l / 2).exp * (((B' z z - B z z) / 2).exp * f z) := by
      rw [h_exponent, hχ l hl, exp_add]
      ring

omit hB in
lemma thetaShift_of_mem (hf : f ∈ B.thetaSpace χ) (hl : l ∈ L) : B.thetaShift l f = χ l • f := by
  funext z
  rw [thetaShift_apply_apply, apply_add_of_mem_thetaSpace hf hl z, exp_neg]
  simp [field]

/-! ### Translates, products and powers of a theta function -/

/-- On a theta function, adding a lattice vector `l` to `u` changes the translation by `u` only by
a scalar. -/
lemma IsAppellHumbert.thetaShift_add_eq_smul_of_mem (hf : f ∈ B.thetaSpace χ) (u : V) (hl : l ∈ L) :
    B.thetaShift (u + l) f = (exp (-(π * I * B.riemannForm u l)) * χ l) • B.thetaShift u f := by
  -- Translation by `l ∈ L` multiplies `f` by `χ l`; compose it with translation by `u`.
  have h_comp : B.thetaShift u (B.thetaShift l f) =
      exp (π * I * B.riemannForm u l) • B.thetaShift (u + l) f :=
    hB.thetaShift_thetaShift u l
  rw [thetaShift_of_mem hf hl, map_smul] at h_comp
  rw [mul_smul, h_comp, smul_smul, exp_neg, inv_mul_cancel₀ (exp_ne_zero _), one_smul]

/-- For Appell–Humbert data (B, χ) for a subgroup `L` of the complex space `V`, the translate by
`a ∈ V` of a theta function is a theta function for the multiplier `l ↦ χ l * exp (2πi E(l, a))`. -/
lemma IsAppellHumbert.thetaShift_mem (hf : f ∈ B.thetaSpace χ) (a : V) :
    B.thetaShift a f ∈ B.thetaSpace fun l : V ↦ χ l * B.riemannPhase l a := by
  -- The exponents differ by `B l a - B a l = 2πi E(l, a)` (`sub_eq_riemannForm`).
  rw [mem_thetaSpace_iff]
  refine ⟨differentiable_thetaShift B a (differentiable_of_mem_thetaSpace hf), fun l hl z ↦ ?_⟩
  have h_exp :
      exp (-(B a (z + l) + B a a / 2)) * exp (B l (z + a) + B l l / 2) =
        exp (2 * π * I * B.riemannForm l a) * exp (B l z + B l l / 2) *
          exp (-(B a z + B a a / 2)) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    simp only [map_add]
    linear_combination hB.sub_eq_riemannForm l a
  rw [thetaShift_apply_apply, thetaShift_apply_apply, add_right_comm z l a,
    apply_add_of_mem_thetaSpace hf hl (z + a), RealComplexForm.riemannPhase, coe_fourierChar_eq_exp]
  linear_combination (χ l * f (z + a)) * h_exp

/-- For Appell–Humbert data, the twisted translation by a vector a of the dual lattice maps theta
functions of type (B, χ) to theta functions of the same type. -/
lemma IsAppellHumbert.thetaShift_mem_of_mem_dualLattice (ha : a ∈ B.dualLattice)
    (hf : f ∈ B.thetaSpace χ) :
    B.thetaShift a f ∈ B.thetaSpace χ := by
  -- The extra factor in `thetaShift_mem` is `1`, since `B.riemannForm a l` is an integer for
  -- `l ∈ L`.
  have h_mem : B.thetaShift a f ∈ B.thetaSpace fun l : V ↦ χ l * B.riemannPhase l a :=
    hB.thetaShift_mem hf a
  rw [mem_thetaSpace_iff]
  refine ⟨differentiable_of_mem_thetaSpace h_mem, fun l hl z ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, B.riemannForm a l = k := ha l hl
  have h_one : B.riemannPhase l a = 1 := by simp [riemannForm_swap a, hk, ← zsmul_eq_mul', exp_neg]
  simpa only [h_one, mul_one] using apply_add_of_mem_thetaSpace h_mem hl z

/-- Let (B, χ) be Appell–Humbert data and `a` a vector in the dual lattice of L. This is the twisted
translation `New.RealComplexForm.thetaShift` by `a`, as an endomorphism of the theta functions of
type (B, χ). -/
abbrev IsAppellHumbert.thetaShiftEnd (a : B.dualLattice) : B.thetaSpace χ →ₗ[ℂ] B.thetaSpace χ :=
  (B.thetaShift a).restrict fun _ ↦ hB.thetaShift_mem_of_mem_dualLattice a.prop

omit hB

/-- The product of theta functions of types `(B, χ)` and `(B', χ')` is a theta function of type
`(B + B', χ * χ')`. -/
lemma thetaSpace.mul (hf : f ∈ B.thetaSpace χ) (hg : g ∈ B'.thetaSpace χ') :
    f * g ∈ (B + B').thetaSpace (χ * χ') := by
  refine ⟨(differentiable_of_mem_thetaSpace hf).mul (differentiable_of_mem_thetaSpace hg),
    fun l hl z ↦ ?_⟩
  have h_exp : exp (B l z + B l l / 2) * exp (B' l z + B' l l / 2) =
      exp ((B + B') l z + (B + B') l l / 2) := by
    simp [← exp_add, add_div, add_add_add_comm]
  simp only [Pi.mul_apply, apply_add_of_mem_thetaSpace hf hl z, apply_add_of_mem_thetaSpace hg hl z,
    ← h_exp]
  ring

/-- The `n`-th power of a theta function of type `(B, χ)` is one of type `(n • B, χ ^ n)`. -/
lemma thetaSpace.pow (hf : f ∈ B.thetaSpace χ) (n : ℕ) : f ^ n ∈ (n • B).thetaSpace (χ ^ n) := by
  refine ⟨(differentiable_of_mem_thetaSpace hf).pow n, fun l hl z ↦ ?_⟩
  have h_exp : exp (B l z + B l l / 2) ^ n = exp ((n • B) l z + (n • B) l l / 2) := by
    simp [← exp_nat_mul, mul_add, mul_div_assoc]
  simp only [Pi.pow_apply, apply_add_of_mem_thetaSpace hf hl z, ← h_exp]
  ring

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

/-- The torus `V ⧸ L` is compact, as `L` is a full lattice. -/
instance instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions : CompactSpace (V ⧸ L.toAddSubgroup) where
  isCompact_univ := by
    -- `V ⧸ L` is the range of the quotient map, which is periodic under `L`.
    rw [← range_mk]
    exact isCompact_range_of_periodic L _ continuous_mk (by simp)

/-! ### Positive Riemann forms and the dual lattice -/

omit [IsFullRankLattice L] in
/-- A positive Riemann form (instance `hp`) is nondegenerate. -/
lemma IsPosRiemann.nondegenerate : B.riemannForm.Nondegenerate :=
  .ofSeparatingLeft fun u hu ↦ by_contra fun h_ne ↦ (hp.riemannForm_pos u h_ne).ne' (hu _)

/-- If the Riemann form of `B` is positive (instance `hp`), the dual lattice
`New.RealComplexForm.dualLattice` is a full lattice in `V`. -/
scoped instance IsAppellHumbert.isFullRankLattice_dualLattice :
    IsFullRankLattice B.dualLattice := by
  -- The dual lattice is the `ℤ`-span of the basis dual to a basis of `L`.
  rw [RealComplexForm.dualLattice, copy_eq, ← (finBasis _ L).ofZLatticeBasis_span ℝ,
    dualSubmodule_span_of_basis _ hp.nondegenerate]
  exact {}

/-- For a positive Riemann form `E` of `B` (instance `hp`), `a ↦ (x ↦ exp (2πi E(x, a)))` embeds the
dual lattice in the unitary characters of `V ⧸ L`, and these characters separate the points of
`V ⧸ L`. -/
lemma IsPosRiemann.isDualFamily :
    IsDualFamily L.toAddSubgroup fun (a : B.dualLattice) (x : V) ↦ 𝐞 (B.riemannForm x a) where
  periodic a := by
    refine ⟨by continuity, fun l hl x ↦ ?_⟩
    -- Periodic under `L`, since `B.riemannForm a l` is an integer.
    obtain ⟨n, hn⟩ : ∃ n : ℤ, B.riemannForm a l = n := a.prop l hl
    simp [riemannForm_swap (a : V), hn, exp_add, exp_neg, mul_add, ← zsmul_eq_mul']
  add_left a b x := by simp [exp_add, mul_add]
  add_right a x y := by simp [exp_add, mul_add]
  norm_eq_one a x := by simp [norm_exp]
  mem_of_forall_eq_one x hx := by
    -- The dual of the dual of `L` is `L`, and `x` pairs integrally with the dual lattice.
    have h_double_dual :
        B.riemannForm.flip.dualSubmodule (B.riemannForm.dualSubmodule L) = L := by
      have h_basis := dualSubmodule_flip_dualSubmodule_of_basis (R := ℤ) B.riemannForm
        hp.nondegenerate ((finBasis ℤ L).ofZLatticeBasis ℝ L)
      rwa [(finBasis ℤ L).ofZLatticeBasis_span ℝ] at h_basis
    rw [← h_double_dual, Submodule.mem_toAddSubgroup, mem_dualSubmodule]
    intro a ha
    -- `B.dualLattice` is a copy of `B.riemannForm.dualSubmodule L`.
    have ha_dual : a ∈ B.dualLattice := by rwa [RealComplexForm.dualLattice, copy_eq]
    -- `𝐞 (E(x, a)) = 1` says that `E(x, a)` is an integer; `↓` applies these lemmas before the
    -- character is unfolded to an exponential.
    have h_one : (𝐞 (B.riemannForm x a) : ℂ) = 1 := hx ⟨a, ha_dual⟩
    simpa [↓Circle.coe_eq_one, ↓fourierChar_eq_one_iff, riemannForm_swap x, eq_comm] using h_one
  eq_zero_of_forall_eq_one a ha := by
    -- The linear form `x ↦ B.riemannForm x a` vanishes, and `B.riemannForm` is nondegenerate.
    have h_form_zero : B.riemannForm.flip (a : V) = 0 := eq_zero_of_forall_fourierChar_eq_one _ ha
    simpa using LinearMap.ker_eq_bot'.mp hp.nondegenerate.flip.ker_eq_bot _ h_form_zero

/-! ### Theta functions on complex lines -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Kronecker
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The action x ↦ hxg⁻¹ on matrices as a map of unitary groups

`New.U.kroneckerHom` sends `(g, h)` in `U S × U T` to the Kronecker product `h ⊗ₖ g⁻¹ᵀ`, the matrix
of `x ↦ h x g⁻¹` on matrices indexed by pairs (row, column). Here `New.U J` is the group of
invertible `g` with `gᴴ J g = J`.

* `New.kroneckerGL`: the Kronecker product of two invertible matrices, as an invertible matrix.
* `New.U.kroneckerHom`: the homomorphism of unitary groups.
* `New.map_kronecker`: applying a ring homomorphism entrywise commutes with the Kronecker product.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The Kronecker product x ⊗ y of invertible matrices x and y over a commutative semiring, as
an invertible matrix with inverse x⁻¹ ⊗ y⁻¹. -/
@[local simp]
noncomputable def New.kroneckerGL [CommSemiring R] (x : GL m R) (y : GL n R) : GL (m × n) R where
  val := x ⊗ₖ y
  inv := x⁻¹.val ⊗ₖ y⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Statements
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
end GRHReadable
end


