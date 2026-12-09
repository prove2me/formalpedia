-- Prove2me | Definitions.hex_bb.hex_fc.Def_GRHReadableT002
-- name    : GRHReadableT002
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:13:49.138668+00:00
-- url     : https://prove2.me/theorems/bbfc3e78-b2c0-557a-9be9-23a3db1ba97b
-- title:
--   Definitions bundle GRHReadableT002 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 350 declarations of that development: 96 definitions, 19 inductive types or structures, 18 instances, 215 theorems and 2 other declarations. The definitions and types are `GRHReadable.MonoidHom.IsGeneratorModKer`, `GRHReadable.New.AddObj`, `GRHReadable.New.Average.IsAdjointWeight`, `GRHReadable.New.Average.conjSubst`, `GRHReadable.New.Average.dualOperator`, `GRHReadable.New.Average.evalAtOne`, `GRHReadable.New.Average.largeWeightSubmodule`, `GRHReadable.New.Average.leviGeneric`, `GRHReadable.New.Average.leviTensor`, `GRHReadable.New.Average.scaledCoeff`, `GRHReadable.New.Average.schurMap`, `GRHReadable.New.Average.tensorOrbit`, `GRHReadable.New.ClosurePlace`, `GRHReadable.New.Core.numInfPlaces`, `GRHReadable.New.Exponents`, `GRHReadable.New.Filling.scaleAt`, `GRHReadable.New.FrobeniusCycle`, `GRHReadable.New.FrobeniusCycle.P`, `GRHReadable.New.FrobeniusCycle.RootAt`, `GRHReadable.New.FrobeniusCycle.RootAt.IsFixed`, `GRHReadable.New.FrobeniusCycle.RootAt.card`, `GRHReadable.New.FrobeniusCycle.RootAt.crossSign`, `GRHReadable.New.FrobeniusCycle.RootAt.frobPower`, `GRHReadable.New.FrobeniusCycle.RootAt.merge`, `GRHReadable.New.FrobeniusCycle.RootAt.poleOrder`, `GRHReadable.New.FrobeniusCycle.RootAt.sign`, `GRHReadable.New.FrobeniusCycle.RootAt.swapVar`, `GRHReadable.New.FrobeniusCycle.RootAt.varX`, `GRHReadable.New.FrobeniusCycle.RootAt.varY`, `GRHReadable.New.FrobeniusCycle.RootAt.zeroOrder`, `GRHReadable.New.FrobeniusCycle.deepIndicator`, `GRHReadable.New.FrobeniusCycle.defectWeight`, `GRHReadable.New.FrobeniusCycle.depth`, `GRHReadable.New.FrobeniusCycle.letterMatrix`, `GRHReadable.New.FrobeniusCycle.letterRep`, `GRHReadable.New.FrobeniusCycle.map`, `GRHReadable.New.FrobeniusCycle.polyAction`, `GRHReadable.New.FrobeniusCycle.q`, `GRHReadable.New.FrobeniusCycle.rootVar`, `GRHReadable.New.IsAbelianScheme` and 75 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Analytic.EntireLFunction`, `Lib.ClassField.Places.GaloisDefs`, `Lib.Cyclotomic.Voronoi`, `Lib.GLn.SchurModule.Basic`, `Lib.GLn.SchurModule.MinorBasis`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Algebra.SeriesCongruences`, `Lib.General.Analysis.FiniteFourier`, `Lib.General.Analysis.PackingAndSobolev`, `Lib.General.Geometry.DenseComplexPoints`, `Lib.General.Geometry.LineBundles`, `Lib.General.Geometry.ProjectiveSpace`, `Lib.General.Groups.BesselGroups`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Measure.IntegralOperators`, `Lib.General.NumberTheory.EmbeddingsAndDifferent`, `Lib.General.NumberTheory.FrobeniusOrbits`, `Lib.General.NumberTheory.ImaginaryQuadraticField`, `Lib.General.Topology`, `Lib.PortCompat`, `Lib.PortShims`, `Lib.Shimura.AbelianScheme.Basic`, `Lib.Weil.DualPair.Kronecker`, `New.Spanning.MainTerm.SieveSystem`, `New.UpperBound.ElementaryDivisors.FrobeniusFactors`, `New.UpperBound.ElementaryDivisors.InvariantAverage`, `New.UpperBound.ElementaryDivisors.RootLemma`, `New.UpperBound.ElementaryDivisors.TwistingData`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT009`, `GRHReadableT010`, `GRHReadableT011`, `GRHReadableT012` and `GRHReadableT194`.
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

open _root_.Subgroup in
/-- Newer Mathlib's name (with the subgroup usable through field notation). -/
theorem Subgroup.isClosed_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H : Subgroup G) [DiscreteTopology H] :
    IsClosed (H : Set G) :=
  Subgroup.isClosed_of_discrete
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

theorem dite_eq_right {α : Sort*} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : ¬p) :
    dite p a b = b h := dif_neg h
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.IdempotentKernel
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

open _root_.MeasureTheory _root_.ENNReal _root_.ComplexConjugate

namespace New

variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [NormedAddCommGroup X] {F : Z → X}

/-- The function `F : Z → X` is strongly measurable, and its norm is bounded by one constant on all
of `Z`. -/
structure IsBoundedMeasurable (F : Z → X) where
  /-- `F` is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable F
  /-- The norm of `F` is bounded by a constant. -/
  bounded : ∃ C : ℝ, ∀ y : Z, ‖F y‖ ≤ C

attribute [fun_prop] IsBoundedMeasurable.stronglyMeasurable

/-- The extended nonnegative reals satisfy `1 ≠ ∞`, as a fact for instance search. -/
instance instFactNeENNRealOfNatTop_solutions : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨one_ne_top⟩

/-- A continuous function with bounded norm on a second countable Borel space is bounded and
strongly measurable. -/
lemma IsBoundedMeasurable.of_continuous [TopologicalSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (h_bound : ∃ C : ℝ, ∀ y : Z, ‖F y‖ ≤ C) (h_cont : Continuous F := by fun_prop) :
    IsBoundedMeasurable F := ⟨h_cont.stronglyMeasurable, h_bound⟩

/-- The composition of a bounded strongly measurable function with a measurable map is bounded and
strongly measurable. -/
lemma IsBoundedMeasurable.comp (hF : IsBoundedMeasurable F) {j : W → Z} (hj : Measurable j) :
    IsBoundedMeasurable fun w : W ↦ F (j w) where
  stronglyMeasurable := hF.stronglyMeasurable.comp_measurable hj
  bounded := hF.bounded.imp fun _C hC w ↦ hC (j w)

/-- A bounded strongly measurable function lies in `L^∞` for every measure. -/
lemma IsBoundedMeasurable.memLp_top (hF : IsBoundedMeasurable F) : MemLp F ∞ μ :=
  let ⟨C, hC⟩ := hF.bounded
  memLp_top_of_bound hF.stronglyMeasurable.aestronglyMeasurable C (.of_forall hC)

/-- If `F` is strongly measurable and bounded, `c` is `ν`-integrable and `j` is measurable, then
`a ↦ c a * F (j a)` is `ν`-integrable. -/
lemma IsBoundedMeasurable.integrable_mul_comp {F : Z → ℂ} (hF : IsBoundedMeasurable F) {c : W → ℂ}
    (hc : Integrable c ν) (j : W → Z) (hj : Measurable j := by fun_prop) :
    Integrable (fun a : W ↦ c a * F (j a)) ν :=
  hc.mul_of_top_left (hF.comp hj).memLp_top

variable [SFinite μ] [SFinite ν]

omit [SFinite μ] [SFinite ν] in
/-- For integrable `k` and `α`, strongly measurable bounded `F` and measurable `j : W → Z` into a
group, the function `(x, g) ↦ (k x * α g) • F (j x * g)` is integrable on the product. -/
lemma integrable_mul_smul_comp_mul [Group Z] [MeasurableMul₂ Z] [NormedSpace ℂ X] (j : W → Z)
    {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν) (hα : Integrable α μ)
    (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    Integrable (fun z : W × Z ↦ (k z.1 * α z.2) • F (j z.1 * z.2)) (ν.prod μ) :=
  have h_meas : Measurable fun z : W × Z ↦ j z.1 * z.2 := by fun_prop
  (hk.mul_prod hα).smul_of_top_left (hF.comp h_meas).memLp_top

/-- For integrable `k` and `α`, strongly measurable bounded `F` and measurable `j : W → Z` into a
group, the iterated integral of `k x • α g • F (j x * g)` does not depend on the order of
integration. -/
lemma integral_smul_integral_swap [Group Z] [MeasurableMul₂ Z] [NormedSpace ℂ X]
    [CompleteSpace X] (j : W → Z) {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν)
    (hα : Integrable α μ) (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, α g • ∫ x : W, k x • F (j x * g) ∂ν ∂μ := by
  have h_swap : ∫ x : W, ∫ g : Z, (k x * α g) • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, ∫ x : W, (k x * α g) • F (j x * g) ∂ν ∂μ :=
    integral_integral_swap (integrable_mul_smul_comp_mul j hk hα hF hj)
  -- Move the scalar factors under the inner integrals.
  simpa [← integral_smul, smul_smul, mul_comm] using h_swap

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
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

open _root_.Function _root_.Matrix _root_.MeasureTheory _root_.MulOpposite _root_.Set _root_.Set.Notation _root_.Topology _root_.Units

variable {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E : Type _} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {f : X → E}

namespace New

section Matrices

variable {m n R S : Type*} [DecidableEq n]

/-! ### Special matrices -/

/-- For a map u: m → n of index sets, the n×m matrix whose j-th column is the standard basis
vector e_{u(j)}. -/
def inclMatrix (R : Type*) [Zero R] [One R] (u : m → n) : Matrix n m R :=
  submatrix (1 : Matrix n n R) id u

/-! ### Integral matrices and congruence subgroups -/

end Matrices

/-! ### Unitary groups -/

/-! ### Topology of unitary groups -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.EmbeddingsAndDifferent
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

namespace New

open _root_.NumberField _root_.Polynomial _root_.Fintype _root_.Ideal _root_.NumberField.Ideal _root_.Module _root_.Algebra _root_.Ideal.Algebra _root_.Real _root_.NumberField.InfinitePlace

variable (K : Type*) {L A : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Let `A` be a Dedekind domain with fraction field `K`, with `𝓞 L` finite over `A`. Let `x ∈ 𝓞 L`
generate `L` over `K`, and let `f` be a polynomial over `A` with root `x`. If `y = f'(x)` generates
an ideal that divides the different of `𝓞 L` over `A`, then `y` generates the different and
`𝓞 L = A[x]`. -/
lemma differentIdeal_eq_span_of_dvd [Algebra K L] [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] [Algebra A (𝓞 L)] [IsTorsionFree A (𝓞 L)] [Module.Finite A (𝓞 L)]
    [CharZero A] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] {x y : 𝓞 L}
    (hx : K[(x : L)] = ⊤) (f : A[X]) (hf : aeval x f = 0) (hy : aeval x f.derivative = y)
    (h_dvd : span {y} ∣ differentIdeal A (𝓞 L)) :
    differentIdeal A (𝓞 L) = span {y} ∧ A[x] = ⊤ := by
  -- Let `p` be the minimal polynomial, `𝔠` the conductor and `𝔡` the different. Then
  -- `𝔡 ∣ 𝔠 * 𝔡 = (p'(x)) ∣ (f'(x)) = (y) ∣ 𝔡`, so all these ideals are equal and `𝔠 = 1`.
  obtain ⟨g, rfl⟩ : minpoly A x ∣ f := minpoly.isIntegrallyClosed_dvd (.of_finite A x) hf
  have h_deriv : y = aeval x (minpoly A x).derivative * aeval x g := by simp [← hy]
  have h_mul_dvd : conductor A x * differentIdeal A (𝓞 L) ∣ span {y} := by
    rw [conductor_mul_differentIdeal A K L x hx, h_deriv, ← span_singleton_mul_span_singleton]
    exact dvd_mul_right _ _
  have h_cond : conductor A x * differentIdeal A (𝓞 L) = differentIdeal A (𝓞 L) :=
    (h_mul_dvd.trans h_dvd).antisymm (dvd_mul_left _ _)
  have h_top : conductor A x = ⊤ := by simpa [differentIdeal_ne_bot] using h_cond
  rw [h_cond] at h_mul_dvd
  exact ⟨h_mul_dvd.antisymm h_dvd, conductor_eq_top_iff_adjoin_eq_top.1 h_top⟩

/-- A generator `x` of the different of `𝓞 L` over `ℤ` is nonzero. -/
lemma ne_zero_of_differentIdeal_eq_span {x : 𝓞 L} (hx : differentIdeal ℤ (𝓞 L) = span {x}) :
    x ≠ 0 :=
  fun h_zero ↦ differentIdeal_ne_bot (by simpa [h_zero] using hx)

/-- An ideal `P` of the integers of a number field `L` whose square contains a rational prime `p`
divides the different of `L` over `ℚ`. -/
lemma dvd_differentIdeal_of_mem_sq {P : Ideal (𝓞 L)} {p : ℕ} [Fact p.Prime]
    (hp : (p : 𝓞 L) ∈ P ^ 2) : P ∣ differentIdeal ℤ (𝓞 L) := by
  -- If `P ^ e` divides `p 𝓞 L`, then `P ^ (e - 1)` divides the different; take `e = 2`.
  have h_sq_dvd : P ^ 2 ∣ (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 L)) := by simp [map_span, hp]
  simpa using pow_sub_one_dvd_differentIdeal ℤ P 2 (by simp [NeZero.ne]) h_sq_dvd

/-- The number of infinite places of the number field `K`. -/
noncomputable abbrev Core.numInfPlaces : ℕ := card (InfinitePlace K)

lemma finrank_eq_two_mul_card_infinitePlace [IsTotallyComplex K] :
    finrank ℚ K = 2 * Core.numInfPlaces K := by simp [← sum_mult_eq, mul_comm]

/-- The root discriminant `|disc K| ^ (1 / [K : ℚ])` of a totally complex field is positive. -/
lemma rootDiscr_pos [IsTotallyComplex K] : 0 < rootDiscr K :=
  rpow_pos_of_pos (by simp [discr_ne_zero]) _

/-- For a totally complex number field `K` with `r` infinite places and root discriminant `rd`,
the absolute discriminant is `(rd ^ r) ^ 2`. -/
lemma abs_discr_eq_rootDiscr_pow [IsTotallyComplex K] :
    (|NumberField.discr K| : ℝ) = (rootDiscr K ^ Core.numInfPlaces K) ^ 2 := by
  simp [← pow_mul', ← finrank_eq_two_mul_card_infinitePlace, rootDiscr,
    rpow_inv_natCast_pow, finrank_pos.ne']

end New

/-! ## The maximal real subfield: trace, norm, different and discriminant -/

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.ImaginaryQuadraticField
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

section Characters

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### Characters and `L`-functions -/

/-- For a prime d, the Legendre symbol (·/d) as an integer-valued Dirichlet character modulo d; for
d ≡ 3 mod 4 it is the character χ_K of K = ℚ(√−d). -/
def chiK : DirichletCharacter ℤ d := quadraticChar (ZMod d)

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

/-- The product of `χ`, a character modulo `N`, and the Legendre symbol `(·/d)`, as a character
modulo `N * d`. -/
def quadTwist : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ℤ ℂ))

/-- The entire function equal to L(s, χ) if χ is not principal, and to the continuation of
(s − 1)L(s, χ) if χ is principal. -/
def entireL : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

/-- The real number `γ - Re L'/L(1, χ_K)`, with `γ` Euler's constant. The character is written as
the twist by `(·/d)` of the character modulo `1`, which for `d ≡ 3 mod 4` is `χ_K` at level
`1 * d`. For odd `d` it is not principal, so `New.entireL` of it is its `L`-function. -/
def chowlaSelbergConst : ℝ :=
  Real.eulerMascheroniConstant - (logDeriv (entireL (quadTwist (N := 1) 1 d)) 1).re
end Characters

/-- If a number field `M` contains primitive roots of unity of coprime orders `n` and `d`, then its
degree over `ℚ` is at least `φ(d) φ(n)`. -/
lemma totient_mul_totient_le_finrank (d n : ℕ) [NeZero n] {M : Type} [Field M] [CharZero M]
    {x y : M} [NeZero d] [NumberField M] (h_cop : n.Coprime d) (hx : IsPrimitiveRoot x n)
    (hy : IsPrimitiveRoot y d) :
    d.totient * n.totient ≤ finrank ℚ M := by
  rw [mul_comm, ← Nat.totient_mul h_cop, ← h_cop.lcm_eq_mul]
  exact hx.lcm_totient_le_finrank hy (cyclotomic.irreducible_rat (by simp [NeZero.pos]))

variable (d : ℕ)

/-! ### The field `K = ℚ(√-d)` -/

/-- The natural number d is a prime congruent to 7 modulo 8. -/
class PrimeSevenModEight extends Fact d.Prime where
  /-- `d ≡ 7` modulo `8`. -/
  mod_eight : d % 8 = 7

namespace QuadField

instance instFactEqNatHModOfNatOfPrimeSevenModEight [PrimeSevenModEight d] : Fact (d % 4 = 3) := ⟨by grind [PrimeSevenModEight]⟩

open _root_.Subalgebra _root_.Int _root_.Algebra _root_.Ideal _root_.NumberField.Ideal _root_.ZMod

/-! ### The ring of integers of `K` -/

end QuadField

end New

end QuadField

/-! ## Residue degrees, Frobenius, and 2-adic lifting the exponent -/

section PrimesInK

open _root_.NumberField _root_.Ideal _root_.NumberField.Ideal _root_.Ideal.Quotient _root_.FiniteField _root_.legendreSym _root_.CharP _root_.ZMod _root_.Int

attribute [local instance] Quotient.field ZMod.algebra

namespace New

variable (F : Type*) [Field F] [NumberField F] (d p : ℕ) [hp : Fact p.Prime]

/-! ### The norm `q` and the values of the Legendre symbol -/

variable [Fact d.Prime]

/-- The number q: p² if (p/d) = −1, and p otherwise. For primes p and d ≡ 7 mod 8 it is the norm of
a prime of ℚ(√−d) above p. -/
abbrev primeNorm : ℕ := if chiK d p = -1 then p ^ 2 else p

/-- For primes `p` and `d`, the Legendre symbol `chiK d p = (p / d)` is `0` if `p = d`, and it is
`1` or `-1` otherwise. -/
lemma chiK_cases (d p : ℕ) [hp : Fact p.Prime] [Fact d.Prime] :
    p = d ∧ chiK d p = 0 ∨ p ≠ d ∧ (chiK d p = 1 ∨ chiK d p = -1) := by
  obtain rfl | hne := eq_or_ne p d
  · exact .inl ⟨rfl, by rw [chiK, natCast_self, quadraticChar_apply, quadraticCharFun_zero]⟩
  · exact .inr ⟨hne, quadraticChar_dichotomy (prime_ne_zero d p hne.symm)⟩

/-! ### Lifting the exponent at `2` -/

end New

end PrimesInK

/-! ## Decomposition of rational primes in K -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Analytic.EntireLFunction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Quadratic twists, polar functions and logarithmic derivatives of Dirichlet L-functions

This part shows that the twist of a Dirichlet character by the Legendre symbol of an odd prime not
dividing the modulus is not principal. It defines `New.IsPolar`, the condition that a Laplace-type
transform of an error term continues meromorphically with at most simple poles in the right
half-plane. It also expresses `∑ χ(n) Λ(n) n^{-s}` through the logarithmic derivative of
`New.entireL χ` and identifies the residues of that logarithmic derivative with the orders of the
zeros of `New.entireL χ`.

## Main definitions and results

* `New.quadTwist_ne_one`: the twist of a character modulo `N` by the Legendre symbol `(·/d)`, for an
  odd prime `d` prime to `N`, is not principal.
* `New.IsPolar`: `E` is measurable, `|E v| ≤ C e^v` for `v ≥ 0`, and `∫₀^∞ E(v) e^{(1-s)v} dv`
  continues to a meromorphic function of `s` with at most simple poles of residue `r ρ` in
  `re ρ > 0`.
* `New.LSeriesHasSum_mul_vonMangoldt`: `∑ χ(n) Λ(n) n^{-s}` in terms of the logarithmic derivative
  of `New.entireL χ`.
* `New.tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt`: the residues of that logarithmic
  derivative are the orders of the zeros of `New.entireL χ`.

Notions from other files:
* `New.entireL`: The entire function equal to L(s, χ) if χ is not principal, and to the continuation
  of (s − 1)L(s, χ) if χ is principal.

## Relation to the literature

Known; see `Lib.Analytic.Landau` for sources.
-/

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real

namespace New

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### The quadratic twist of a character -/

/-- The twist of `χ` by the Legendre symbol takes the value `χ(n) (n/d)` at an integer `n`. -/
lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n := by
  -- Both sides vanish unless `n` is prime to `N` and to `d`; then the change of level keeps values.
  rw [show (legendreSym d n : ℂ) = (chiK d).ringHomComp (algebraMap ℤ ℂ) n from rfl]
  by_cases h_cop : IsCoprime n (N * d : ℕ)
  · rw [quadTwist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h_cop,
      changeLevel_eq_cast_of_dvd' _ _ h_cop]
  · rw [(apply_eq_zero_iff (quadTwist χ d) n).2 h_cop, zero_eq_mul, apply_eq_zero_iff,
      apply_eq_zero_iff]
    rwa [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at h_cop

/-- For a Dirichlet character `χ` mod `N` and an odd prime `d` coprime to `N`, the twist of `χ` by
the Legendre symbol `(·/d)`, a character mod `N * d`, is not principal. -/
lemma quadTwist_ne_one (hd : d ≠ 2) (hN : N.Coprime d) : quadTwist χ d ≠ 1 := by
  -- Take a non-residue `a` mod `d`, and `n` with `n ≡ 1` mod `N` and `n ≡ a` mod `d`. The twist is
  -- `-1` at `n`, while a value `x` of the trivial character satisfies `x * x = x`.
  intro h_one
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, (hn_N : n ≡ 1 [MOD N]), (hn_d : n ≡ a.val [MOD d])⟩ := chineseRemainder hN 1 a.val
  have hn_one : (n : ZMod N) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_N
  have hn_a : (n : ZMod d) = a := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_d
  have h_val : quadTwist χ d n = -1 := by
    simpa [hn_one, legendreSym, hn_a, ha] using quadTwist_apply χ d n
  have h_sq : quadTwist χ d n * quadTwist χ d n = quadTwist χ d n := by
    simp [← MulChar.mul_apply, h_one]
  norm_num [h_val] at h_sq

/-! ### Polar functions and Laplace integrals -/

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-! ### The logarithmic derivative of a Dirichlet L-function -/

@[fun_prop]
lemma analyticAt_entireL (s : ℂ) : AnalyticAt ℂ (entireL χ) s := by
  refine Differentiable.analyticAt ?_ s
  rw [entireL]
  split_ifs with hχ
  exacts [differentiable_LFunctionTrivChar₁ N, differentiable_LFunction hχ]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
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

/-- The field `Ω` is an algebraic closure of `ℚ`: it has characteristic zero, is algebraically
closed and is algebraic over `ℚ`. -/
def Ω : Type := AlgebraicClosure ℚ
  deriving Field, IsAlgClosed, CharZero

instance instIsAlgebraicRatΩ : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ

/-- The type of valuation subrings of `New.Ω`, the algebraic closure of `ℚ`. -/
abbrev ClosurePlace : Type := ValuationSubring Ω

/-- The element c of Γ is a complex conjugation: for some embedding j : Ω → ℂ, j(cx) is the
complex conjugate of j(x) for all x. -/
def IsComplexConj {Γ : Type*} [SMul Γ Ω] (c : Γ) : Prop :=
  ∃ j : Ω →+* ℂ, ∀ x : Ω, j (c • x) = star (j x)

variable (O Γ : Type*)
  (K Ω : outParam Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]

/-! ### Profinite and local Galois groups -/

/-- The profinite group Γ acts on the Galois extension Ω/K as its Galois group, with open
stabilisers. -/
class IsProGalois [TopologicalSpace Γ] extends IsGaloisGroup Γ K Ω, IsGalois K Ω,
  IsTopologicalGroup Γ, CompactSpace Γ, TotallyDisconnectedSpace Γ where
  /-- The stabiliser of every element of `Ω` is open in `Γ`. -/
  isOpen_stabilizer (x : Ω) : IsOpen (stabilizer Γ x : Set Γ)

/-! ### Frobenius elements, places and inertia -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Voronoi
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A small nonzero integer in all Stickelberger ideals via Voronoi's congruence

The analytic input to the bound for the odd part of Ш: one nonzero integer X of controlled size
that, times c ^ (e + 1) - 1, lies in all the Stickelberger ideals for N and e.

* `New.OddPart.IsStickelbergerBound`: the two properties required of X, as a structure.
* `New.OddPart.exists_isStickelbergerBound`: such an X exists with X ≤ 2 ^ (N + e + 3) ^ 6, for
  e ≥ 1.

The idea: the generalised Bernoulli numbers of all characters mod N, corrected where they vanish for
reasons of parity, are the eigenvalues of one integer matrix. Its determinant is nonzero
(`New.OddPart.sum_mul_bernoulli_ne_zero`), is divisible by each eigenvalue, and is bounded by
the Fourier series of the Bernoulli polynomial. Voronoi's congruence
(`New.OddPart.voronoi_congruence_bernoulli`) links the Bernoulli numbers to the Stickelberger sums;
it rests on a congruence for power sums along an arithmetic progression
(`New.OddPart.exists_sq_dvd_factorial_mul_sum_pow_sub`).

## Relation to the literature

Known result: Voronoi's congruence for twisted power sums and the trivial zeros of Dirichlet
L-functions. Here the congruence is twisted by a possibly imprimitive character and stated for power
sums. One non-zero integer with an explicit size bound has the following property. For c ≡ 1 mod N,
(c ^ (e + 1) - 1) X is congruent, modulo every m prime to c, to 2 w times the twisted Stickelberger
sum, where w does not depend on m. This holds for every character ψ with ψ(-1) = -(-1) ^ e and
values in a domain of characteristic 0. In addition, for every prime l, some c ≡ 1 mod N prime to l
has (c ^ e - 1) (c ^ (e + 1) - 1) ∣ X. Source: K. Ireland, M. Rosen, A Classical Introduction to
Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M. Eberl, Kummer's congruence,
Archive of Formal Proofs 2024.
-/

open _root_.Finset _root_.DirichletCharacter _root_.Matrix _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Polynomial _root_.Complex _root_.NeZero _root_.ZMod _root_.Real

open _root_.Nat _root_.Nat.ModEq in
lemma Nat.ModEq.coprime_of_modEq_one {a b : ℕ} (h : a ≡ 1 [MOD b]) : a.Coprime b := by
  simpa using h.gcd_eq
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.Basic
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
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

open _root_.MvPolynomial _root_.Module _root_.Finset _root_.Matrix _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Sigma _root_.Finsupp _root_.Fintype _root_.Function

namespace New

variable {σ Φ m R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  (n n' : Φ → Type) [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] (c : m → Φ) (N e : Φ → ℕ)
  (κ : Φ → ℕ → ℕ) (τ : Φ)

variable (m R)

/-! ### Polynomial arrays, the Fock pairing, minors, semi-invariants and fillings -/

variable {m} {h N : ℕ} {k : ℕ → ℕ}

variable {R n n'} (y : (Σ τ : Φ, n τ) × ℕ → R) (α : σ →₀ ℕ) (a : R) (f g : MvPolynomial σ R) (i : σ)
  (F : MvPowerSeries σ R)

/-! ### Substitutions and evaluations -/

variable (n)

variable [Fintype m] (z : Matrix m σ R) {R' : Type _} [CommRing R'] [Fintype σ] [DecidableEq σ]

/-! ### Linear substitutions, symmetric powers and polynomials from coefficients -/

/-- For an m×σ matrix z over R, the R-algebra map from polynomials in variables indexed by σ to
those indexed by m sending X_b to ∑_t z_{tb} X_t. -/
def linSubst : MvPolynomial σ R →ₐ[R] MvPolynomial m R := aeval fun s ↦ ∑ t : m, z t s • X t

/-- The chain rule for a linear substitution: the derivative of `p(zᵀx)` in `x_i` is
`Σ_a z_{ia} (∂p/∂x_a)(zᵀx)`. -/
lemma pderiv_linSubst {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) [Fintype σ]
    [DecidableEq σ] (p : MvPolynomial σ R) (i : m) :
    (linSubst z p).pderiv i = ∑ a : σ, z i a • linSubst z (p.pderiv a) := by
  classical
  -- By induction from the variables; the step for `p * X j` is the Leibniz rule.
  induction p using MvPolynomial.induction_on with
  | C r => simp [linSubst]
  | add p q hp hq => simp [hp, hq, sum_add_distrib]
  | mul_X p j hp =>
    have h_X : linSubst z (X j) = ∑ t : m, z t j • X t := by simp [linSubst]
    simp [Derivation.leibniz, hp, h_X, Finset.mul_sum, sum_add_distrib, Pi.single_apply,
      apply_ite, mul_comm, add_comm]

variable {n} (a : ℕ) (ψ : R →+* R') (A B : Matrix σ σ R)

variable (σ) in
/-- The exponents of the monomials of degree `a` in variables indexed by `σ`. -/
abbrev Monomials : Type := ↥((univ : Finset σ).finsuppAntidiag a)

omit [DecidableEq σ] in
/-- `linSubst A` substitutes for each variable the linear form of the matching row of `Aᵀ`. -/
lemma linSubst_eq_bind₁ : linSubst A = bind₁ Aᵀ.toMvPolynomial := by
  ext s : 1
  simp [linSubst, Matrix.toMvPolynomial, smul_eq_C_mul, C_mul_X_eq_monomial]

@[simp]
lemma linSubst_one : linSubst 1 f = f := by simp [linSubst_eq_bind₁]

omit [DecidableEq σ] in
lemma linSubst_mul : linSubst (A * B) f = linSubst A (linSubst B f) := by
  simp [linSubst_eq_bind₁, bind₁_bind₁, ← toMvPolynomial_mul]

omit [DecidableEq σ] in
lemma map_linSubst :
    MvPolynomial.map ψ (linSubst A f) = linSubst (A.map ψ) (MvPolynomial.map ψ f) := by
  simp [linSubst, map_bind₁, ← C_mul']

variable {a f} {S : Type _} [Fintype S] [DecidableEq S] (α : Monomials σ a)

lemma Monomials.degree_eq : α.val.degree = a := by
  simpa [degree_eq_sum] using (mem_finsuppAntidiag.mp α.property).left

lemma Monomials.isHomogeneous_linSubst : (linSubst A (monomial α 1)).IsHomogeneous a := by
  rw [linSubst_eq_bind₁, ← aeval_eq_bind₁]
  simpa only [one_mul] using
    (isHomogeneous_monomial (1 : R) α.degree_eq).aeval _ Aᵀ.toMvPolynomial_isHomogeneous

/-- A polynomial `f`, homogeneous of degree `a` in finitely many variables, is the sum of its terms
`f.coeff β • X ^ β` over the exponents `β` of degree `a`. -/
lemma sum_monomials_eq_of_isHomogeneous (hf : f.IsHomogeneous a) :
    ∑ β : Monomials σ a, f.coeff β • monomial β 1 = f := by
  ext d
  -- Only the term `β = d` contributes; if `d` has another degree, `f.coeff d = 0`.
  simpa [coeff_sum, eq_comm, sum_attach _ fun β ↦ ite _ (f.coeff β) 0, ← degree_eq_sum] using
    hf.coeff_eq_zero (d := d)

/-- The a-th symmetric power: the homomorphism sending a square matrix A to the matrix, in the
monomial basis, of `New.linSubst` A on forms of degree a. -/
def symPowMatrix (a : ℕ) : Matrix σ σ R →* Matrix (Monomials σ a) (Monomials σ a) R where
  toFun A := of fun β α ↦ (linSubst A (monomial α.1 1)).coeff β.1
  map_one' := by simp [eq_comm, one_apply, ← ext_iff]
  map_mul' A B := by
    ext β α
    -- Expand `linSubst B (monomial α 1)` in the monomials of degree `a`, then apply `linSubst A`.
    show (linSubst (A * B) (monomial α.1 1)).coeff β.1 = _
    rw [linSubst_mul, ← sum_monomials_eq_of_isHomogeneous (α.isHomogeneous_linSubst B)]
    simp [mul_comm, Matrix.mul_apply, coeff_sum, coeff_smul]

/-- For a family `β` of degree-`a` exponent vectors indexed by `S`, the single exponent vector on
the variables `(b, s)` whose value is `β_s(b)`. -/
def exponentOf : (S → Monomials σ a) ↪ σ × S →₀ ℕ where
  toFun β := equivFunOnFinite.symm fun x ↦ (β x.2).1 x.1
  inj' :=
    id fun β β' h ↦ by
      ext s t
      exact DFunLike.congr_fun h (t, s)

/-- For a coefficient function F on families β of degree-a exponents, the polynomial ∑_β F(β)
x^β in the variables (b,s). -/
def polyOfCoeffs : ((S → Monomials σ a) → R) →ₗ[R] MvPolynomial (σ × S) R :=
  ∑ β : S → Monomials σ a, monomial (R := R) (exponentOf β) ∘ₗ LinearMap.proj β

lemma symPowMatrix_map : symPowMatrix a (A.map ψ) = (symPowMatrix a A).map ψ := by
  simp [symPowMatrix, ← coeff_map, map_linSubst, ← ext_iff]

end New

end Defs

/-!
## Semi-invariants, substitution, the Fock pairing and change of coefficients

* `New.diagramWeight_apply`: the weight in closed form.
* The pairings and the polynomials `New.nablaBasis`, `New.highestPoly`, `New.detPow` commute with
  change of the coefficient ring.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.MinorBasis
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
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

/-!
## The leading term of a semi-invariant in one row

Throughout, `f` is a Borel semi-invariant and `G * X_x ^ γ` is its leading term in the variables
`X (x, i)` of one row `x`, where `X_x ^ γ` is the monomial of exponent `γ` in these variables.
-/

section Interlacing

open _root_.MvPolynomial _root_.Finset _root_.Finsupp _root_.Algebra _root_.MonomialOrder

open _root_.MvPolynomial in
/-- The map `aevalTower g y` is `eval₂` with the coefficient map `g`. -/
lemma MvPolynomial.aevalTower_apply {S R A σ : Type*} [CommSemiring S] [CommSemiring R]
    [CommSemiring A] [Algebra S R] [Algebra S A] (g : R →ₐ[S] A) (y : σ → A)
    (p : MvPolynomial σ R) : aevalTower g y p = eval₂ (g : R →+* A) y p :=
  rfl

end Interlacing

/-!
## The basis theorem and the character identity

The proof of `New.GL.exists_isStdMinorFamily` is an induction on the number of rows by leading
terms in one row.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.AdicCompletion
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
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

/-- For a prime ℓ, a choice of ring isomorphism ιℓ from ℂ to the algebraic closure of Q_ℓ. -/
class PadicIso (ℓ : outParam ℕ) [Fact ℓ.Prime] where
  /-- A ring isomorphism from ℂ to the algebraic closure of ℚ_ℓ. -/
  ιℓ : ℂ ≃+* PadicAlgCl ℓ

export PadicIso (ιℓ)

/-- A p-adic place of ℂ: a choice of ring homomorphism ιₚ from ℂ to C_p. -/
class PadicPlace (p : outParam ℕ) [Fact p.Prime] where
  /-- A ring homomorphism from ℂ to ℂ_p. -/
  ιₚ : ℂ →+* ℂ_[p]

export PadicPlace (ιₚ)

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

open _root_.Quot _root_.Ideal _root_.Submodule _root_.Finsupp _root_.AdicCompletion _root_.SModEq _root_.Function _root_.Module

variable {S F M : Type*} [CommRing S] [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M]
  {C : Type*} [AddCommGroup C] [Module S C] (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)

/-- A topological basis of `M` over `S` for the `I`-adic topology: vectors `b i` whose finite
combinations are dense, with linear forms `coord i` on `M` that read off the coefficients of a
finite combination. -/
structure Lift.AdicBasis.{u} (M : Type u) [AddCommGroup M] [Module S M] where
  /-- The index set of the basis. -/
  (Index : Type u)
  /-- The basis vectors in `M`. -/
  (b : Index → M)
  /-- The coordinate forms. -/
  (coord : Index → M →ₗ[S] S)
  /-- Finite combinations of the vectors `b i` are dense for the `I`-adic topology. -/
  dense : Surjective (mkQ (I • ⊤) ∘ₗ linearCombination S b)
  /-- The `i`-th coordinate form reads off the `i`-th coefficient of a finite combination. -/
  dual (i : Index) (f : Index →₀ S) : coord i (linearCombination S b f) = f i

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
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesCongruences
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Power series with prime power exponents, congruences and convergent sums

This file studies power series of the form `∑_{i ∈ I} z ^ p ^ i` and congruences between power
series modulo a constant `π`, with the facts on continuity and convergent sums that are needed to
work with such congruences.

## Main definitions and results

* `New.primePowerSeries`: the series `∑_{i ∈ I} z ^ p ^ i`.
* `New.primePowerSeries_even_pow`: in characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i`
  is `∑_{i odd} z ^ p ^ i`.
* `New.exists_eq_pow_add_pow_of_coeff_mul_ne_zero`: a product of two series `∑_{i ∈ I} z ^ p ^ i`
  has only terms of the degrees `p ^ i + p ^ j`.
* `New.dvd_sum_pow_sub_sum`: for a prime `p` the `p ^ j`-th powers are additive modulo a divisor of
  `p`.
* `New.continuous_subst_of_constantCoeff_eq_zero`, `New.continuous_pderiv`: substitution of finitely
  many series without constant term and differentiation are continuous.
* `New.C_dvd_of_hasSum`: over the valuation ring of `ℂ_[p]` a convergent sum of power series
  divisible by `π` is divisible by `π`.

Power series carry the topology of coefficientwise convergence.

## Relation to the literature

Known result: elementary facts on power series in characteristic `p`.

Known result: elementary facts on formal power series with the topology of coefficientwise
convergence. Source: Bourbaki, Algebra II, Chapter IV.
-/

/-! ## Series with prime power exponents -/

section PrimePowerSeries

open _root_.PowerSeries _root_.Finset

namespace New
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {I J : Set ℕ}

variable (R p I) in
open _root_.Classical in
/-- The series `∑_{i ∈ I} z ^ p ^ i` over `R`: its coefficient of degree `n` is `1` if `n = p ^ i`
for some `i ∈ I`, and `0` otherwise. -/
noncomputable def primePowerSeries : R⟦X⟧ :=
  mk fun n : ℕ ↦ if ∃ i ∈ I, n = p ^ i then 1 else 0

omit [Fact p.Prime] in
lemma map_primePowerSeries {S : Type*} [CommRing S] (f : R →+* S) :
    (primePowerSeries R p I).map f = primePowerSeries S p I := by
  ext n
  simp only [primePowerSeries, coeff_map, coeff_mk, apply_ite f, map_one, map_zero]

/-- In characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i` is `∑_{i odd} z ^ p ^ i`. Here
`primePowerSeries R p I` is the series `∑_{i ∈ I} z ^ p ^ i`. -/
lemma primePowerSeries_even_pow [CharP R p] :
    primePowerSeries R p {i : ℕ | Even i} ^ p = primePowerSeries R p {i : ℕ | Odd i} := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_frob : (expand p hp (primePowerSeries R p {i : ℕ | Even i})).map (frobenius R p) =
      primePowerSeries R p {i : ℕ | Even i} ^ p := MvPowerSeries.map_frobenius_expand p hp
  have h_exp (n : ℕ) :
      (p ∣ n ∧ ∃ i : ℕ, Even i ∧ n / p = p ^ i) ↔ ∃ i : ℕ, Odd i ∧ n = p ^ i := by
    constructor
    · rintro ⟨⟨k, rfl⟩, i, hi, hk⟩
      exact ⟨i + 1, hi.add_one, by rw [pow_succ', ← hk, Nat.mul_div_cancel_left k hp.bot_lt]⟩
    · rintro ⟨i, ⟨k, rfl⟩, rfl⟩
      exact ⟨dvd_pow_self p (by omega), 2 * k, even_two_mul k, by simp [pow_succ, hp]⟩
  ext n
  rw [← h_frob, coeff_map, coeff_expand]
  simp only [primePowerSeries, coeff_mk, Set.mem_ofPred_eq, ← h_exp, ← ite_and,
    apply_ite (frobenius R p), map_one, map_zero]

omit [Fact p.Prime] in
/-- The product of `primePowerSeries R p I = ∑_{i ∈ I} z ^ p ^ i` and
`primePowerSeries R p J = ∑_{j ∈ J} z ^ p ^ j` has only terms of the degrees `p ^ i + p ^ j` with
`i ∈ I` and `j ∈ J`. -/
lemma exists_eq_pow_add_pow_of_coeff_mul_ne_zero {n : ℕ}
    (h_coeff : coeff n (primePowerSeries R p I * primePowerSeries R p J) ≠ 0) :
    ∃ i ∈ I, ∃ j ∈ J, n = p ^ i + p ^ j := by
  have h_support {K : Set ℕ} {a : ℕ} (ha : coeff a (primePowerSeries R p K) ≠ 0) :
      ∃ i ∈ K, a = p ^ i := by_contra fun h_not ↦ ha (by simp [primePowerSeries, h_not])
  rw [coeff_mul] at h_coeff
  obtain ⟨⟨a, b⟩, hab, h_ne⟩ := exists_ne_zero_of_sum_ne_zero h_coeff
  obtain ⟨i, hi, rfl⟩ := h_support (left_ne_zero_of_mul h_ne)
  obtain ⟨j, hj, rfl⟩ := h_support (right_ne_zero_of_mul h_ne)
  exact ⟨i, hi, j, hj, (mem_antidiagonal.1 hab).symm⟩

/-- The number `p ^ i + p ^ i'` has the form `(p ^ e + 1) p ^ j` where `e` has the parity of
`i + i'`. -/
lemma exists_pow_add_pow_eq (p i i' : ℕ) :
    ∃ e j : ℕ, (Odd e ↔ Odd (i + i')) ∧ p ^ i + p ^ i' = (p ^ e + 1) * p ^ j := by
  wlog h : i' ≤ i generalizing i i' with h_symm
  · simpa only [add_comm] using h_symm i' i (le_of_not_ge h)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨e, i', by grind, by ring⟩

/-- For an odd prime `p` the numbers `e` and `j` are determined by `(p ^ e + 1) p ^ j`. -/
lemma injective_pow_add_one_mul_pow (hp : p ≠ 2) :
    Function.Injective fun x : ℕ × ℕ ↦ (p ^ x.1 + 1) * p ^ x.2 := by
  have h_prime : p.Prime := Fact.out
  have h_not_dvd (e : ℕ) : ¬p ∣ p ^ e + 1 := by
    rcases e.eq_zero_or_pos with rfl | he
    · simpa [Nat.prime_dvd_prime_iff_eq h_prime Nat.prime_two] using hp
    · simpa [Nat.dvd_add_right (dvd_pow_self p he.ne')] using h_prime.ne_one
  have h_val (e j : ℕ) : padicValNat p ((p ^ e + 1) * p ^ j) = j := by
    simp [padicValNat.mul, padicValNat.eq_zero_of_not_dvd (h_not_dvd e), h_prime.ne_zero]
  rintro ⟨e, j⟩ ⟨e', j'⟩ (h : (p ^ e + 1) * p ^ j = (p ^ e' + 1) * p ^ j')
  obtain rfl : j = j' := by rw [← h_val e j, h, h_val]
  have h_pow : p ^ e = p ^ e' := by simpa [h_prime.ne_zero] using h
  rw [Nat.pow_right_injective h_prime.two_le h_pow]

/-- For an odd prime `p` one has `p ^ i + p ^ i' = (p ^ e + 1) p ^ j` exactly if `j` is the smaller
and `e + j` the larger of the numbers `i` and `i'`. -/
lemma pow_add_pow_eq_iff (hp : p ≠ 2) {i i' e j : ℕ} :
    p ^ i + p ^ i' = (p ^ e + 1) * p ^ j ↔ (i, i') = (e + j, j) ∨ (i, i') = (j, e + j) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> ring⟩
  wlog h_le : i' ≤ i generalizing i i' with h_symm
  · simpa [and_comm, or_comm] using h_symm ((add_comm _ _).trans h) (le_of_not_ge h_le)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + i' := Nat.exists_eq_add_of_le' h_le
  have h_mul : (p ^ k + 1) * p ^ i' = (p ^ e + 1) * p ^ j := by grind
  obtain ⟨⟩ : (k, i') = (e, j) := injective_pow_add_one_mul_pow hp h_mul
  exact .inl rfl

open scoped _root_.Classical in
/-- For an odd prime `p` the coefficient of degree `(p ^ e + 1) p ^ j` in the product of
`primePowerSeries R p I = ∑_{i ∈ I} z ^ p ^ i` and `primePowerSeries R p J = ∑_{i' ∈ J} z ^ p ^ i'`
counts the pairs `(i, i') ∈ I × J` among `(e + j, j)` and `(j, e + j)`. -/
lemma coeff_primePowerSeries_mul (hp : p ≠ 2) (e j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j) (primePowerSeries R p I * primePowerSeries R p J) =
      ∑ x ∈ ({(e + j, j), (j, e + j)} : Finset (ℕ × ℕ)), if x.1 ∈ I ∧ x.2 ∈ J then 1 else 0 := by
  have h_inj : Function.Injective fun i : ℕ ↦ p ^ i :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le
  have h_mem {i i' : ℕ} : (p ^ i, p ^ i') ∈ antidiagonal ((p ^ e + 1) * p ^ j) ↔
      (i, i') ∈ ({(e + j, j), (j, e + j)} : Finset (ℕ × ℕ)) := by
    simp [pow_add_pow_eq_iff hp]
  rw [coeff_mul]
  refine (sum_of_injOn (fun x : ℕ × ℕ ↦ (p ^ x.1, p ^ x.2)) (h_inj.prodMap h_inj).injOn
    (fun x hx ↦ h_mem.2 hx) ?_ fun x _ ↦ ?_).symm
  · rintro ⟨a, b⟩ hab h_not
    simp only [primePowerSeries, coeff_mk, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    rintro ⟨i', -, rfl⟩ ⟨i, -, rfl⟩
    exact absurd ⟨(i, i'), h_mem.1 hab, rfl⟩ h_not
  · simp only [primePowerSeries, coeff_mk, h_inj.eq_iff, exists_eq_right', ite_zero_mul_ite_zero,
      mul_one]

/-- For an odd prime `p` and odd `e` the product of `∑_{i odd} z ^ p ^ i` and `∑_{i even} z ^ p ^ i`
has coefficient `1` in degree `(p ^ e + 1) p ^ j`. -/
lemma coeff_primePowerSeries_odd_mul_even (hp : p ≠ 2) {e : ℕ} (he : Odd e) (j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j)
      (primePowerSeries R p {i : ℕ | Odd i} * primePowerSeries R p {i : ℕ | Even i}) = 1 := by
  have h_ne : (e + j, j) ≠ (j, e + j) := by simpa using he.pos.ne'
  rw [coeff_primePowerSeries_mul hp, sum_pair h_ne]
  rcases j.even_or_odd with hj | hj
  · simp [hj, he.add_even hj, Nat.not_odd_iff_even.2 hj]
  · simp [hj, he.add_odd hj, Nat.not_even_iff_odd.2 hj]

/-- For an odd prime `p` the square of `primePowerSeries R p Set.univ = ∑_i z ^ p ^ i` has in degree
`(p ^ e + 1) p ^ j` the coefficient `1` if `e = 0`, and `2` otherwise. -/
lemma coeff_primePowerSeries_univ_sq (hp : p ≠ 2) (e j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j) (primePowerSeries R p Set.univ ^ 2) = if e = 0 then 1 else 2 := by
  rw [sq, coeff_primePowerSeries_mul hp]
  split_ifs with he <;> simp [he]

section Sums
open _root_.PowerSeries.WithPiTopology
variable [TopologicalSpace R]

/-- Let `p` be an odd prime. A series `f` that has terms only in the degrees `(p ^ e + 1) p ^ j`
with `e ∈ S`, with coefficients `l e j`, is the sum of the `l e j • (z ^ p ^ e z) ^ p ^ j` in the
topology of coefficientwise convergence. -/
lemma hasSum_smul_X_pow_mul_X_pow (hp : p ≠ 2) {S : Set ℕ} {l : ℕ → ℕ → R} {f : R⟦X⟧}
    (h_coeff : ∀ e ∈ S, ∀ j : ℕ, coeff ((p ^ e + 1) * p ^ j) f = l e j)
    (h_support : ∀ n : ℕ, coeff n f ≠ 0 → ∃ e ∈ S, ∃ j : ℕ, n = (p ^ e + 1) * p ^ j) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2) f := by
  let deg (x : S × ℕ) : ℕ := (p ^ (x.1 : ℕ) + 1) * p ^ x.2
  have h_inj : Function.Injective deg :=
    (injective_pow_add_one_mul_pow hp).comp (Subtype.val_injective.prodMap Function.injective_id)
  have h_zero (n : ℕ) (hn : n ∉ Set.range deg) : monomial n (coeff n f) = 0 := by
    by_contra h_ne
    obtain ⟨e, he, j, rfl⟩ := h_support n fun h ↦ h_ne (by simp [h])
    exact hn ⟨(⟨e, he⟩, j), rfl⟩
  have h_term (x : S × ℕ) : l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2 =
      monomial (deg x) (coeff (deg x) f) := by
    rw [h_coeff _ x.1.property, ← pow_succ, ← pow_mul, X_pow_eq, ← map_smul, smul_eq_mul, mul_one]
  simpa only [h_term, Function.comp_def] using
    (h_inj.hasSum_iff h_zero).2 (hasSum_of_monomials_self f)

/-- For an odd prime `p` and `l ∈ R` the series `l (∑_{i odd} z ^ p ^ i) (∑_{i even} z ^ p ^ i)` is
the sum of the `l (z ^ p ^ e z) ^ p ^ j` over the odd `e` and all `j`. -/
lemma hasSum_primePowerSeries_odd_mul_even (hp : p ≠ 2) (l : R) :
    HasSum (fun x : {e : ℕ | Odd e} × ℕ ↦ l • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)
      (l • (primePowerSeries R p {i : ℕ | Odd i} * primePowerSeries R p {i : ℕ | Even i})) := by
  refine hasSum_smul_X_pow_mul_X_pow hp (l := fun _ _ ↦ l) (fun e he j ↦ ?_) fun n hn ↦ ?_
  · simp [coeff_primePowerSeries_odd_mul_even hp he]
  · rw [coeff_smul] at hn
    obtain ⟨i, hi, i', hi', rfl⟩ :=
      exists_eq_pow_add_pow_of_coeff_mul_ne_zero (right_ne_zero_of_smul hn)
    obtain ⟨e, j, he, h_eq⟩ := exists_pow_add_pow_eq p i i'
    exact ⟨e, he.2 (Odd.add_even hi hi'), j, h_eq⟩

end Sums

end New

end PrimePowerSeries

/-! ## Congruences and infinite sums of power series -/

section SeriesCongruences

open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

namespace New

variable {R σ τ ι : Type*} [CommRing R]

lemma C_dvd_iff_forall_dvd_coeff {π : R} {F : MvPowerSeries σ R} :
    C π ∣ F ↔ ∀ d : σ →₀ ℕ, π ∣ coeff d F := by
  refine ⟨fun ⟨G, hG⟩ d ↦ ⟨coeff d G, by rw [hG, coeff_C_mul]⟩, fun h ↦ ?_⟩
  choose g hg using (h : ∀ d : σ →₀ ℕ, ∃ c : R, coeff d F = π * c)
  exact ⟨g, MvPowerSeries.ext fun d ↦ (hg d).trans (coeff_C_mul d g π).symm⟩

end New

end SeriesCongruences

/-! ## Congruences in one variable -/

section OneVariable

open _root_.PowerSeries

namespace New

lemma C_dvd_iff_dvd_coeff {R : Type*} [CommRing R] {π : R} {F : R⟦X⟧} :
    C π ∣ F ↔ ∀ n : ℕ, π ∣ coeff n F := by
  refine C_dvd_iff_forall_dvd_coeff.trans ⟨fun h n ↦ h (Finsupp.single () n), fun h m ↦ ?_⟩
  -- A multi-index `m` in one variable is the degree `m ()`.
  simpa only [coeff_def (s := m) rfl] using h (m ())

/-- If `F ≡ l G` and `G ≡ H` modulo `D`, then `F ≡ l H` modulo `D`. -/
lemma dvd_sub_smul_of_dvd_sub {R : Type*} [CommRing R] {l : R} {D F G H : R⟦X⟧}
    (hF : D ∣ F - l • G) (hG : D ∣ G - H) : D ∣ F - l • H := by
  have h_eq : F - l • H = (F - l • G) + l • (G - H) := by module
  rw [h_eq, smul_eq_C_mul (G - H)]
  exact hF.add (hG.mul_left _)

/-- In `ℂ_[p]` let `‖t‖ ≤ ‖π‖ < 1` and `‖a‖ ≤ 1`. If `(1 - t) x ≡ a` modulo `π`, then `x ≡ a` modulo
`π`, where `y ≡ y'` means `‖y - y'‖ ≤ ‖π‖`. -/
lemma norm_sub_le_of_norm_one_sub_mul_sub_le {p : ℕ} [Fact p.Prime] {π t x a : ℂ_[p]}
    (hπ : ‖π‖ < 1) (ht : ‖t‖ ≤ ‖π‖) (ha : ‖a‖ ≤ 1) (hx : ‖(1 - t) * x - a‖ ≤ ‖π‖) :
    ‖x - a‖ ≤ ‖π‖ := by
  have h_lt : ‖-t‖ < ‖(1 : ℂ_[p])‖ := by simpa using ht.trans_lt hπ
  have h_unit : ‖1 - t‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_lt.ne',
      max_eq_left h_lt.le, norm_one]
  have h_mul : ‖t * a‖ ≤ ‖π‖ := by grw [norm_mul, ha, mul_one, ht]
  calc ‖x - a‖ = ‖(1 - t) * (x - a)‖ := by rw [norm_mul, h_unit, one_mul]
    _ = ‖((1 - t) * x - a) + t * a‖ := by ring_nf
    _ ≤ ‖π‖ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx h_mul)

end New

end OneVariable
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.FiniteFourier
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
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

open _root_.Matrix _root_.Finset _root_.Fintype _root_.AddChar _root_.Function

namespace New

variable {R F a N : Type*} [CommRing R]

/-- Let `O` be a subring of `F`, `π : O → R` a surjective ring homomorphism (`hπ_surj`) with kernel
`{x | g * x ∈ O}` (`hπ_ker`), and `ψ` an additive character of `F` such that `ψ (t * ·)` is
trivial on `O` exactly when `t ∈ O` (`hψ`). Then `π x ↦ ψ (g * x)` is a well-defined primitive
character of `R`. -/
lemma exists_isPrimitive_apply_eq_of_surjective [CommRing F] {O : Subring F} {π : O →+* R}
    {g : F} {ψ : AddChar F ℂ} (hπ_surj : Surjective π) (hπ_ker : ∀ x : O, π x = 0 ↔ g * x.val ∈ O)
    (hψ : ∀ t : F, (∀ s ∈ O, ψ (t * s) = 1) ↔ t ∈ O) :
    ∃ φ : AddChar R ℂ, φ.IsPrimitive ∧ ∀ x : O, φ (π x) = ψ (g * x) := by
  -- `x ↦ ψ (g * x)` is constant on the fibres of `π`, since `π x = π y` puts `g * (x - y)` in `O`.
  have h_factors : Function.FactorsThrough (fun x : O ↦ ψ (g * x)) π := by
    intro x y hxy
    have h_mem : g * (x - y : O).val ∈ O := (hπ_ker (x - y)).mp (by simp [hxy])
    exact eq_of_div_eq_one <| by
      simpa [mul_sub, map_sub_eq_div] using (hψ _).mpr h_mem 1 O.one_mem
  let φ : R → ℂ := Function.extend π (fun x : O ↦ ψ (g * x)) 1
  have hφ (x : O) : φ (π x) = ψ (g * x) := h_factors.extend_apply 1 x
  have h_add (r s : R) : φ (r + s) = φ r * φ s := by
    obtain ⟨x, rfl⟩ := hπ_surj r
    obtain ⟨y, rfl⟩ := hπ_surj s
    simp [← map_add, hφ, mul_add, map_add_eq_mul]
  let φ' : AddChar R ℂ :=
    { toFun := φ, map_zero_eq_one' := by simpa using hφ 0, map_add_eq_mul' := h_add }
  -- Primitivity: if `φ (π x * ·)` is trivial then `ψ (g * x * ·)` is trivial on `O`, so `π x = 0`.
  refine ⟨φ', fun r hr_ne h_triv ↦ ?_, hφ⟩
  obtain ⟨x, rfl⟩ := hπ_surj r
  have h_triv_O : ∀ s ∈ O, ψ (g * x * s) = 1 := fun s hs ↦ by
    simpa [← map_mul, hφ, φ', mul_assoc] using DFunLike.congr_fun h_triv (π ⟨s, hs⟩)
  exact hr_ne ((hπ_ker x).mpr ((hψ _).mp h_triv_O))

/-- `New.exists_isPrimitive_apply_eq_of_surjective` with its two conditions on `π` joined in
one hypothesis `hπ`: `π` is surjective, and its kernel is `{x | g * x ∈ O}`. Then `π x ↦ ψ (g * x)`
is a well-defined primitive character of `R`. -/
lemma exists_primitive_residue_addChar [CommRing F] {O : Subring F} {π : O →+* R} {g : F}
    {ψ : AddChar F ℂ} (hπ : Surjective π ∧ ∀ x : O, π x = 0 ↔ g * x.val ∈ O)
    (hψ : ∀ t : F, (∀ s ∈ O, ψ (t * s) = 1) ↔ t ∈ O) :
    ∃ φ : AddChar R ℂ, φ.IsPrimitive ∧ ∀ x : O, φ (π x) = ψ (g * x) :=
  exists_isPrimitive_apply_eq_of_surjective hπ.left hπ.right hψ

/-! ### The Fourier transform on matrices -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.IntegralOperators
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

/-! ## A layer cake bound for negative powers -/

section LayerCake

open _root_.MeasureTheory _root_.Set _root_.Real _root_.Filter

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {u : S → ℝ} {K A c : ℝ} {e d : ℕ}
  {V : ENNReal}

/-- For an exponent `p > 0`, the Lebesgue integral of `t^(p-1)` over `(0, 1]` is `1/p`. -/
lemma New.lintegral_Ioc_rpow_sub_one {p : ℝ} (hp : 0 < p) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal p⁻¹ := by
  have h_exp : -1 < p - 1 := by linarith
  have h_value : ∫ t in (0 : ℝ)..1, t ^ (p - 1) = p⁻¹ := by
    simp [integral_rpow (.inl h_exp), zero_rpow hp.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' h_exp).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ rpow_nonneg ht.1.le (p - 1)),
    ← intervalIntegral.integral_of_le zero_le_one, h_value]

/-- Layer cake bound for a negative power. Let `u ≥ 1` be measurable and suppose that
`ν {u ≤ R} ≤ (K R^e)^d V` for all `R ≥ 1`, where `K ≥ 0`. If `e d < A` and `A ≤ c (A - e d)`, then
the Lebesgue integral of `u^(-A)` is at most `K^d c V`. -/
lemma New.lintegral_rpow_neg_le_of_measure_sublevel_le (hu_meas : Measurable u)
    (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    ∫⁻ s : S, ENNReal.ofReal (u s ^ (-A)) ∂ν ≤ ENNReal.ofReal (K ^ d * c) * V := by
  -- Layer cake: ∫ u^(-A) = A ∫ ν{t ≤ u⁻¹} t^(A-1) dt ≤ c p ∫ g = c p M / p = c M, where M = K^d V,
  -- p = A - e d, and g(t) = M t^(p-1) on (0, 1], 0 beyond, bounds the integrand.
  have hA_pos : 0 < A := (show (0 : ℝ) ≤ e * d by positivity).trans_lt hA
  have hc_nonneg : 0 ≤ c := by nlinarith
  let p : ℝ := A - e * d
  let M : ENNReal := .ofReal (K ^ d) * V
  have hp : 0 < p := sub_pos.2 hA
  let g : ℝ → ENNReal := (Iic 1).indicator fun t : ℝ ↦ M * .ofReal (t ^ (p - 1))
  have h_layer (t : ℝ) (ht : 0 < t) : ν {s : S | t ≤ (u s)⁻¹} * .ofReal (t ^ (A - 1)) ≤ g t := by
    by_cases h_le : t ≤ 1
    · have h_set : {s : S | t ≤ (u s)⁻¹} = {s : S | u s ≤ t⁻¹} :=
        Set.ext fun s ↦ le_inv_comm₀ ht (one_pos.trans_le (hu s))
      have h_pow : (K * t⁻¹ ^ e) ^ d * t ^ (A - 1) = K ^ d * t ^ (p - 1) := by
        rw [sub_right_comm, rpow_sub ht (A - 1), ← Nat.cast_mul, rpow_natCast]
        ring
      calc ν {s : S | t ≤ (u s)⁻¹} * .ofReal (t ^ (A - 1))
          ≤ .ofReal ((K * t⁻¹ ^ e) ^ d) * V * .ofReal (t ^ (A - 1)) := by
            grw [h_set, h_vol t⁻¹ ((one_le_inv₀ ht).2 h_le)]
        _ = M * .ofReal (t ^ (p - 1)) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), h_pow,
              ENNReal.ofReal_mul (by positivity), mul_right_comm]
        _ = g t := by simp [g, h_le]
    · -- the level set is empty, since u⁻¹ ≤ 1 < t
      have h_set : {s : S | t ≤ (u s)⁻¹} = ∅ :=
        eq_empty_of_forall_notMem fun s hs ↦ h_le (hs.trans (inv_le_one_of_one_le₀ (hu s)))
      simp [h_set]
  calc ∫⁻ s : S, .ofReal (u s ^ (-A)) ∂ν
      = ∫⁻ s : S, .ofReal ((u s)⁻¹ ^ A) ∂ν := by simp only [rpow_neg_eq_inv_rpow]
    _ = .ofReal A * ∫⁻ t in Ioi 0, ν {s : S | t ≤ (u s)⁻¹} * .ofReal (t ^ (A - 1)) :=
        lintegral_rpow_eq_lintegral_meas_le_mul ν
          (.of_forall fun s ↦ inv_nonneg.2 (zero_le_one.trans (hu s)))
          hu_meas.inv.aemeasurable hA_pos
    _ ≤ .ofReal (c * p) * ∫⁻ t in Ioi 0, g t := by
        grw [← hc, setLIntegral_mono' measurableSet_Ioi h_layer]
    _ = .ofReal (c * p) * (M * .ofReal p⁻¹) := by
        rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
          lintegral_const_mul _ (by fun_prop), New.lintegral_Ioc_rpow_sub_one hp]
    _ = .ofReal (K ^ d * c) * V := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel_right₀ hp.ne',
          mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]

/-- Let `u ≥ 1` be measurable and suppose that `ν {u ≤ R} ≤ (K R^e)^d V` for all `R ≥ 1`, where
`K ≥ 0` and `V` is finite. Then `u^(-A)` is integrable for `A > e d`. -/
lemma New.integrable_rpow_neg_of_measure_sublevel_le (hu_meas : Measurable u)
    (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K) (hV : V ≠ ⊤)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) :
    Integrable (fun s : S ↦ u s ^ (-A)) ν := by
  -- The layer cake bound with `c = A / (A - e d)` is finite.
  have h_le : ∫⁻ s : S, .ofReal (u s ^ (-A)) ∂ν ≤ .ofReal (K ^ d * (A / (A - e * d))) * V :=
    lintegral_rpow_neg_le_of_measure_sublevel_le hu_meas hu hK h_vol hA
      (div_mul_cancel₀ A (sub_pos.2 hA).ne').ge
  refine ⟨(hu_meas.pow_const (-A)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (.of_forall fun s ↦ rpow_nonneg (zero_le_one.trans (hu s)) (-A))]
  exact h_le.trans_lt (by finiteness)

/-- Let `u ≥ 1` be measurable and suppose that `ν {u ≤ R} ≤ (K R^e)^d V` for all `R ≥ 1`, where
`K ≥ 0` and `V` is finite. If `e d < A` and `A ≤ c (A - e d)`, then `∫ u^(-A) dν ≤ K^d c V`. -/
lemma New.integral_rpow_neg_le_of_measure_sublevel_le (hu_meas : Measurable u)
    (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K) (hV : V ≠ ⊤)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    ∫ s : S, u s ^ (-A) ∂ν ≤ K ^ d * c * V.toReal := by
  have hc_nonneg : 0 ≤ c := by nlinarith [show (0 : ℝ) ≤ e * d by positivity]
  calc ∫ s : S, u s ^ (-A) ∂ν = (∫⁻ s : S, .ofReal (u s ^ (-A)) ∂ν).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (.of_forall fun s ↦ rpow_nonneg (zero_le_one.trans (hu s)) (-A))
          (hu_meas.pow_const (-A)).aestronglyMeasurable
    _ ≤ (ENNReal.ofReal (K ^ d * c) * V).toReal :=
        ENNReal.toReal_mono (by finiteness)
          (lintegral_rpow_neg_le_of_measure_sublevel_le hu_meas hu hK h_vol hA hc)
    _ = K ^ d * c * V.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Let `u ≥ 1` be measurable and suppose that `ν {u ≤ R} ≤ (K R^e)^d V` for all `R ≥ 1`, where
`K ≥ 0` and `V` is finite. If `e d < A` and `A ≤ c (A - e d)`, then `u^(-A)` is integrable and
`∫ u^(-A) dν ≤ K^d c V`. -/
lemma New.DiscreteSeries.integral_rpow_neg_le_of_measure_le {ν : Measure S} {u : S → ℝ} {K A c : ℝ}
    {e d : ℕ} {V : ENNReal} (hu_meas : Measurable u) (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K)
    (hV : V ≠ ⊤) (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    Integrable (fun s : S ↦ u s ^ (-A)) ν ∧ ∫ s : S, u s ^ (-A) ∂ν ≤ K ^ d * c * V.toReal :=
  ⟨integrable_rpow_neg_of_measure_sublevel_le hu_meas hu hK hV h_vol hA,
    integral_rpow_neg_le_of_measure_sublevel_le hu_meas hu hK hV h_vol hA hc⟩

end LayerCake

/-! ## Cocompact subgroups -/

/-! ## Tonelli for products, L² contractions, padded tuples and units -/

section IntegralOperators

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Fin _root_.Fintype

namespace New

variable {V Y X I A : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace X] [Monoid A]

/-! ### `L²` bounds of integral operators -/

/-- The finite family of kernels `k i : X → Y → ℂ`, integrated against `μ`, satisfies the bound
`∫ ∑ᵢ |∫ φ(y) kᵢ(x, y) dμ(y)|² dm(x) ≤ ∫ |φ|² dn` for every bounded measurable `φ : Y → ℂ`.
For measurable kernels that are integrable in `y`, this says that the integral operator from
`L²(Y, n)` to `L²(X, m)^I` has norm at most one on bounded functions. -/
def IsL2Contraction [Fintype I] (m : Measure X) (μ n : Measure Y) (k : I → X → Y → ℂ) : Prop :=
  ∀ (φ : Y → ℂ) (C : ℝ), Measurable φ → (∀ y : Y, ‖φ y‖ ≤ C) →
    ∫⁻ x : X, ∑ i : I, ‖∫ y : Y, φ y * k i x y ∂μ‖ₑ ^ 2 ∂m ≤ ∫⁻ y : Y, ‖φ y‖ₑ ^ 2 ∂n

/-! ### Padded tuples and units -/

open scoped _root_.Classical in
/-- The element `c` as a unit if it is invertible, and the unit `1` otherwise. -/
noncomputable def unitOrOne (c : A) : Aˣ := if h : IsUnit c then h.unit else 1

@[simp]
lemma unitOrOne_val (c : Aˣ) : unitOrOne (c : A) = c := by simp [unitOrOne]

end New

end IntegralOperators
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.PackingAndSobolev
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Packing bounds for separated points and Sobolev trace inequalities
The first results count and sum over points `f i` of a finite-dimensional real normed space `V` at
mutual distance at least `m > 0`. Here `d = finrank ℝ V`. The remaining results bound the value of a
function at a point by `L²` norms of the function and of its derivatives, first on an interval and
then at the corner of a cube.

## Main definitions and results

* `New.encard_le_of_separated`: at most `(1 + 2R/m)^d` such points lie in the ball `‖x‖ ≤ R`,
  where `R ≥ 0`, by comparing volumes.
* `New.tsum_le_of_separated`: if `u i ≥ 1`, `‖f i‖ ≤ R * u i`, `R ≥ 0`, `d < A` and
  `A ≤ c (A - d)`, then `∑ u i ^ (-A) ≤ (1 + 2R/m)^d * c`, by the layer bound
  `New.DiscreteSeries.integral_rpow_neg_le_of_measure_le`.
* `New.tsum_inv_pow_le_of_separated`: if the points satisfy `‖f i‖ ≥ m` and `n ≥ d + 2`, then
  `∑ ‖f i‖⁻¹ ^ n ≤ (5/m)^n`.
* `New.sobolev_trace`: if `‖g'‖ ≤ b` pointwise on `[0, ε]`, where `0 < ε ≤ 1`, then
  `‖g 0‖² ≤ ∫₀^ε (2/ε) (‖g‖² + b²)`.
* `New.sobolev_trace_cube`: its iteration over the coordinates of a cube `[0, ε] ^ D` and a
  parameter space, for functions `f i` indexed by the words `i` in a finite alphabet, where the
  norms of the partial derivatives of `f i` are bounded by `Λ ∑ l, ‖f (l :: i)‖`, the sum over the
  letters `l`.
-/

/-! ## Packing bounds and sums over separated points -/

section Packing

open _root_.Module _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Metric

namespace New

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {m R A c : ℝ}

/-- Packing bound: in a finite-dimensional real normed space `V`, if the points `f i`, for `i` in
`S`, have pairwise distances at least `m > 0` and norms at most `R`, with `R ≥ 0`, then `S` has
at most `(1 + 2R/m) ^ finrank ℝ V` elements. -/
lemma encard_le_of_separated (hm : 0 < m) (hR : 0 ≤ R) {S : Set I}
    (hf : S.Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖) (hf_le : ∀ i ∈ S, ‖f i‖ ≤ R) :
    S.encard ≤ ENNReal.ofReal ((1 + 2 * R / m) ^ finrank ℝ V) := by
  -- Volume count: the balls of radius `m / 2` around the points are disjoint and lie in the ball of
  -- radius `R + m / 2 = (1 + 2 * R / m) * (m / 2)` around `0`.
  borelize V
  have h_disj : Pairwise (Function.onFun Disjoint fun i : S ↦ ball (f i) (m / 2)) :=
    hf.subtype.mono fun i j hij ↦ ball_disjoint_ball (by simpa [dist_eq_norm] using hij)
  rw [← ENNReal.mul_le_mul_iff_left (measure_ball_pos addHaar (0 : V) (half_pos hm)).ne'
    measure_ball_ne_top]
  calc
    S.encard * addHaar (ball (0 : V) (m / 2)) = ∑' i : S, addHaar (ball (f i) (m / 2)) := by
      simp [addHaar_ball_center]
    _ ≤ addHaar (⋃ i : S, ball (f i) (m / 2)) :=
      tsum_meas_le_meas_iUnion_of_disjoint _ (by measurability) h_disj
    _ ≤ addHaar (ball (0 : V) ((1 + 2 * R / m) * (m / 2))) := measure_mono <|
      Set.iUnion_subset fun i : S ↦ ball_subset (by simpa [field] using hf_le i i.prop)
    _ = _ := addHaar.addHaar_ball_mul_of_pos 0 (by positivity) (m / 2)

end New

end Packing

/-! ## Sobolev trace inequality on an interval and at the corner of a cube -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.LineBundles
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
namespace GRHReadable.New.LandsIn end GRHReadable.New.LandsIn
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.LineBundle.IsIsomorphic end GRHReadable.New.LineBundle.IsIsomorphic
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Line bundles on schemes via ring-valued points: descent and the Picard group

Line bundles on a scheme `X` are described through ring-valued points `t : Spec A ⟶ X`, so that
restriction maps disappear. A function `f : New.PointFn X` gives an element of `A` for every such
point. `New.LandsIn t U` says that `t` lands in the open `U`, and `f` is regular on `U` when it is
natural in `A` on the points of `U`. The file shows that regular functions come from sections and
that functions, sections and frames descend along flat, surjective, quasi-compact morphisms, and it
defines the Picard group with its pull-back.

## Main definitions and results

* `New.LineBundle`: a line bundle as an open cover with a cocycle of regular functions, with the
  operations `New.LineBundle.pull`, `New.LineBundle.one`, `New.LineBundle.inv`,
  `New.LineBundle.mul`.
* `New.LineBundle.IsSection`, `New.LineBundle.IsFrame`, `New.LineBundle.IsIsomorphic`,
  `New.LineBundle.H0`: sections, nowhere vanishing sections, isomorphism, and the module of
  sections.
* `New.PointFn.exists_ofSection_glue`: descent of functions along a flat, surjective, quasi-compact
  morphism.
* `New.LineBundle.exists_isSection_eq_mul`, `New.LineBundle.exists_isFrame_of_fpqc`: descent of
  sections and of frames along a flat, surjective, quasi-compact morphism.
* `New.Pic`, `New.LineBundle.picClass`, `New.Pic.pull`: the Picard group, written additively, the
  class of a line bundle, and the pull-back along a morphism.
* `New.Pic.eq_zero_of_isLocalRing`: the Picard group of the spectrum of a local ring is trivial.

## Relation to the literature

These are standard facts on line bundles and faithfully flat descent, in the language of ring-valued
points.
-/

noncomputable section

/-! ## Functions on points, line bundles as cocycles, sections and frames -/

section LineBundles

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Spec _root_.RingHom

namespace New

variable {X Y Z : Scheme.{0}} {ι κ : Type}

/-! ### Functions on ring-valued points -/

/-- For a ring homomorphism `φ : R →+* B`, the induced morphism of schemes `Spec B ⟶ Spec R`. -/
abbrev specMap {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom φ)

/-- The morphism `t : Y ⟶ X` lands in the open `U`, that is, `t ⁻¹ᵁ U` is all of `Y`. -/
def LandsIn (t : Y ⟶ X) (U : X.Opens) : Prop := ⊤ ≤ t ⁻¹ᵁ U

/-- Functions on ring-valued points of `X`: rules attaching an element of `A` to every point
`Spec A ⟶ X`, for every ring `A`, with no compatibility required. -/
abbrev PointFn (X : Scheme) : Type 1 := ∀ A : CommRingCat, (Spec.{0} A ⟶ X) → A

variable {t : Y ⟶ X} {U : X.Opens} (f : PointFn X)

@[simp]
lemma landsIn_inf {V : X.Opens} : LandsIn t (U ⊓ V) ↔ LandsIn t U ∧ LandsIn t V := by
  rw [LandsIn, Scheme.Hom.preimage_inf, le_inf_iff, LandsIn, LandsIn]

@[simp]
lemma landsIn_top : LandsIn t ⊤ := le_rfl

@[simp]
lemma landsIn_preimage {s : Z ⟶ Y} : LandsIn s (t ⁻¹ᵁ U) ↔ LandsIn (s ≫ t) U := .rfl

lemma LandsIn.comp (ht : LandsIn t U) (a : Z ⟶ Y) : LandsIn (Y := Z) (a ≫ t) U := by
  simpa [LandsIn] using a.preimage_mono ht

/-- The function `f` is regular on `U`: for points `t : Spec A ⟶ X` landing in `U`, its value
commutes with all ring maps `φ : A ⟶ B`. -/
def PointFn.IsRegularOn (U : X.Opens) : Prop :=
  ∀ ⦃A B : CommRingCat⦄ (φ : A ⟶ B) (t : Spec A ⟶ X), LandsIn t U → f B (Spec.map φ ≫ t) = φ (f A t)

/-- For a point `t : Spec A ⟶ X` landing in `U`, the ring map `Γ(X, U) ⟶ A` evaluating sections
at `t`. -/
def PointFn.evalSection {A : CommRingCat} (t : Spec A ⟶ X) (h : LandsIn t U) : Γ(X, U) ⟶ A :=
  t.appLE U ⊤ h ≫ (Scheme.ΓSpecIso A).hom

open scoped _root_.Classical in
/-- The function on points given by a section `s` over `U`: its value at `t` is the pull-back of
`s` along `t` if `t` lands in `U`, and `0` otherwise. -/
def PointFn.ofSection : Γ(X, U) →ₙ+* PointFn X where
  toFun s _ t := if h : LandsIn t U then evalSection t h s else 0
  map_mul' := by aesop
  map_zero' := by aesop
  map_add' := by aesop

variable (X ι) in
/-- A line bundle on X as an open cover U_i with transition functions g_ij regular on U_i ∩ U_j,
satisfying g_ii = 1 and g_ij g_jk = g_ik (`opens i` is U_i, `transition i j` is g_ij). -/
@[ext]
structure LineBundle where
  /-- The open sets on which the bundle is trivialised. -/
  opens : ι → X.Opens
  /-- The transition functions, as functions on ring-valued points of `X`. -/
  transition : ι → ι → PointFn X
  /-- The open sets cover `X`. -/
  cover : ⨆ i : ι, opens i = ⊤ := by simp [← iSup_inf_iSup, ← iInf_iSup_eq_of_finite,
    LineBundle.cover]
  /-- The transition function g_ij is regular on U_i ∩ U_j. -/
  regular (i j : ι) : (transition i j).IsRegularOn (opens i ⊓ opens j) := by
    simp_all [PointFn.IsRegularOn, LineBundle.regular _ _ _ _]
  /-- The function g_ii is 1 at the points of U_i. -/
  transition_self (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) :
      LandsIn t (opens i) → transition i i A t = 1 := by
    simp +contextual [LineBundle.transition_self]
  /-- The cocycle condition g_ij g_jk = g_ik at the points of U_i ∩ U_j ∩ U_k. -/
  transition_trans (i j k : ι) (A : CommRingCat) (t : Spec A ⟶ X) :
      LandsIn t (opens i) → LandsIn t (opens j) → LandsIn t (opens k) →
      transition i j A t * transition j k A t = transition i k A t := by
    (try simp +contextual [LineBundle.transition_trans, ← Finset.prod_mul_distrib]) <;>
      grind [LineBundle.transition_trans]

variable (L : LineBundle X ι) (M : LineBundle X κ) (R : Type) [CommRing R] [X.Over (Spec ⟨R⟩)]
  (p : Y ⟶ X)

/-- For `p : Y ⟶ X` and a function `f` on ring-valued points of `X`, the function
`t ↦ f (t ≫ p)` on ring-valued points of `Y`. -/
@[simp]
def PointFn.pull (f : PointFn X) : PointFn Y :=
  fun (A : CommRingCat) (t : Spec A ⟶ Y) ↦ f A (t ≫ p)

/-- For a scheme `X` over `R`, a point `t : Spec A ⟶ X` makes `A` an `R`-algebra, and a scalar
`r : R` gives the function sending each such `t` to the image of `r` in `A`. -/
instance instAlgebraPointFn : Algebra R (PointFn X) :=
  toAlgebra (.pi fun _ ↦ .pi (· ≫ X ↘ Spec ⟨R⟩ |> preimage |>.hom))

namespace LineBundle

/-! ### Operations on line bundles -/

/-- The pull-back of the line bundle (U_i, g_ij) along p: Y → X, with cover p⁻¹U_i and
transition functions p*g_ij. -/
@[simps]
def pull : LineBundle Y ι where
  opens i := p ⁻¹ᵁ L.opens i
  transition i j := (L.transition i j).pull p
  cover := p.iSup_preimage_eq_top L.cover

/-- The trivial line bundle on X: the single open set X and the transition function 1. -/
@[simps]
def one {X : Scheme} : LineBundle X Unit where
  opens _ := ⊤
  transition _ _ := 1

/-- The dual line bundle: the same cover, with (i, j) transition function g_ji. -/
@[simps]
def inv : LineBundle X ι where
  opens := L.opens
  transition i j := L.transition j i

/-- The tensor product L ⊗ M: the cover by the intersections of an open of L with an open of M, with
products of transition functions. -/
@[simps]
def mul : LineBundle X (ι × κ) where
  opens i := L.opens i.1 ⊓ M.opens i.2
  transition i j := L.transition i.1 j.1 * M.transition i.2 j.2

/-! ### Sections -/

/-- The family (s_i) is a global section of L: each s_i is regular on U_i, and s_i = g_ij s_j at
points landing in U_i and U_j. -/
def IsSection (s : ι → PointFn X) : Prop :=
  (∀ i : ι, (s i).IsRegularOn (L.opens i)) ∧
  ∀ (i j : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) → LandsIn t (L.opens j) →
    s i A t = L.transition i j A t * s j A t

/-- The family s is a nowhere vanishing global section of L: a section with s_i a unit at every
point landing in U_i. -/
def IsFrame (s : ι → PointFn X) : Prop :=
  L.IsSection s ∧
  ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) → IsUnit (s i A t)

/-- The line bundles L and M are isomorphic: L ⊗ M⁻¹ has a nowhere vanishing global section. -/
def IsIsomorphic : Prop := ∃ u : ι × κ → PointFn X, (L.mul M.inv).IsFrame u

/-- The R-module of global sections of L, for a scheme X over R. Each s_i is normalised to be zero
at the points that do not land in U_i. -/
def H0 : Submodule R (ι → PointFn X) where
  carrier :=
    {s : ι → PointFn X |
      L.IsSection s ∧
      ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), ¬LandsIn t (L.opens i) → s i A t = 0}
  add_mem' := by
    simp [IsSection, PointFn.IsRegularOn]
    grind
  zero_mem' := by simp [IsSection, PointFn.IsRegularOn]
  smul_mem' := by
    -- at a point `t` a scalar acts by multiplication with its image in the ring of `t`
    simp [IsSection, PointFn.IsRegularOn, HSMul.hSMul, SMul.smul]
    grind

end LineBundle

end New

end LineBundles

namespace New

/-!
## Gluing of morphisms, evaluation of sections and fpqc descent

* `New.PointFn.IsRegularOn.ext_of_dominant_of_isOpenCover`: regular functions are determined by
  their pull-backs along a quasi-compact, scheme-theoretically dominant morphism.
-/

section PointFunctions

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TopologicalSpace.Opens _root_.AlgebraicGeometry.Scheme _root_.TopCat.Presheaf _root_.CategoryTheory.Hom _root_.AlgebraicGeometry.Scheme.Hom _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.EffectiveEpi _root_.CategoryTheory.Category _root_.IsLocalRing _root_.AlgebraicGeometry.IsOpenImmersion
open _root_.TopologicalSpace (IsOpenCover)

variable {X Y : Scheme} {κ : Type}
  {U : X.Opens} {A B : CommRingCat} {f g : PointFn X} {t : Spec A ⟶ X} (p : Y ⟶ X) (s : Γ(X, U))

/-! ### Points that land in an open -/

lemma LandsIn.mono {t : Y ⟶ X} {V : X.Opens} (ht : LandsIn t U) (h_le : U ≤ V) : LandsIn t V :=
  ht.trans (t.preimage_mono h_le)

/-- For a local ring `B`, a point `z : Spec B ⟶ X` lands in `U` exactly when the image of the closed
point lies in `U`. -/
lemma landsIn_iff_mem {z : Spec B ⟶ X} [IsLocalRing B] : LandsIn z U ↔ z (closedPoint B) ∈ U :=
  top_le_iff.trans closed_point_mem_iff.symm

/-- For a local ring `B`, a point `t : Spec B ⟶ Y` lands in some member of an open cover `V` of
`Y`. -/
lemma exists_landsIn_of_isOpenCover {V : κ → Y.Opens} (hV : IsOpenCover V) [IsLocalRing B]
    (t : Spec B ⟶ Y) : ∃ i : κ, LandsIn t (V i) := by
  simpa only [landsIn_iff_mem] using hV.exists_mem (t (closedPoint B))

lemma LineBundle.isOpenCover (M : LineBundle Y κ) : IsOpenCover M.opens := M.cover

/-- For a local ring `B`, a point `t : Spec B ⟶ Y` lands in some member of the open cover
`M.opens` of `Y`. -/
lemma LineBundle.exists_landsIn (M : LineBundle Y κ) [IsLocalRing B] (t : Spec B ⟶ Y) :
    ∃ i : κ, LandsIn t (M.opens i) := exists_landsIn_of_isOpenCover M.isOpenCover t

/-- A morphism that factors through `Spec Γ(X, U) ⟶ X`, for an affine open `U`, lands in `U`. -/
lemma landsIn_fromSpec (hU : IsAffineOpen U) (t : Y ⟶ Spec Γ(X, U)) :
    LandsIn (Y := Y) (t ≫ hU.fromSpec) U := by simp [LandsIn, hU.fromSpec_preimage_self]

/-- A morphism that factors through the inclusion of `U` lands in `U`. -/
lemma landsIn_comp_incl {t : Y ⟶ U} : LandsIn (Y := Y) (t ≫ U.ι) U := by simp [LandsIn]

lemma landsIn_iInf {V : κ → X.Opens} (p : Y ⟶ X) [Finite κ] :
    LandsIn p (iInf V) ↔ ∀ a : κ, LandsIn p (V a) := by simp [LandsIn, ← coe_inj, coe_iInf]

/-! ### Testing and gluing on a cover -/

lemma isOpenCover_top : IsOpenCover fun _ : Unit ↦ (⊤ : Y.Opens) := iSup_const

lemma isOpenCover_preimage {V : κ → X.Opens} (hV : IsOpenCover V) (p : Y ⟶ X) :
    IsOpenCover fun i : κ ↦ p ⁻¹ᵁ V i := p.iSup_preimage_eq_top hV

/-- The intersections of the members of two open covers form an open cover. -/
lemma isOpenCover_inf {ι : Type} {V : κ → Y.Opens} {W : ι → Y.Opens} (hV : IsOpenCover V)
    (hW : IsOpenCover W) : IsOpenCover fun i : κ × ι ↦ V i.1 ⊓ W i.2 := by
  rw [IsOpenCover, ← iSup_inf_iSup, hV.iSup_eq_top, hW.iSup_eq_top, top_inf_eq]

/-- Two morphisms from `Y` are equal if they agree on every ring-valued point that lands in a member
of an open cover `V` of `Y`. -/
lemma hom_ext_of_isOpenCover {V : κ → Y.Opens} (hV : IsOpenCover V) {f g : Y ⟶ X}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (V i) → t ≫ f = t ≫ g) :
    f = g := by
  -- The members of an affine refinement of the cover are such points.
  let 𝒰 : Y.OpenCover := (Y.openCoverOfIsOpenCover V hV).affineRefinement.openCover
  exact 𝒰.hom_ext f g fun k ↦ h k.1 _ (𝒰.f k) landsIn_comp_incl

lemma hom_ext_of_points {f g : Y ⟶ X}
    (h : ∀ (A : CommRingCat) (t : Spec A ⟶ Y), t ≫ f = t ≫ g) : f = g :=
  hom_ext_of_isOpenCover isOpenCover_top fun _ A t _ ↦ h A t

/-- Gluing on an open cover `V` of `Y`. Attach to each point `t : Spec A ⟶ Y` landing in
`V i` (that is, with image inside it) a morphism `F i A t _ : Spec A ⟶ X`, compatibly with
ring maps `φ : A ⟶ B` and change of the index `i`. Then some `f : Y ⟶ X` has `t ≫ f = F i A t _`
for all such `t`. -/
lemma exists_hom_of_cover {V : κ → Y.Opens} (hV : IsOpenCover V)
    (F : (i : κ) → (A : CommRingCat) → (t : Spec A ⟶ Y) → LandsIn t (V i) → (Spec A ⟶ X))
    (h : ∀ (i j : κ) (A B : CommRingCat) (φ : A ⟶ B) (t : Spec A ⟶ Y)
      (hi : LandsIn t (V i)) (hj : LandsIn (Spec.map φ ≫ t) (V j)),
      F j B (Spec.map φ ≫ t) hj = Spec.map φ ≫ F i A t hi) :
    ∃ f : Y ⟶ X, ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y) (hi : LandsIn t (V i)),
      t ≫ f = F i A t hi := by
  -- Every morphism of affine schemes comes from a ring map, so `h` applies to it.
  have h_hom (i j : κ) {A B : CommRingCat} (x : Spec B ⟶ Spec A) {t : Spec A ⟶ Y}
      (hi : LandsIn t (V i)) (hj : LandsIn (x ≫ t) (V j)) :
      x ≫ F i A t hi = F j B (x ≫ t) hj := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective x
    exact (h i j A B φ t hi hj).symm
  -- Two points `t`, `s` give morphisms that agree on the fibre product of `t` and `s`: test on
  -- ring-valued points `r` of it, where both are `F j` of the common point.
  have agree {i j : κ} {A B : CommRingCat} {t : Spec A ⟶ Y} {s : Spec B ⟶ Y}
      (hi : LandsIn t (V i)) (hj : LandsIn s (V j)) :
      fst t s ≫ F i A t hi = snd t s ≫ F j B s hj := by
    refine hom_ext_of_points fun C r ↦ ?_
    have hj_fst : LandsIn ((r ≫ fst t s) ≫ t) (V j) := by
      simpa [condition] using hj.comp (r ≫ snd t s)
    rw [← assoc, ← assoc, h_hom i j _ hi hj_fst, h_hom j j _ hj (hj.comp _)]
    simp only [assoc, condition]
  -- Glue along an affine refinement of the cover.
  let 𝒰 : Y.OpenCover := (Y.openCoverOfIsOpenCover V hV).affineRefinement.openCover
  let G (k : 𝒰.I₀) : 𝒰.X k ⟶ X := F k.1 _ (𝒰.f k) landsIn_comp_incl
  have hG (k l : 𝒰.I₀) : fst (𝒰.f k) (𝒰.f l) ≫ G k = snd (𝒰.f k) (𝒰.f l) ≫ G l :=
    agree landsIn_comp_incl landsIn_comp_incl
  refine ⟨𝒰.glueMorphisms G hG, fun i A t hi ↦ ?_⟩
  -- Compare the glued morphism with `F i A t hi` on the pull-back of the cover along `t`.
  refine Cover.hom_ext (𝒰.pullback₁ t) _ _ fun k : 𝒰.I₀ ↦ ?_
  change fst t (𝒰.f k) ≫ t ≫ 𝒰.glueMorphisms G hG = fst t (𝒰.f k) ≫ F i A t hi
  rw [condition_assoc, 𝒰.ι_glueMorphisms]
  exact (agree hi landsIn_comp_incl).symm

/-- `U ≤ W` holds if every ring-valued point that lands in `U` and in a member of an open cover
`V` of `Y` lands in `W`. -/
lemma le_of_cover {V : κ → Y.Opens} (hV : IsOpenCover V) {U W : Y.Opens}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (V i) → LandsIn t U →
      LandsIn t W) : U ≤ W := by
  -- Test on the point `Spec 𝒪_x → Y`, which lies in an open exactly when `x` does.
  intro x hx
  obtain ⟨i, hi⟩ := exists_landsIn_of_isOpenCover hV (Y.fromSpecStalk x)
  simpa [landsIn_iff_mem] using h i _ _ hi (by simpa [landsIn_iff_mem] using hx)

/-! ### Effective epimorphisms -/

/-- A quasi-compact effective epimorphism of schemes is scheme-theoretically dominant. -/
instance instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions [EffectiveEpi p] [QuasiCompact p] : IsSchemeTheoreticallyDominant p := by
  -- `p` factors through the closed immersion of its image, which is thus an isomorphism.
  have : IsIso p.imageι := ExtremalEpi.isIso p p.toImage p.imageι p.toImage_imageι
  have h_ker : p.imageι.ker = ⊥ := p.imageι.ker_eq_bot_of_isIso
  exact ⟨by rwa [IdealSheafData.ker_subschemeι] at h_ker⟩

namespace PointFn

/-! ### Evaluation of sections -/

/-- At a point `t` that lands in `U`, the function of a section `s` is evaluation of `s` at `t`. -/
lemma ofSection_eq (h : LandsIn t U) (s : Γ(X, U)) : ofSection s A t = evalSection t h s :=
  dif_pos h

lemma ofSection_eq_zero (h : ¬LandsIn t U) (s : Γ(X, U)) : ofSection s A t = 0 := dif_neg h

/-- Let `W ≤ p ⁻¹ᵁ U`, let `s` be a section over `U`, and let the point `x` land in `W`. The value
at `x` of the pull-back of `s` along `p`, restricted to `W`, is the value of `s` at `x ≫ p`. -/
lemma ofSection_appLE {x : Spec A ⟶ Y} (p : Y ⟶ X) {W : Y.Opens} (h_le : W ≤ p ⁻¹ᵁ U)
    (s : Γ(X, U)) (h : LandsIn x W) :
    ofSection (p.appLE U W h_le s) A x = ofSection s A (x ≫ p) := by
  have h_comp : LandsIn (x ≫ p) U := landsIn_preimage.1 (h.mono h_le)
  have h_eval : evalSection (x ≫ p) h_comp = p.appLE U W h_le ≫ evalSection x h :=
    (appLE_comp_appLE_assoc x p U W ⊤ h_le h (ΓSpecIso A).hom).symm
  simp [ofSection_eq h, ofSection_eq h_comp, h_eval]

lemma isRegularOn_ofSection : (ofSection s).IsRegularOn U := by
  intro A B φ t ht
  have h_eval : evalSection (Spec.map φ ≫ t) (ht.comp _) = evalSection t ht ≫ φ := by
    rw [evalSection, evalSection, assoc, ← ΓSpecIso_naturality, appTop, app_eq_appLE]
    exact (appLE_comp_appLE_assoc (Spec.map φ) t U ⊤ ⊤ ht le_rfl (ΓSpecIso B).hom).symm
  simp [ofSection_eq (ht.comp _), ofSection_eq ht, h_eval]

/-- At a point that lands in `V`, a section over `U` and its restriction to `V` have the same
value. -/
lemma ofSection_map {V : X.Opens} (i : Opposite.op U ⟶ Opposite.op V) (ht : LandsIn t V) :
    ofSection (U := V) (X.presheaf.map i s) A t = ofSection s A t := by
  -- restriction is pull-back along the identity of `X`
  have h_res : X.presheaf.map i = appLE (𝟙 X) U V (leOfHom i.unop) := by
    rw [appLE, Subsingleton.elim i (homOfLE (leOfHom i.unop)).op]
    exact (id_comp _).symm
  rw [h_res, ofSection_appLE (𝟙 X) _ s ht, comp_id]

/-- For `x ∈ U`, the point `Spec 𝒪_x ⟶ X` lands in `U`. -/
lemma landsIn_fromSpecStalk {x : X} (hx : x ∈ U) : LandsIn (X.fromSpecStalk x) U := by
  simpa [landsIn_iff_mem] using hx

/-- A point of an affine open `U` is `Spec` of its evaluation map, followed by
`Spec Γ(X, U) → X`. -/
lemma map_evalSection_fromSpec (hU : IsAffineOpen U) (h : LandsIn t U) :
    Spec.map (evalSection t h) ≫ hU.fromSpec = t := by
  simp [evalSection, hU.SpecMap_appLE_fromSpec t (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top]

/-- At the point of an affine open `U` given by a ring map `φ : Γ(X, U) ⟶ A`, the value of `s` is
`φ s`. -/
@[simp]
lemma ofSection_map_fromSpec (hU : IsAffineOpen U) (s : Γ(X, U)) (φ : Γ(X, U) ⟶ A) :
    ofSection s A (Spec.map φ ≫ hU.fromSpec) = φ s := by
  have h_eval : evalSection (Spec.map φ ≫ hU.fromSpec) (landsIn_fromSpec hU _) = φ := by
    apply map_injective
    rw [← cancel_mono hU.fromSpec, map_evalSection_fromSpec]
  rw [ofSection_eq (landsIn_fromSpec hU _), h_eval]

/-- For `x ∈ U`, the value of a section `s` over `U` at the point `Spec 𝒪_x ⟶ X` is the germ of
`s` at `x`. -/
lemma ofSection_fromSpecStalk {x : X} (hx : x ∈ U) (s : Γ(X, U)) :
    ofSection s (X.presheaf.stalk x) (X.fromSpecStalk x) = X.presheaf.germ U x hx s := by
  have h_eval : evalSection (X.fromSpecStalk x) (landsIn_fromSpecStalk hx) =
      X.presheaf.germ U x hx := by
    -- the two restriction maps that occur compose to the identity of `Γ(Spec 𝒪_x, ⊤)`
    simp [evalSection, appLE, fromSpecStalk_app hx, ← Functor.map_comp_assoc,
      Subsingleton.elim _ (𝟙 _)]
  rw [ofSection_eq (landsIn_fromSpecStalk hx), h_eval]

/-- A point of `U` lands in the basic open of the section `s` exactly when the value of `s` there
is a unit. -/
lemma landsIn_basicOpen (h : LandsIn t U) (s : Γ(X, U)) :
    LandsIn t (X.basicOpen s) ↔ IsUnit (ofSection s A t) := by
  -- The preimage of the basic open of `s` is the basic open of its value `a` in `A`, and the
  -- latter is all of `Spec A` exactly when `a` generates the unit ideal.
  have h_preimage : t ⁻¹ᵁ X.basicOpen s = PrimeSpectrum.basicOpen (evalSection t h s) := by
    rw [← top_inf_eq (t ⁻¹ᵁ X.basicOpen s), ← basicOpen_appLE t ⊤ U h s]
    exact basicOpen_eq_of_affine' (t.appLE U ⊤ h s)
  have h_unit (a : A) : PrimeSpectrum.basicOpen a = ⊤ ↔ IsUnit a := by
    simpa using PrimeSpectrum.iSup_basicOpen_eq_top_iff (f := ![a])
  rw [LandsIn, top_le_iff, h_preimage, ofSection_eq h]
  exact h_unit _

/-- The value at `t` of the pull-back of a global section `c` along `p : Y ⟶ X` is the value of `c`
at `t ≫ p`. -/
lemma ofSection_appTop (c : Γ(X, ⊤)) (A : CommRingCat) (t : Spec A ⟶ Y) :
    ofSection (p.appTop c) A t = ofSection c A (t ≫ p) := rfl

/-- An element `r` of a ring `B`, read as a global section of `Spec B`, has the value `φ r` at the
point given by a ring map `φ : B ⟶ A`. -/
lemma ofSection_ΓSpecIso_inv (φ : B ⟶ A) (r : B) :
    ofSection ((ΓSpecIso B).inv r) A (Spec.map φ) = φ r := by
  have h_eval : evalSection (Spec.map φ) landsIn_top = (ΓSpecIso B).hom ≫ φ :=
    ΓSpecIso_naturality φ
  rw [ofSection_eq landsIn_top, h_eval, CommRingCat.comp_apply, Iso.inv_hom_id_apply]

/-- A global section `c` of the open subscheme `U`, read as a section of `X` over `U`, has at
`x ≫ U.ι` the value of `c` at `x`. -/
lemma ofSection_topIso_hom (c : Γ(U, ⊤)) (x : Spec A ⟶ U.toScheme) :
    ofSection (U.topIso.hom c) A (x ≫ U.ι) = ofSection c A x := by
  have h_pull : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := U.ι_appLE U ⊤ (by simp)
  rw [← ofSection_appLE U.ι (by simp) _ landsIn_top, h_pull, Iso.hom_inv_id_apply]

/-- Descent of functions along a flat, surjective, quasi-compact `p : Y ⟶ X`. Let `V` be an open
cover of `Y`. If the functions `f a`, regular on `p ⁻¹ᵁ U ⊓ V a`, agree at points with the same
image in `X`, they are pull-backs of one section over `U`. -/
lemma exists_ofSection_glue (p : Y ⟶ X) [Flat p] [Surjective p] [QuasiCompact p]
    {V : κ → Y.Opens} (hV : IsOpenCover V) (f : κ → PointFn Y)
    (hf : ∀ a : κ, IsRegularOn (f a) (p ⁻¹ᵁ U ⊓ V a))
    (h : ∀ (a b : κ) (A : CommRingCat) (t s : Spec A ⟶ Y), t ≫ p = s ≫ p → LandsIn (t ≫ p) U →
      LandsIn t (V a) → LandsIn s (V b) → f a A t = f b A s) :
    ∃ s : Γ(X, U), ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y),
      LandsIn (t ≫ p) U → LandsIn t (V a) → ofSection s A (t ≫ p) = f a A t := by
  -- A function is a morphism to the affine line `𝔸 = Spec ℤ[T]`. Glue the `f a` to a morphism
  -- `q` on `p ⁻¹ᵁ U`, descend it along the effective epimorphism `p ⁻¹ᵁ U → U`, and pull back `T`.
  have in_U {Z : Scheme} (r : Z ⟶ Limits.pullback p U.ι) : LandsIn ((r ≫ fst p U.ι) ≫ p) U := by
    simpa only [assoc, condition] using landsIn_comp_incl (t := r ≫ snd p U.ι)
  let 𝔸 : Scheme := Spec (CommRingCat.of (FreeCommRing (Fin 1)))
  obtain ⟨q, hq⟩ : ∃ q : Limits.pullback p U.ι ⟶ 𝔸,
      ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Limits.pullback p U.ι),
        LandsIn t (fst p U.ι ⁻¹ᵁ V a) →
        t ≫ q = specMap (FreeCommRing.lift ![f a A (t ≫ fst p U.ι)]) := by
    refine exists_hom_of_cover (isOpenCover_preimage hV _) _ fun i j A B φ t hi hj ↦ ?_
    have natural : f j B ((map φ ≫ t) ≫ fst p U.ι) = φ (f i A (t ≫ fst p U.ι)) := by
      rw [← hf i φ _ (landsIn_inf.2 ⟨in_U t, landsIn_preimage.1 hi⟩), ← assoc]
      exact h j i B _ _ rfl (in_U _) hj (landsIn_preimage.1 (hi.comp _))
    rw [← map_comp]
    -- both ring maps send the variable to the value in `natural`
    refine congrArg Spec.map (CommRingCat.hom_ext (FreeCommRing.hom_ext fun k ↦ ?_))
    simpa using natural
  -- By `h`, the morphism `q` is constant on the fibres of `p`.
  have descends {Z : Scheme} (a b : Z ⟶ Limits.pullback p U.ι)
      (hab : a ≫ snd p U.ι = b ≫ snd p U.ι) : a ≫ q = b ≫ q := by
    refine hom_ext_of_isOpenCover (isOpenCover_inf (isOpenCover_preimage hV (a ≫ fst p U.ι))
      (isOpenCover_preimage hV (b ≫ fst p U.ι))) fun i A r hr ↦ ?_
    -- At a point `r` of `Z`, `hq` computes both sides; `r ≫ a` and `r ≫ b` have the same image
    -- in `X` by `hab` and `condition`, so the values of the `f` there agree by `h`.
    obtain ⟨ha, hb⟩ : LandsIn ((r ≫ a) ≫ fst p U.ι) (V i.1) ∧
        LandsIn ((r ≫ b) ≫ fst p U.ι) (V i.2) := by simpa using hr
    have h_image : ((r ≫ a) ≫ fst p U.ι) ≫ p = ((r ≫ b) ≫ fst p U.ι) ≫ p := by
      simp [condition, reassoc_of% hab]
    rw [← assoc, ← assoc, hq i.1 A _ ha, hq i.2 A _ hb, h i.1 i.2 A _ _ h_image (in_U _) ha hb]
  let d : U.toScheme ⟶ 𝔸 := desc (snd p U.ι) q descends
  let T : Γ(𝔸, ⊤) := (ΓSpecIso _).inv (FreeCommRing.of 0)
  refine ⟨U.topIso.hom (d.appTop T), fun a A t ht hta ↦ ?_⟩
  -- Factor `t ≫ p` through `U`, and `t` through the fibre product.
  obtain ⟨tU, htU⟩ : ∃ tU : Spec A ⟶ U.toScheme, tU ≫ U.ι = t ≫ p :=
    ⟨_, IsOpenImmersion.lift_fac U.ι (t ≫ p)
      (by simpa [Set.range_subset_iff] using fun y ↦ ht (mem_top y))⟩
  have value : tU ≫ d = specMap (FreeCommRing.lift ![f a A t]) := by
    rw [← lift_snd t tU htU.symm, assoc, fac,
      hq a A (Limits.pullback.lift t tU htU.symm) (by rwa [landsIn_preimage, lift_fst]), lift_fst]
  -- The value of `d^* T` at `tU` is the value of `T` at `tU ≫ d`, which is `f a A t` by `value`.
  rw [← htU, ofSection_topIso_hom, ofSection_appTop, value, ofSection_ΓSpecIso_inv]
  simp

namespace IsRegularOn

/-! ### Regular functions -/

/-- A function that is regular on `U` agrees, at the points of `U`, with the function of a section
over `U`. -/
lemma exists_ofSection (hf : f.IsRegularOn U) :
    ∃ s : Γ(X, U), ∀ (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t U → ofSection s A t = f A t := by
  -- this is descent along the identity of `X`, with the cover of `X` by one open
  simpa using exists_ofSection_glue (𝟙 X) isOpenCover_top (fun _ ↦ f)
    (fun _ ↦ by simpa [IsRegularOn] using hf) (by simp +contextual)

/-- If `f` is regular on `U`, its pull-back along `p : Y ⟶ X` is regular on the preimage of `U`. -/
lemma pull (hf : f.IsRegularOn U) : (f.pull p).IsRegularOn (p ⁻¹ᵁ U) := by aesop_cat

lemma mono (hf : f.IsRegularOn U) {V : X.Opens} (h_le : V ≤ U) : f.IsRegularOn V :=
  fun _ _ φ t ht ↦ hf φ t (ht.mono h_le)

lemma mul (hf : f.IsRegularOn U) {V : X.Opens} (hg : g.IsRegularOn V) :
    (f * g).IsRegularOn (U ⊓ V) := by
  intro A B φ t ht
  obtain ⟨htU, htV⟩ : LandsIn t U ∧ LandsIn t V := landsIn_inf.1 ht
  simp [hf φ t htU, hg φ t htV]

/-- Let `p : Y ⟶ X` be quasi-compact and scheme-theoretically dominant, and let `V` be an open
cover of `Y`. Functions `f`, `g` regular on `U` agree at the points of `U` if their pull-backs
agree at the points of each `p ⁻¹ᵁ U ⊓ V a`. -/
lemma ext_of_dominant_of_isOpenCover (p : Y ⟶ X) [IsSchemeTheoreticallyDominant p]
    [QuasiCompact p] (hf : f.IsRegularOn U) (hg : g.IsRegularOn U)
    {V : κ → Y.Opens} (hV : IsOpenCover V)
    (h : ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn (t ≫ p) U → LandsIn t (V a) →
      f A (t ≫ p) = g A (t ≫ p))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) : f A t = g A t := by
  -- `f` and `g` come from sections `s`, `s'` over `U`, and pulling back sections along `p` is
  -- injective. The pull-backs have the same germ at every point `x` of `p ⁻¹ᵁ U`.
  obtain ⟨s, hs⟩ := hf.exists_ofSection
  obtain ⟨s', hs'⟩ := hg.exists_ofSection
  have sections_eq : s = s' := by
    refine p.app_injective _ (section_ext Y.sheaf _ _ _ fun x hx ↦ ?_)
    have in_U : LandsIn (Y.fromSpecStalk x) (p ⁻¹ᵁ U) := landsIn_fromSpecStalk hx
    obtain ⟨a, ha⟩ := exists_landsIn_of_isOpenCover hV (Y.fromSpecStalk x)
    -- germs are values at the point `Spec 𝒪_x → Y`, where `h` applies
    change Y.presheaf.germ (p ⁻¹ᵁ U) x hx (p.app U s) = Y.presheaf.germ (p ⁻¹ᵁ U) x hx (p.app U s')
    rw [← ofSection_fromSpecStalk hx, ← ofSection_fromSpecStalk hx, app_eq_appLE,
      ofSection_appLE p le_rfl s in_U, ofSection_appLE p le_rfl s' in_U, hs _ _ in_U, hs' _ _ in_U]
    exact h a _ _ in_U ha
  rw [← hs A t ht, ← hs' A t ht, sections_eq]

/-- Let `p : Y ⟶ X` be quasi-compact and scheme-theoretically dominant, and let `M` be a line
bundle on `Y`. Functions `f`, `g` regular on `U` agree at the points of `U` if their pull-backs
agree at the points of each `p ⁻¹ᵁ U ⊓ M.opens a`. -/
lemma ext_of_dominant (p : Y ⟶ X) (hf : f.IsRegularOn U) (hg : g.IsRegularOn U)
    (M : LineBundle Y κ) [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    (h : ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn (t ≫ p) U → LandsIn t (M.opens a) →
      f A (t ≫ p) = g A (t ≫ p))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) : f A t = g A t :=
  hf.ext_of_dominant_of_isOpenCover p hg M.isOpenCover h A t ht

end IsRegularOn

end PointFn

end PointFunctions

/-!
## Descent of sections and frames, the Picard group and its pull-back

* `New.LineBundle.IsIsomorphic.exists_isFrame`, `New.LineBundle.IsIsomorphic.mul`: having a frame
  is invariant under isomorphism, and isomorphism is compatible with tensor products.
-/

section PicardGroup

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.PointFn _root_.Ring _root_.GRHReadable.New.LandsIn _root_.GRHReadable.New.LineBundle

variable {X Y Z : Scheme} {ι κ : Type}
  {A : CommRingCat} {L : LineBundle X ι} {M : LineBundle X κ} {u s : ι → PointFn X}
  (K : LineBundle X ι) (p : Y ⟶ X) (q : Z ⟶ Y)

namespace LineBundle

/-- At the points of `K.opens i ⊓ K.opens j` the transition functions `K.transition i j` and
`K.transition j i` of a line bundle are inverse to each other. -/
lemma transition_mul_transition {i j : ι} {t : Spec A ⟶ X} (hi : LandsIn t (K.opens i))
    (hj : LandsIn t (K.opens j)) : K.transition i j A t * K.transition j i A t = 1 := by
  rw [K.transition_trans i j i A t hi hj hi, K.transition_self i A t hi]

/-- A transition function `K.transition i j` of a line bundle is a unit at the points of
`K.opens i ⊓ K.opens j`. -/
lemma isUnit_transition {i j : ι} {t : Spec A ⟶ X} (hi : LandsIn t (K.opens i))
    (hj : LandsIn t (K.opens j)) : IsUnit (K.transition i j A t) :=
  IsUnit.of_mul_eq_one (K.transition j i A t) (transition_mul_transition K hi hj)

@[simp]
lemma pull_comp : K.pull (q ≫ p) = (K.pull p).pull q := rfl

@[simp]
lemma pull_id : K.pull (𝟙 X) = K := rfl

/-- Let `π : Y ⟶ X` be flat, surjective and quasi-compact, and let `u` be a section of the
pullback of `M ⊗ L⁻¹` along `π` whose value at a point of `Y` depends only on its image in `X`.
Then the product of `u` with a section `s` of `L` descends to a section `r` of `M`, with `r i`
zero at the points that do not land in `M.opens i`. -/
lemma exists_isSection_eq_mul (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull π).IsSection u) (hs : L.IsSection s)
    (h_fibre : ∀ (i : κ × ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) ((M.mul L.inv).opens i) → u i B t = u i B t') :
    ∃ r : κ → PointFn X,
      M.IsSection r ∧
      (∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ X), ¬LandsIn t (M.opens i) → r i A t = 0) ∧
      ∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
        LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) →
          r i A (t ≫ π) = u (i, a) A t * s a A (t ≫ π) := by
  obtain ⟨u_regular, u_eq⟩ := hu
  obtain ⟨s_regular, s_eq⟩ := hs
  -- For fixed `i`, the products `u (i, a) * s a` agree at points with the same image, so they
  -- descend to one function `r i` over `M.opens i`.
  have h_descend (i : κ) : ∃ r : Γ(X, M.opens i),
      ∀ (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
        LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) →
          ofSection r A (t ≫ π) = u (i, a) A t * s a A (t ≫ π) := by
    refine exists_ofSection_glue π (L.pull π).isOpenCover (fun a ↦ u (i, a) * (s a).pull π) ?_ ?_
    · exact fun a ↦ ((u_regular (i, a)).mul ((s_regular a).pull π)).mono
        (le_inf le_rfl inf_le_right)
    · intro a b B t t' h_image hi ha hb
      have ha' : LandsIn (t ≫ π) (L.opens a) := by simpa using ha
      have hb' : LandsIn (t ≫ π) (L.opens b) := by simpa [h_image] using hb
      have hu_eq : u (i, a) B t = L.transition b a B (t ≫ π) * u (i, b) B t := by
        simpa [M.transition_self i B _ hi] using
          u_eq (i, a) (i, b) B t (by simp [hi, ha']) (by simp [hi, hb'])
      have hs_eq : s a B (t ≫ π) = L.transition a b B (t ≫ π) * s b B (t ≫ π) :=
        s_eq a b B _ ha' hb'
      have h_transition : L.transition b a B (t ≫ π) * L.transition a b B (t ≫ π) = 1 :=
        transition_mul_transition L hb' ha'
      have h_same : u (i, b) B t = u (i, b) B t' :=
        h_fibre (i, b) B t t' h_image (by simp [hi, hb'])
      simp only [Pi.mul_apply, PointFn.pull, ← h_image, hu_eq, hs_eq, ← h_same]
      linear_combination (u (i, b) B t * s b B (t ≫ π)) * h_transition
  choose r hr using h_descend
  have r_sec : M.IsSection fun i : κ ↦ ofSection (r i) := by
    refine ⟨fun i ↦ isRegularOn_ofSection _, fun i j A t hi hj ↦ ?_⟩
    -- `r i = transition i j * r j` can be tested after composing with `π`, on the cover of
    -- `L.pull π`
    have h_right : (M.transition i j * ofSection (r j)).IsRegularOn (M.opens i ⊓ M.opens j) :=
      ((M.regular i j).mul (isRegularOn_ofSection (r j))).mono (by simp)
    refine ((isRegularOn_ofSection (r i)).mono inf_le_left).ext_of_dominant_of_isOpenCover π h_right
      (L.pull π).isOpenCover (fun a B x hx ha ↦ ?_) A t (landsIn_inf.2 ⟨hi, hj⟩)
    obtain ⟨hxi, hxj⟩ := landsIn_inf.1 hx
    have hxa : LandsIn (x ≫ π) (L.opens a) := by simpa using ha
    have hu_eq : u (i, a) B x = M.transition i j B (x ≫ π) * u (j, a) B x := by
      simpa [L.transition_self a B _ hxa] using
        u_eq (i, a) (j, a) B x (by simp [hxi, hxa]) (by simp [hxj, hxa])
    rw [Pi.mul_apply, Pi.mul_apply, hr i a B x hxi hxa, hr j a B x hxj hxa, hu_eq, mul_assoc]
  exact ⟨fun i ↦ ofSection (r i), r_sec, fun i A t ht ↦ ofSection_eq_zero ht (r i), hr⟩

/-- Let `p : Y ⟶ X` be surjective. A section `r` of `M` is a frame if its pullback along `p` is
the product of a frame `u` of the pullback of `M ⊗ L⁻¹` and the pullback of a frame `s` of `L`. -/
lemma IsSection.isFrame_of_eq_mul (p : Y ⟶ X) [Surjective p] {r : κ → PointFn X}
    (hr : M.IsSection r) {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull p).IsFrame u)
    (hs : L.IsFrame s)
    (h_eq : ∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
      LandsIn (t ≫ p) (M.opens i) → LandsIn (t ≫ p) (L.opens a) →
        r i A (t ≫ p) = u (i, a) A t * s a A (t ≫ p)) :
    M.IsFrame r := by
  obtain ⟨-, u_unit⟩ := hu
  obtain ⟨-, s_unit⟩ := hs
  refine ⟨hr, fun i A t ht ↦ ?_⟩
  obtain ⟨c, hc⟩ := (hr.1 i).exists_ofSection
  -- Upstairs `c` is a product of two units, so the preimage of the open set where `c` is a
  -- unit contains the preimage of `M.opens i`; as `p` is surjective, the same holds in `X`.
  have h_preimage : p ⁻¹ᵁ M.opens i ≤ p ⁻¹ᵁ X.basicOpen c := by
    refine le_of_cover (L.pull p).isOpenCover fun a B x ha hx ↦ ?_
    have hxa : LandsIn (x ≫ p) (L.opens a) := by simpa using ha
    have hxi : LandsIn (x ≫ p) (M.opens i) := by simpa using hx
    rw [landsIn_preimage, landsIn_basicOpen hxi, hc B _ hxi, h_eq i a B x hxi hxa]
    exact (u_unit (i, a) B x (by simp [hxi, hxa])).mul (s_unit a B (x ≫ p) hxa)
  have h_le : M.opens i ≤ X.basicOpen c := p.surjective.forall.2 h_preimage
  rw [← hc A t ht]
  exact (landsIn_basicOpen ht c).1 (ht.mono h_le)

/-- Every line bundle is isomorphic to itself. -/
lemma IsIsomorphic.refl : K.IsIsomorphic K := by
  -- the transition functions `transition i j` form a frame of `K ⊗ K⁻¹`
  refine ⟨K.transition.uncurry, ⟨fun i ↦ K.regular i.1 i.2, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ A t hi hj
    obtain ⟨ha, hb⟩ : LandsIn t (K.opens a) ∧ LandsIn t (K.opens b) := by simpa using hi
    obtain ⟨hc, hd⟩ : LandsIn t (K.opens c) ∧ LandsIn t (K.opens d) := by simpa using hj
    simp only [mul_transition, inv_transition, Function.uncurry, Pi.mul_apply]
    rw [← K.transition_trans a c b A t ha hc hb, ← K.transition_trans c d b A t hc hd hb]
    ring
  · rintro ⟨a, b⟩ A t hi
    obtain ⟨ha, hb⟩ : LandsIn t (K.opens a) ∧ LandsIn t (K.opens b) := by simpa using hi
    exact isUnit_transition K ha hb

/-- A line bundle `L` that is isomorphic to a line bundle `M` with a frame has a frame itself. -/
lemma IsIsomorphic.exists_isFrame (h_iso : L.IsIsomorphic M)
    (h_frame : ∃ s : κ → PointFn X, M.IsFrame s) : ∃ r : ι → PointFn X, L.IsFrame r := by
  obtain ⟨u, hu⟩ := h_iso
  obtain ⟨s, hs⟩ := h_frame
  obtain ⟨r, r_sec, -, r_eq⟩ := exists_isSection_eq_mul (𝟙 X) hu.1 hs.1 (h_fibre := by simp)
  exact ⟨r, r_sec.isFrame_of_eq_mul (𝟙 X) hu hs r_eq⟩

/-- Pulling back a section of a line bundle gives a section of the pulled-back bundle. -/
lemma IsSection.pull (hs : L.IsSection s) (p : Y ⟶ X) :
    (L.pull p).IsSection fun i : ι ↦ (s i).pull p := by
  aesop (add simp [IsSection, IsRegularOn])

/-- Pulling back a frame of a line bundle gives a frame of the pulled-back bundle. -/
lemma IsFrame.pull (hu : L.IsFrame u) (p : Y ⟶ X) :
    (L.pull p).IsFrame fun i : ι ↦ (u i).pull p := by
  aesop (add simp [IsFrame, IsSection, IsRegularOn])

/-- The pointwise inverse of a frame `u` of `L` is a frame of the dual bundle `L.inv`. -/
lemma IsFrame.inv (hu : L.IsFrame u) :
    L.inv.IsFrame fun (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) ↦ inverse (u i A t) := by
  obtain ⟨⟨u_regular, u_eq⟩, u_unit⟩ := hu
  refine ⟨⟨fun i A B φ t ht ↦ ?_, fun i j A t hi hj ↦ ?_⟩,
    fun i A t hi ↦ (u_unit i A t hi).ringInverse⟩
  · -- a ring map sends the inverse of a unit to the inverse of its image
    have h_map_unit : IsUnit (φ (u i A t)) := (u_unit i A t ht).map φ.hom
    simp only [u_regular i φ t ht]
    apply h_map_unit.mul_left_cancel
    rw [mul_inverse_cancel _ h_map_unit, ← map_mul, mul_inverse_cancel _ (u_unit i A t ht), map_one]
  · -- both sides are inverse to `u i`
    have hj_inv : u j A t * inverse (u j A t) = 1 := mul_inverse_cancel _ (u_unit j A t hj)
    apply (u_unit i A t hi).mul_left_cancel
    rw [mul_inverse_cancel _ (u_unit i A t hi), u_eq i j A t hi hj, inv_transition]
    linear_combination
      -(u j A t * inverse (u j A t)) * transition_mul_transition L hi hj - hj_inv

/-- The products of the values of a frame of `L` and a frame of `M` form a frame of `L.mul M`. -/
lemma IsFrame.mul (hu : L.IsFrame u) {v : κ → PointFn X} (hv : M.IsFrame v) :
    (L.mul M).IsFrame fun i : ι × κ ↦ u i.1 * v i.2 := by
  obtain ⟨⟨u_regular, u_eq⟩, u_unit⟩ := hu
  obtain ⟨⟨v_regular, v_eq⟩, v_unit⟩ := hv
  refine ⟨⟨fun i ↦ (u_regular i.1).mul (v_regular i.2), ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ A t hi hj
    obtain ⟨ha, hb⟩ : LandsIn t (L.opens a) ∧ LandsIn t (M.opens b) := by simpa using hi
    obtain ⟨hc, hd⟩ : LandsIn t (L.opens c) ∧ LandsIn t (M.opens d) := by simpa using hj
    simp [u_eq a c A t ha hc, v_eq b d A t hb hd, mul_mul_mul_comm]
  · rintro ⟨a, b⟩ A t hi
    obtain ⟨ha, hb⟩ : LandsIn t (L.opens a) ∧ LandsIn t (M.opens b) := by simpa using hi
    exact (u_unit a A t ha).mul (v_unit b A t hb)

/-- Let `e : κ → ι` send each open of `M` into an open of `L`, and let the transition function
`M.transition a b` agree with `L.transition (e a) (e b)` at the points of
`M.opens a ⊓ M.opens b`. Then a frame `u` of `L` restricts to the frame `u ∘ e` of `M`. -/
lemma IsFrame.comp_of_le (hu : L.IsFrame u) (e : κ → ι)
    (h_le : ∀ a : κ, M.opens a ≤ L.opens (e a))
    (h_transition : ∀ (a b : κ) (A : CommRingCat) (t : Spec A ⟶ X),
      LandsIn t (M.opens a) → LandsIn t (M.opens b) →
        M.transition a b A t = L.transition (e a) (e b) A t) :
    M.IsFrame (u ∘ e) := by
  obtain ⟨⟨u_regular, u_eq⟩, u_unit⟩ := hu
  refine ⟨⟨fun a ↦ (u_regular (e a)).mono (h_le a), fun a b A t ha hb ↦ ?_⟩,
    fun a A t ha ↦ u_unit (e a) A t (ha.mono (h_le a))⟩
  rw [h_transition a b A t ha hb]
  exact u_eq (e a) (e b) A t (ha.mono (h_le a)) (hb.mono (h_le b))

/-- Isomorphism of line bundles is compatible with tensor products: if `L ≅ M` and `N ≅ P`, then
`L.mul N` is isomorphic to `M.mul P`. -/
lemma IsIsomorphic.mul {μ ν : Type} {N : LineBundle X μ} {P : LineBundle X ν}
    (hLM : L.IsIsomorphic M) (hNP : N.IsIsomorphic P) : (L.mul N).IsIsomorphic (M.mul P) := by
  obtain ⟨u, hu⟩ : ∃ u : ι × κ → PointFn X, (L.mul M.inv).IsFrame u := hLM
  obtain ⟨v, hv⟩ : ∃ v : μ × ν → PointFn X, (N.mul P.inv).IsFrame v := hNP
  -- `(L ⊗ N) ⊗ (M ⊗ P)⁻¹` is `(L ⊗ M⁻¹) ⊗ (N ⊗ P⁻¹)` up to reindexing the cover
  refine ⟨_, (hu.mul hv).comp_of_le (Equiv.prodProdProdComm ι μ κ ν) ?_ ?_⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    simp [inf_inf_inf_comm (L.opens a)]
  · rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ A t - -
    simp [mul_mul_mul_comm]

end LineBundle

open _root_.Equiv _root_.GRHReadable.New.LineBundle.IsIsomorphic _root_.Quotient _root_.CategoryTheory.Quotient

/-- Isomorphism of line bundles is symmetric: inverting a frame of `L ⊗ M⁻¹` gives `L⁻¹ ≅ M⁻¹`,
so `M ⊗ L⁻¹ ≅ M ⊗ M⁻¹`, and the latter has a frame. -/
protected lemma LineBundle.IsIsomorphic.symm (h_iso : L.IsIsomorphic M) : M.IsIsomorphic L := by
  obtain ⟨v, hv⟩ := h_iso
  have h_mul : (M.mul L.inv).IsIsomorphic (M.mul M.inv) := (IsIsomorphic.refl M).mul ⟨_, hv.inv⟩
  exact h_mul.exists_isFrame (IsIsomorphic.refl M)

/-- Isomorphism of line bundles is transitive: `L ≅ M` gives `L ⊗ N⁻¹ ≅ M ⊗ N⁻¹`, and the latter
has a frame if `M ≅ N`. -/
protected lemma LineBundle.IsIsomorphic.trans {μ : Type} {N : LineBundle X μ}
    (hLM : L.IsIsomorphic M) (hMN : M.IsIsomorphic N) : L.IsIsomorphic N :=
  (hLM.mul (IsIsomorphic.refl N.inv)).exists_isFrame hMN

/-! ### The Picard group -/

/-- The Picard group of `X`: line bundles given by a cover and a cocycle, modulo isomorphism. The
group law is written additively. -/
def Pic (X : Scheme) : Type 1 :=
  Quotient (α := Σ ι : Type, LineBundle X ι)
    { r := fun L M ↦ L.2.IsIsomorphic M.2
      iseqv :=
        { refl := fun L ↦ IsIsomorphic.refl L.2
          symm := IsIsomorphic.symm
          trans := IsIsomorphic.trans } }

/-- The class of the line bundle K in the Picard group of X. -/
def LineBundle.picClass : Pic X := ⟦⟨ι, K⟩⟧

/-- Two line bundles have the same class in the Picard group if and only if they are isomorphic. -/
lemma LineBundle.picClass_eq_iff : L.picClass = M.picClass ↔ L.IsIsomorphic M := eq

/-- Let `e : κ → ι` send each open of `M` into an open of `L`, that is, `M.opens a ≤ L.opens (e a)`.
Suppose that at every point in `M.opens a` the transition functions agree:
`M.transition a b = L.transition (e a) (e b)`. Then `L` and `M` have the same class in the Picard
group. -/
lemma LineBundle.picClass_eq_of_le (e : κ → ι) (h_le : ∀ a : κ, M.opens a ≤ L.opens (e a))
    (h_transition : ∀ (a b : κ) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (M.opens a) →
      M.transition a b A t = L.transition (e a) (e b) A t) :
    L.picClass = M.picClass := by
  -- a frame of `L ⊗ L⁻¹`, read at the indices `(i, e a)`, is a frame of `L ⊗ M⁻¹`
  obtain ⟨u, hu⟩ : ∃ u : ι × ι → PointFn X, (L.mul L.inv).IsFrame u := IsIsomorphic.refl L
  have h_frame : (L.mul M.inv).IsFrame (u ∘ Prod.map id e) := by
    refine hu.comp_of_le (Prod.map id e) (fun i ↦ inf_le_inf le_rfl (h_le i.2)) ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ A t - hj
    simp [h_transition b a A t (landsIn_inf.1 hj).2]
  exact picClass_eq_iff.2 ⟨_, h_frame⟩

/-- The tensor product of line bundles is associative up to isomorphism. -/
lemma LineBundle.picClass_mul_assoc {μ : Type} (N : LineBundle X μ) :
    ((L.mul M).mul N).picClass = (L.mul (M.mul N)).picClass :=
  picClass_eq_of_le (fun a ↦ ((a.1, a.2.1), a.2.2)) (by simp [inf_assoc]) (by simp [mul_assoc])

/-- The tensor product of line bundles is commutative up to isomorphism. -/
lemma LineBundle.picClass_mul_comm : (L.mul M).picClass = (M.mul L).picClass :=
  picClass_eq_of_le (fun a ↦ (a.2, a.1)) (by simp) (by simp [mul_comm])

/-- The trivial line bundle is neutral for the tensor product up to isomorphism. -/
lemma LineBundle.picClass_mul_one : (L.mul one).picClass = L.picClass :=
  picClass_eq_of_le (fun a ↦ (a, ())) (by simp) (by simp)

/-- The tensor product of a line bundle with its dual is isomorphic to the trivial bundle. -/
lemma LineBundle.picClass_mul_inv :
    (L.mul L.inv).picClass = (one : LineBundle X Unit).picClass := by
  -- a frame of `L ⊗ L⁻¹` is also a frame of `(L ⊗ L⁻¹) ⊗ one⁻¹`
  obtain ⟨u, hu⟩ : ∃ u : ι × ι → PointFn X, (L.mul L.inv).IsFrame u := IsIsomorphic.refl L
  exact picClass_eq_iff.2 ⟨u ∘ Prod.fst, hu.comp_of_le _ (fun _ ↦ inf_le_left) (by simp)⟩

/-- The sum in the Picard group is the tensor product of line bundles. -/
instance instAddPic : Add (Pic X) where
  add := Quotient.map₂ (fun L M ↦ ⟨L.fst × M.fst, L.snd.mul M.snd⟩)
    fun _ _ hL _ _ hM ↦ IsIsomorphic.mul hL hM

/-- The negative in the Picard group is the dual line bundle. -/
instance instNegPic : Neg (Pic X) where
  neg := Quotient.map (fun L ↦ ⟨L.fst, L.snd.inv⟩) fun _ _ ⟨_, hu⟩ ↦ ⟨_, hu.inv⟩

/-- Zero in the Picard group is the class of the trivial line bundle. -/
instance instZeroPic : Zero (Pic X) where
  zero := one.picClass

instance instAddCommGroupPic : AddCommGroup (Pic X) where
  toAddGroup := AddGroup.ofRightAxioms
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ N ↦ picClass_mul_assoc N.2)
    (Quotient.ind fun _ ↦ picClass_mul_one) (Quotient.ind fun _ ↦ picClass_mul_inv)
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦ picClass_mul_comm

@[simp]
lemma LineBundle.picClass_mul : (L.mul M).picClass = L.picClass + M.picClass := rfl

lemma LineBundle.picClass_one : (one : LineBundle X Unit).picClass = 0 := rfl

lemma Pic.exists_picClass_eq (c : Pic X) : ∃ (ι : Type) (L : LineBundle X ι), L.picClass = c := by
  obtain ⟨ι, L⟩ := c
  exact ⟨ι, L, rfl⟩

namespace Pic

/-- For p: Y → X, the homomorphism Pic X → Pic Y sending the class of a line bundle to the class
of its pull-back. -/
def pull : Pic X →+ Pic Y :=
  AddMonoidHom.mk' (Quotient.map (fun L ↦ ⟨L.fst, L.2.pull p⟩) fun _ _ ⟨_, h⟩ ↦ ⟨_, h.pull p⟩) <| by
    rintro ⟨L⟩ ⟨M⟩
    rfl

@[simp]
lemma pull_picClass : pull p K.picClass = (K.pull p).picClass := rfl

/-- Pull-back along `q ≫ p` is pull-back along `p` followed by pull-back along `q`. -/
lemma pull_comp (c : Pic X) : pull (q ≫ p) c = pull q (pull p c) := by
  obtain ⟨L⟩ := c
  rfl

@[simp]
lemma pull_id (c : Pic X) : pull (𝟙 X) c = c := by
  obtain ⟨L⟩ := c
  rfl

/-- The Picard group of the spectrum of a local ring `A` is trivial. -/
lemma eq_zero_of_isLocalRing (c : Pic (Spec A)) [IsLocalRing A] : c = 0 := by
  obtain ⟨ι, L, rfl⟩ := c.exists_picClass_eq
  -- As `A` is local, some member `L.opens i` of the cover is the whole of `Spec A`. So the trivial
  -- bundle is `L` restricted to the single chart `i`, where the transition function is 1.
  obtain ⟨i, hi⟩ := L.exists_landsIn (𝟙 (Spec A))
  have h_top : ⊤ ≤ L.opens i := by simpa [LandsIn] using hi
  rw [← picClass_one]
  exact picClass_eq_of_le (fun _ ↦ i) (fun _ ↦ h_top)
    fun _ _ B t _ ↦ (L.transition_self i B t (landsIn_top.mono h_top)).symm

end Pic

end PicardGroup

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Projective space, linear systems and projective embeddings, with Segre and Veronese

This file treats projective space `New.ProjSpace ι = Proj ℤ[X i]` and maps to it through ring-valued
points. A linear system (`New.LineBundle.IsLinearSystem`) is a line bundle given by a cover `U i`
and functions `g i j`. Each `g i j` is regular on all of `U i` and plays the part of `s j / s i`. A
projective embedding is a linear system `L` on `X` with a proper morphism `s : X ⟶ S`. In it, two
points of one chart with the same coordinates and the same image in `S` are equal. The file shows
that such embeddings determine morphisms and pass to closed subschemes and composites.

## Main definitions and results

* `New.ProjSpace.hyperplaneBundle`, `New.ProjSpace.isLinearSystem_hyperplaneBundle`: the standard
  charts with `g i j = X j / X i` form a linear system.
* `New.LineBundle.IsHomogeneousCoords`: homogeneous coordinates of a point. Under a projective
  embedding, a point that lies in some chart is determined by its coordinates and its image in the
  base (`New.LineBundle.IsProjEmbedding.eq_of_isHomogeneousCoords`). A vector with a unit entry is a
  vector of coordinates of some point of projective space
  (`New.ProjSpace.exists_isHomogeneousCoords`).
* `New.LineBundle.IsProjEmbedding`, `New.isProjEmbedding_projSpace`: projective embeddings, by
  linear systems that separate points. Projective space over a base, with a finite index set, is
  one.
* `New.LineBundle.exists_picClass_eq_pull_hyperplane`,
  `New.LineBundle.IsLinearSystem.exists_hom_projSpace`: finite families of sections without common
  zero, and finite linear systems, come from maps to projective space.
* `New.LineBundle.IsProjEmbedding.exists_isClosedImmersion`: for finite `ι`, an embedding is a
  closed immersion into ℙ^ι × S.
* `New.LineBundle.isProjEmbedding_pi` (Segre), `New.LineBundle.IsProjEmbedding.pow` (Veronese): a
  proper scheme with finitely many jointly separating maps to embedded schemes embeds, and the
  `m`-th tensor power of a projective embedding is one for `m ≠ 0`.

Notions from other files:
* `New.PointFn`: a function on ring-valued points of X attaches an element of A to every point Spec
  A → X, for every ring A, with no compatibility required. It is regular on an open U if its value
  at Spec φ ≫ t is φ of its value at t, for every t landing in U and every ring map φ.
* `New.LineBundle.IsSection`: the family (s_i) is a global section of L: each s_i is regular on U_i,
  and s_i = g_ij s_j at points landing in U_i and U_j.
* `New.LandsIn`: the morphism t : Y → X lands in the open U, that is, t⁻¹U is all of Y.
* `New.PointFn.ofSection`: a section s over U as a function on ring-valued points: its value at t :
  Spec A → X is t*s in A if t lands in U, and 0 otherwise.
-/

noncomputable section

namespace New

/-! ## Projective space, homogeneous coordinates and linear systems -/

section ProjectiveSpace

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.GRHReadable.New.PointFn _root_.Finset _root_.AlgebraicGeometry.Proj _root_.Int _root_.Finset.Int _root_.Algebra _root_.CategoryTheory.Algebra _root_.CommRingCat _root_.IsLocalization _root_.MvPolynomial _root_.HomogeneousLocalization _root_.Localization _root_.CategoryTheory.Localization _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.prod _root_.CategoryTheory.Limits.prod _root_.Ring

variable {X Y S : Scheme} {ι κ : Type} {A : CommRingCat} {i j k l : ι} {L M : LineBundle X ι}
  {N : LineBundle X κ} {t : Spec A ⟶ X} {v : ι → A} {p : Y ⟶ X} {s : X ⟶ S}

attribute [local instance] gradedAlgebra

/-- The value of a homogeneous polynomial `a` of degree `n`, with coefficients mapped by `f`, at the
scaled point `c • v` is `c ^ n` times its value at `v`. -/
lemma eval₂_mul_of_isHomogeneous {σ R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    {a : MvPolynomial σ R} (ha : a.IsHomogeneous n) (f : R →+* S) (c : S) (v : σ → S) :
    eval₂ f (fun i : σ ↦ c * v i) a = c ^ n * eval₂ f v a := by
  rw [eval₂_eq, eval₂_eq, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  -- Each monomial `d` of `a` has degree `n`.
  have h_scale : ∏ i ∈ d.support, (c * v i) ^ d i = c ^ n * ∏ i ∈ d.support, v i ^ d i := by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← ha.degree_eq_sum_deg_support hd]
  rw [h_scale, mul_left_comm]

/-! ### Projective space and its charts -/

lemma ProjSpace.X_mem_homogeneousSubmodule (i : ι) :
    MvPolynomial.X i ∈ homogeneousSubmodule ι ℤ 1 := isHomogeneous_X ℤ i

open _root_.GRHReadable.New.ProjSpace

/-- Projective space over ℤ with homogeneous coordinates X_i, i in ι: the scheme Proj ℤ[X_i]. -/
abbrev ProjSpace (ι : Type) : Scheme := Proj (homogeneousSubmodule.{0} ι ℤ)

/-- The fraction X_j/X_i in the degree-zero part of the localization of ℤ[X] at X_i. -/
abbrev ProjSpace.coordFraction (i j : ι) :
    HomogeneousLocalization.Away (homogeneousSubmodule ι ℤ) (MvPolynomial.X i) :=
  Away.isLocalizationElem (X_mem_homogeneousSubmodule i) (X_mem_homogeneousSubmodule j)

/-- The fraction X_j/X_i as a section over the standard chart D₊(X_i) of projective space. -/
abbrev ProjSpace.coordSection (i j : ι) :
    Γ(ProjSpace ι, basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)) :=
  awayToSection (homogeneousSubmodule ι ℤ) (MvPolynomial.X i) (coordFraction i j)

/-- The function X_j/X_i on ring-valued points of projective space landing in D₊(X_i), and zero
at the other points. -/
abbrev ProjSpace.coordRatio (i j : ι) : PointFn (Proj (homogeneousSubmodule ι ℤ)) :=
  ofSection (awayToSection (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)
    (Away.isLocalizationElem (X_mem_homogeneousSubmodule i) (X_mem_homogeneousSubmodule j)))

/-- On an open `U` contained in D₊(X_i) and D₊(X_j), the restrictions of the sections X_j/X_i and
X_k/X_j multiply to the restriction of X_k/X_i. -/
lemma ProjSpace.map_coordSection_mul (i j k : ι) {U : (ProjSpace ι).Opens}
    (hi : U ≤ basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i))
    (hj : U ≤ basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X j)) :
    (ProjSpace ι).presheaf.map (homOfLE hi).op (coordSection i j) *
        (ProjSpace ι).presheaf.map (homOfLE hj).op (coordSection j k) =
      (ProjSpace ι).presheaf.map (homOfLE hi).op (coordSection i k) := by
  -- Sections are families of fractions, one at each point `x`, in the localization at `x`. There
  -- `coordSection a b` is `X b ^ 1 / X a ^ 1`, and fractions multiply term by term.
  refine Subtype.ext (funext fun x ↦ val_injective _ ?_)
  change Localization.mk (X j ^ 1 * X k ^ 1) ⟨X i ^ 1 * X j ^ 1, _⟩ =
    Localization.mk (X k ^ 1) ⟨X i ^ 1, _⟩
  exact mk_eq_mk_iff.2 (r_of_eq (mul_assoc (X i ^ 1) (X j ^ 1) (X k ^ 1)).symm)

/-- At a point of projective space that lands in D₊(X_i) ∩ D₊(X_j) the functions X_j/X_i and
X_k/X_j multiply to X_k/X_i. -/
@[simp]
lemma ProjSpace.coordRatio_mul (i j k : ι) (t : Spec A ⟶ Proj (homogeneousSubmodule ι ℤ))
    (ht : LandsIn t (basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i) ⊓
      basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X j))) :
    coordRatio i j A t * coordRatio j k A t = coordRatio i k A t := by
  -- Restrict the three sections to the intersection of the two charts, in which `t` lands.
  unfold coordRatio
  rw [← ofSection_map (coordSection i j) (homOfLE inf_le_left).op ht,
    ← ofSection_map (coordSection j k) (homOfLE inf_le_right).op ht,
    ← ofSection_map (coordSection i k) (homOfLE inf_le_left).op ht,
    ← map_coordSection_mul i j k inf_le_left inf_le_right]
  simp only [ofSection_eq ht, map_mul]

namespace LineBundle

/-- v is a vector of homogeneous coordinates of the point t for L: t lands in U_j exactly when v_j
is a unit, and then g_jk(t) = v_k/v_j. -/
def IsHomogeneousCoords (L : LineBundle X ι) (t : Spec A ⟶ X) (v : ι → A) : Prop :=
  ∀ j : ι, (LandsIn t (L.opens j) ↔ IsUnit (v j)) ∧
    ∀ k : ι, IsUnit (v j) → L.transition j k A t = v k * (v j)⁻¹ʳ

lemma IsHomogeneousCoords.landsIn_iff_isUnit (hv : L.IsHomogeneousCoords t v) (j : ι) :
    LandsIn t (L.opens j) ↔ IsUnit (v j) := (hv j).1

/-- If v is a vector of homogeneous coordinates of t and v_j is a unit, then g_jk(t) = v_k/v_j. -/
lemma IsHomogeneousCoords.transition_eq_mul_inverse (hv : L.IsHomogeneousCoords t v)
    (hj : IsUnit (v j)) (k : ι) : L.transition j k A t = v k * (v j)⁻¹ʳ := (hv j).2 k hj

lemma IsHomogeneousCoords.intro (h_lands : ∀ j : ι, LandsIn t (L.opens j) ↔ IsUnit (v j))
    (h_ratio : ∀ j k : ι, IsUnit (v j) → L.transition j k A t = v k * (v j)⁻¹ʳ) :
    L.IsHomogeneousCoords t v := fun j ↦ ⟨h_lands j, h_ratio j⟩

/-- `L` is a linear system, that is, the data of a map to projective space. The model is
`L.transition i j = s j / s i` on the chart `L.opens i` where `s i` does not vanish, for sections
`s i` without common zero. -/
structure IsLinearSystem (L : LineBundle X ι) : Prop where
  /-- The function `L.transition i j` is regular on the whole chart `L.opens i`. -/
  isRegularOn_transition (i j : ι) : (L.transition i j).IsRegularOn (L.opens i)
  /-- The function `L.transition i j` vanishes at the points that do not land in `L.opens i`. -/
  transition_eq_zero {A : CommRingCat} {i : ι} (j : ι) {t : Spec A ⟶ X}
    (ht : ¬LandsIn t (L.opens i)) : L.transition i j A t = 0
  /-- The values `L.transition i j A t`, as `j` varies, are homogeneous coordinates of every point
  `t` of the chart `L.opens i`. -/
  isHomogeneousCoords_transition {A : CommRingCat} {i : ι} {t : Spec A ⟶ X}
    (ht : LandsIn t (L.opens i)) : L.IsHomogeneousCoords t fun j : ι ↦ L.transition i j A t

/-- For a linear system L with transition functions g_ij and a fixed j, the family (g_ij)_i is a
global section of L: each g_ij is regular on U_i, and g_ij = g_ik g_kj on U_i ∩ U_k. -/
lemma IsLinearSystem.isSection (j : ι) {L : LineBundle X ι} (hL : L.IsLinearSystem) :
    L.IsSection fun i : ι ↦ L.transition i j := by
  refine ⟨fun i ↦ hL.isRegularOn_transition i j, fun i k A t hi hk ↦ ?_⟩
  have h_unit : IsUnit (L.transition i k A t) := L.isUnit_transition hi hk
  have h_ratio : L.transition k j A t = L.transition i j A t * (L.transition i k A t)⁻¹ʳ :=
    (hL.isHomogeneousCoords_transition hi).transition_eq_mul_inverse h_unit j
  change L.transition i j A t = L.transition i k A t * L.transition k j A t
  rw [h_ratio, mul_left_comm, Ring.mul_inverse_cancel _ h_unit, mul_one]

/-- The pull-back of a linear system along a morphism is a linear system. -/
lemma IsLinearSystem.pull (p : Y ⟶ X) (hL : L.IsLinearSystem) : (L.pull p).IsLinearSystem where
  isRegularOn_transition i j := (hL.isRegularOn_transition i j).pull p
  transition_eq_zero j t ht := hL.transition_eq_zero j (t := t ≫ p) ht
  isHomogeneousCoords_transition {_A _i t} ht := hL.isHomogeneousCoords_transition (t := t ≫ p) ht

namespace IsHomogeneousCoords

lemma smul (hv : L.IsHomogeneousCoords t v) {u : A} (hu : IsUnit u) :
    L.IsHomogeneousCoords t (u • v) := by
  refine .intro (fun j ↦ by simp [hu, hv.landsIn_iff_isUnit]) fun j k h_unit ↦ ?_
  have hj : IsUnit (v j) := by simpa [hu] using h_unit
  simp only [Pi.smul_apply, smul_eq_mul, hv.transition_eq_mul_inverse hj, mul_inverse_rev]
  linear_combination (-(v k * (v j)⁻¹ʳ)) * Ring.mul_inverse_cancel u hu

lemma exists_ne_zero [IsLocalRing A] (hv : L.IsHomogeneousCoords t v) : ∃ i : ι, v i ≠ 0 := by
  obtain ⟨i, hi⟩ := L.exists_landsIn t
  exact ⟨i, ((hv.landsIn_iff_isUnit i).1 hi).ne_zero⟩

end IsHomogeneousCoords

/-- `L` embeds `X` in projective space over `S`: it is a linear system that separates the
ring-valued points of `X` over `S` chart by chart, and `s : X ⟶ S` is proper. -/
structure IsProjEmbedding (L : LineBundle X ι) (s : X ⟶ S) : Prop where
  /-- `L` is a linear system. -/
  isLinearSystem : L.IsLinearSystem
  /-- `X` is proper over `S`. -/
  isProper : IsProper s
  /-- Two points of one chart with the same affine coordinates and the same image in `S` are
  equal. -/
  eq_of_transition_eq {i : ι} {A : CommRingCat} {a b : Spec A ⟶ X} (ha : LandsIn a (L.opens i))
    (hb : LandsIn b (L.opens i)) (h_coord : ∀ j : ι, L.transition i j A a = L.transition i j A b)
    (h_base : a ≫ s = b ≫ s) : a = b

/-! ### Maps to projective space -/

/-- The morphism `s : X ⟶ S` has a projective embedding with finitely many coordinates; then `X` is
a closed subscheme of a projective space over `S`
(`New.LineBundle.IsProjEmbedding.exists_isClosedImmersion`). -/
@[mk_iff]
class inductive _root_.GRHReadable.New.Variety.HasProjEmbedding (s : X ⟶ S) : Prop
  /-- A projective embedding with finitely many coordinates. -/
  | mk {I : Type} {P : LineBundle X I} [Finite I] (h : P.IsProjEmbedding s)

end LineBundle

end ProjectiveSpace

/-!
## Properties of projective embeddings

`New.LineBundle.IsProjEmbedding L s` says three things. The line bundle `L` on `X` is a linear
system, so that `L.transition i j` is the affine coordinate `x_j / x_i` on the chart `L.opens i`.
The morphism `s : X ⟶ S` is proper. Two ring-valued points of one chart with the same coordinates
and the same image in `S` are equal.

* `New.LineBundle.IsProjEmbedding.exists_affine_chart`: over an affine base the charts are affine,
  with coordinate rings generated by the coordinates.
-/

end New

/-!
## Tensor products and powers of line bundles

`New.LineBundle` is a line bundle given by a cover with a cocycle. `New.LineBundle.picClass` is its
class in the Picard group, written additively.

* `New.LineBundle.pi`, `New.LineBundle.pow`: the product of a family, and the `m`-th power, indexed
  by tuples.
-/

namespace New.LineBundle

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.PointFn _root_.Finset _root_.CategoryTheory.Over _root_.Function _root_.TopologicalSpace

variable {X Y S : Scheme} {ι Λ : Type} [Fintype Λ] {ν : Λ → Type}
  (N : ∀ l : Λ, LineBundle X (ν l)) (L : LineBundle X ι) (m : ℕ) (p : Y ⟶ X)

/-- The tensor product of the line bundles `N a` over `a` in `s` (by default all `a`), on the common
refinement of all covers; for linear systems and `s` the set of all `a`, the Segre product. -/
@[simps -fullyApplied]
noncomputable def pi (s : Finset Λ := univ) : LineBundle X (∀ l : Λ, ν l) where
  opens i := ⨅ a : Λ, (N a).opens (i a)
  transition i j := ∏ a ∈ s, (N a).transition (i a) (j a)
  regular i j := by simp_all [PointFn.IsRegularOn, LineBundle.regular _ _ _ _, landsIn_iInf]
  transition_self := by simp +contextual [transition_self, landsIn_iInf]
  transition_trans i j k A t hi hj hk := by
    simp_all [landsIn_iInf, ← prod_mul_distrib, (N _).transition_trans]

/-- The `m`-th tensor power of `L`, indexed by `m`-tuples of indices; for a linear system, the
Veronese system of all monomials of degree `m`. -/
noncomputable def pow : LineBundle X (Fin m → ι) := pi fun _ : Fin m ↦ L

variable {N L}

/-- The class in the Picard group of the product of the `N l`, `l ∈ s`, is the sum of their
classes. -/
@[simp]
lemma picClass_pi (s : Finset Λ) : (pi N s).picClass = ∑ l ∈ s, (N l).picClass := by
  -- Induction on `s`. The trivial bundle, and the product of one factor with the rest, are compared
  -- with `pi N _` on its cover, which refines theirs and carries the same transition functions;
  -- such a refinement has the same class (`picClass_eq_of_le`).
  symm
  induction s using cons_induction with
  | empty => exact picClass_eq_of_le (fun _ ↦ ()) (by simp) (by simp)
  | cons a s ha ih =>
    rw [sum_cons, ih, ← picClass_mul]
    exact picClass_eq_of_le (fun i ↦ (i a, i)) (by simp [iInf_le]) (by simp)

/-- The Segre product of a finite family of linear systems is a linear system. -/
lemma IsLinearSystem.pi (h : ∀ a : Λ, (N a).IsLinearSystem) : (pi N).IsLinearSystem where
  isRegularOn_transition i j A B φ t ht := by
    -- A product of regular functions is regular.
    have h_reg (a : Λ) : (N a).transition (i a) (j a) B (Spec.map φ ≫ t) =
        φ ((N a).transition (i a) (j a) A t) :=
      (h a).isRegularOn_transition (i a) (j a) φ t ((landsIn_iInf t).1 ht a)
    simp [h_reg]
  transition_eq_zero {A i} j t ht := by
    -- Off `⨅ a, (N a).opens (i a)` one of the factors vanishes.
    obtain ⟨a, ha⟩ : ∃ a : Λ, ¬LandsIn t ((N a).opens (i a)) := by simpa [landsIn_iInf] using ht
    simpa using prod_eq_zero (mem_univ a) ((h a).transition_eq_zero (j a) ha)
  isHomogeneousCoords_transition {A i t} ht := by
    -- A product is a unit exactly when each factor is, and coordinates multiply factor by factor.
    have h_coords (a : Λ) : (N a).IsHomogeneousCoords t ((N a).transition (i a) · A t) :=
      (h a).isHomogeneousCoords_transition ((landsIn_iInf t).1 ht a)
    refine .intro (fun j ↦ ?_) fun j k h_unit ↦ ?_
    · simp [landsIn_iInf, fun a : Λ ↦ (h_coords a).landsIn_iff_isUnit]
    · have h_factor (a : Λ) : IsUnit ((N a).transition (i a) (j a) A t) :=
        IsUnit.prod_univ_iff.1 (by simpa using h_unit) a
      have h_mul (a : Λ) : (N a).transition (j a) (k a) A t * (N a).transition (i a) (j a) A t =
          (N a).transition (i a) (k a) A t := by
        rw [(h_coords a).transition_eq_mul_inverse (h_factor a),
          Ring.inverse_mul_cancel_right _ _ (h_factor a)]
      rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ h_unit]
      simp [← prod_mul_distrib, h_mul]

@[simp]
lemma picClass_pow : (L.pow m).picClass = m • L.picClass := by simp [pow]

end New.LineBundle

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.DenseComplexPoints
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Dense families of complex points: reduced closures, separation of maps, and arcs

Identities between functions or morphisms on a reduced scheme can be checked on a dense family of
complex points. `New.IsDenseFamily ξ` says that the points `ξ z : Spec ℂ ⟶ X` have dense image, and
`New.IsSeparatingFamily ξ` says that moreover `X` is reduced. Every family of complex points factors
through its reduced closure, on which it is separating.

## Main definitions and results

* `New.exists_reduced_closure`: any family of complex points of `X` factors through a closed
  subscheme in which it is `New.IsSeparatingFamily`, namely the reduced closure.
* `New.IsSeparatingFamily.pointFn_ext`, `New.IsSeparatingFamily.hom_ext`: regular functions, and
  morphisms over `S` to a scheme separated over `S`, that agree at the points are equal.
* `New.IsSeparatingFamily.exists_map_of_coords`: if a linear system on `X` gives the points `e z`
  the same coordinates as a projective embedding of `G` gives points `p z`, then it comes from a
  morphism `X ⟶ G` that sends `e z` to `p z`.
* `New.exists_valuative_arc_of_isDenseFamily` joins any point of a locally noetherian scheme with
  finitely many dense complex points to one of them by an arc `Spec V → S`, with `V` the ring of a
  valuation of `ℂ` in `ℝ≥0`.

Notions from other files:
* `New.PointFn X`: rules that attach an element of `A` to every ring-valued point `Spec A ⟶ X`.
  It is regular on `U` (`IsRegularOn`) if, at points landing in `U`, it commutes with ring maps.
* `New.LineBundle X ι`: an open cover `U_i` of `X` with transition functions `g_ij`.
* `New.LineBundle.IsHomogeneousCoords`: `v` is a vector of homogeneous coordinates of the point `t`,
  that is, `t` lands in `U_j` exactly when `v_j` is a unit, and then `g_jk(t) = v_k / v_j`.
* `New.LineBundle.IsLinearSystem`: the data of a map to projective space, the model being
  `g_ij = s_j / s_i` on `U_i = {s_i ≠ 0}` for sections `s_i` without common zero.
* `New.LineBundle.IsProjEmbedding`: a linear system on a proper `X ⟶ S` for which points in one
  chart with the same affine coordinates and the same image in `S` are equal.
-/

/-! ## Reduced closures of families of complex points -/

section ReducedClosure

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData _root_.IsLocalRing

/-- The images of the complex points `ξ z : Spec ℂ ⟶ X` form a dense subset of `X`. -/
abbrev New.IsDenseFamily {Z : Type} {X : Scheme} (ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)) : Prop :=
  DenseRange fun z : Z ↦ ξ z (closedPoint ℂ)

/-- `X` is reduced and the complex points `ξ z` are dense in it, so that regular functions are
determined by their values at these points. -/
def New.IsSeparatingFamily {Z : Type} {X : Scheme} (ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)) :
    Prop := AlgebraicGeometry.IsReduced X ∧ IsDenseFamily ξ

end ReducedClosure

/-! ## Functions and morphisms on reduced schemes determined by dense points -/

namespace New

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.Set _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn

namespace IsSeparatingFamily

/-- Let `X` be reduced and the complex points `ξ z` dense. Two functions on ring-valued points that
are regular on an open `U` (compatible with ring maps at points of `U`) and agree at all `ξ z`
landing in `U` agree at every ring-valued point `t` landing in `U`. -/
lemma pointFn_ext {Z : Type} {X : Scheme} {ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hξ : IsSeparatingFamily ξ) {U : X.Opens} {f g : PointFn X} (hf : IsRegularOn f U)
    (hg : IsRegularOn g U)
    (h_agree : ∀ z : Z, LandsIn (ξ z) U → f (CommRingCat.of ℂ) (ξ z) = g (CommRingCat.of ℂ) (ξ z))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) :
    f A t = g A t := by
  obtain ⟨h_red, h_dense⟩ := hξ
  -- On `U` both `f` and `g` are given by sections of the structure sheaf.
  obtain ⟨s, hs⟩ := hf.exists_ofSection
  obtain ⟨s', hs'⟩ := hg.exists_ofSection
  suffices h_eq : s - s' = 0 by rw [← hs A t ht, ← hs' A t ht, sub_eq_zero.1 h_eq]
  by_contra hs_ne
  -- On a reduced scheme a nonzero section is invertible on a nonempty open set.
  have h_nonempty : (X.basicOpen (s - s') : Set X).Nonempty := by
    simpa [nonempty_iff_ne_empty] using hs_ne
  -- By density some `ξ z` lies in it: there `s - s'` is a unit, but `f` and `g` agree.
  obtain ⟨z, hz⟩ := h_dense.exists_mem_open (X.basicOpen (s - s')).isOpen h_nonempty
  have hz_U : LandsIn (ξ z) U := (landsIn_iff_mem.2 hz).mono (X.basicOpen_le _)
  exact ((landsIn_basicOpen hz_U _).1 (landsIn_iff_mem.2 hz)).ne_zero
    (by simp [hs _ _ hz_U, hs' _ _ hz_U, h_agree z hz_U])

end IsSeparatingFamily

end New

/-! ## Arcs from dense complex points to arbitrary points -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.BesselGroups
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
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

open _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Finset _root_.IsLocalRing

variable {R : Type*}
  [CommRing R]
  {S : Type*}
  [Fintype S]
  {a b c : S → Type}
  (A : ∀ s : S, Matrix (a s) (b s) R)
  {R' : Type*}
  [CommRing R']
  (φ : R →+* R')

/-! ### Tensor products of matrices and a character -/

/-- The Kronecker product of a finite family of matrices A s: the entry at (β, α) is the product
over s of the entries of A s at (β s, α s). -/
def kroneckerPi : Matrix (∀ s : S, a s) (∀ s : S, b s) R := of fun β α ↦ ∏ s : S, A s (β s) (α s)

/-- The Kronecker product of the products A s * B s is the product of the Kronecker product of the
matrices A s and that of the matrices B s. -/
lemma kroneckerPi_mul [DecidableEq S] [∀ s : S, Fintype (b s)]
    (B : ∀ s : S, Matrix (b s) (c s) R) :
    kroneckerPi (fun s : S ↦ A s * B s) = kroneckerPi A * kroneckerPi B := by
  simp [kroneckerPi, ← ext_iff, Matrix.mul_apply, prod_univ_sum, prod_mul_distrib]

@[simp]
lemma kroneckerPi_one [∀ s : S, DecidableEq (a s)] :
    kroneckerPi (fun s : S ↦ (1 : Matrix (a s) (a s) R)) = 1 := by
  simp [kroneckerPi, ← ext_iff, prod_boole, funext_iff, Matrix.one_apply]

lemma kroneckerPi_map : kroneckerPi (fun s : S ↦ (A s).map φ) = (kroneckerPi A).map φ := by
  simp [kroneckerPi, ← ext_iff]

/-- The function `c ↦ exp (c - conj c)`, a character of `ℂ` of absolute value `1`. -/
def wave (c : ℂ) : ℂ := Complex.exp (c - starRingEnd ℂ c)

@[simp]
lemma norm_wave (c : ℂ) : ‖wave c‖ = 1 := by simp [wave, Complex.norm_exp]

/-! ### The basis, its levels, the form and the frame -/

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α] (lev : n → α)

variable {𝔰}

/-! ### Block triangular groups -/

/-- A matrix has determinant `1` if it is block upper unitriangular for the level function `lev`,
that is, agrees with the identity matrix at every entry (a, b) with `lev b ≤ lev a`. -/
lemma det_eq_one_of_unitriangular {lev : n → α} {Z : Matrix n n R}
    (hZ : ∀ a b : n, lev b ≤ lev a → Z a b = (1 : Matrix n n R) a b) :
    Z.det = 1 := by
  -- the determinant is the product of those of the diagonal blocks, which are `1`
  have h_tri : Z.BlockTriangular lev := fun a b hab ↦ by grind [one_apply_ne]
  have h_blocks : ∀ a : α, Z.toSquareBlock lev a = 1 := fun a ↦ by
    ext x y
    simp [toSquareBlock_def, hZ x y (by grind), one_apply, Subtype.ext_iff]
  simp [h_tri.det, h_blocks]

/-! ### Minors, diagonal scalings, frame matrices and the unitary group -/

/-- The leading principal minor of order `l`: the determinant of the upper left `l × l` block of the
`i × i` matrix `Z`, for `0 ≤ l ≤ i`. -/
def leadingMinor {i : ℕ} (Z : Matrix (Fin i) (Fin i) R) (l : Fin (i + 1)) : R :=
  (Z.submatrix (castLE l.is_le) (castLE l.is_le)).det

variable [StarRing R]

/-- The diagonal matrix on μ with entry p at the index k₀ and 1 at every other index. -/
abbrev Filling.scaleAt {μ : Type*} [DecidableEq μ] (p : R) (k₀ : μ) : Matrix μ μ R :=
  diagonal fun j : μ ↦ if j = k₀ then p else 1

/-! ### The Bessel groups, Levi and parahoric subgroups -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.FrobeniusOrbits
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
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

/-- For a nonzero element `s` of a field, a power of `s` whose integer exponent is a finite sum is
the product of the powers of `s`. -/
theorem New.DiscreteSeries.zpow_sum_of_ne_zero {ι K : Type*} [Field K] {s : K} (hs : s ≠ 0)
    (t : Finset ι) (f : ι → ℤ) : s ^ ∑ i ∈ t, f i = ∏ i ∈ t, s ^ f i := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ hs, ih]

/-!
## Residue fields at self-conjugate places of a CM field

A count of the fixed points of an involution of a finite field, applied to the residue fields at
the finite places of a CM field `E` fixed by complex conjugation. If `E` has a primitive root of
unity of order `5040`, its integers contain a square root `i` of `-1` with `star i = -i`, and an `ω`
with `ω + star ω = 1` and `ω * star ω` even.
-/

/-! ## Frobenius on the roots of polynomials over a finite field -/

/-! ## Sums over `ℤ/N` for `N` prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Topology
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

/-! ## Procyclic images of ℓ-adic characters of compact groups -/

section ProcyclicImage

open _root_.PadicInt _root_.Filter _root_.GRHReadable.Subgroup _root_.Subgroup _root_.ZMod _root_.GRHReadable.Nat _root_.Nat _root_.Filter.Nat _root_.Units

open _root_.MonoidHom in
/-- The element γ generates Γ modulo the kernel of κ: the only closed subgroup that contains γ and
ker κ is Γ. -/
def MonoidHom.IsGeneratorModKer {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    (κ : Γ →* A) (γ : Γ) : Prop :=
  ∀ S : Subgroup Γ, IsClosed (S : Set Γ) → κ.ker ≤ S → γ ∈ S → S = ⊤

end ProcyclicImage
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.Basic
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Adjunction _root_.CommRingCat _root_.CategoryTheory.Over _root_.Equiv _root_.CategoryTheory.Obj _root_.CategoryTheory.AddMonObj _root_.CategoryTheory.AddGrpObj _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor

namespace New

variable {S S' : Scheme.{0}} (b : S' ⟶ S) (O : outParam Type) [CommRing O] (A : Over S)

/-! ### Group objects, ring actions, base change, abelian schemes -/

/-- A commutative group object in schemes over `S`: an additive group object whose addition is
commutative. -/
class abbrev AddObj :=
  AddGrpObj A, IsCommAddMonObj A

attribute [instance] Hom.addCommGroup

export AddMonObj (comp_add add_comp comp_nsmul nsmul_comp comp_zero)

/-- An action of the commutative ring O on a commutative group object A: O-module structures on
all groups Hom(T, A), functorial in T. -/
class ModuleObj [AddObj A] where
  /-- For each `T` over `S`, the group of `T`-points of `A` is an `O`-module. -/
  [homModule (T : Over S) : Module O (T ⟶ A)]
  /-- The action is functorial in `T`: it commutes with pulling points back along `a : T' ⟶ T`. -/
  comp_smul {T' T : Over S} (a : T' ⟶ T) (c : O) (x : T ⟶ A) : a ≫ (c • x : T ⟶ A) = c • a ≫ x

attribute [instance] ModuleObj.homModule
attribute [reducible] ModuleObj.homModule

/-- The commutative group scheme A over S is an abelian scheme: it is smooth and proper over S,
and multiplication by every m ≠ 0 is surjective. -/
class IsAbelianScheme extends AddObj A, Smooth A.hom, IsProper A.hom where
  /-- Multiplication by every natural number `m ≠ 0` is surjective. -/
  nsmul_surjective : ∀ m ≠ (0 : ℕ), Surjective (m • 𝟙 A).left

variable {A B T X Y : Over S} [AddObj A] [AddObj B]
  {R : outParam Type} [CommRing R] [ModuleObj R A] [ModuleObj R B] (c : R) (f : A ⟶ B)

/-- The morphism p : B → A makes B the base change of A along b : S' → S, and composing with p is
R-linear on T-points for every S'-scheme T. -/
structure IsGroupBaseChange {B : Over S'} [AddObj B] [ModuleObj R B]
    (p : (Over.map b).obj B ⟶ A) where
  /-- The square of `p`, `b` and the structure morphisms of `B` and `A` is cartesian. -/
  isPullback : IsPullback p.left B.hom A.hom b
  /-- For each `U` over `S'`, the map `u ↦ (Over.map b).map u ≫ p` from `U`-points of `B` to
  `(Over.map b).obj U`-points of `A` is `R`-linear. -/
  linear {U : Over S'} : IsLinearMap R (@(Over.map b).map U B · ≫ p)

/-! ### Homomorphisms -/

/-- The morphism f : A → B of R-module objects is a homomorphism that commutes with R:
multiplication by c on A followed by f equals c times f, for every c in R. -/
class IsLinear extends IsAddMonHom f where
  /-- Multiplication by `c` on `A` followed by `f` equals `c • f`. -/
  smul_id_comp (c : R) : (c • 𝟙 A) ≫ f = c • f

variable {f}

@[simp]
lemma IsLinear.smul_comp [hf : IsLinear f] (t : T ⟶ A) : (c • t : T ⟶ A) ≫ f = c • t ≫ f := by
  -- `c • t` is `t` followed by multiplication by `c` on `A`
  calc (c • t) ≫ f = t ≫ (c • 𝟙 A) ≫ f := by simp [← Category.assoc, ModuleObj.comp_smul]
    _ = c • t ≫ f := by rw [hf.smul_id_comp, ModuleObj.comp_smul]

-- For all importers, `simp` pulls scalar multiplication out of compositions
-- (`ModuleObj.comp_smul`).
attribute [simp] ModuleObj.comp_smul

/-- Every commutative group object is a `ℤ`-module object: the points form `ℤ`-modules through
integer multiples. -/
instance (priority := low) instModuleObjInt : ModuleObj ℤ A := ⟨by simp [comp_zsmul]⟩

/-! ### Structures on the pullback, and properties of morphisms over the base -/

/-- The pull-back of a commutative group object A along b is a commutative group object. -/
@[irreducible]
instance pullbackAddObj : AddObj ((pullback b).obj A) where
  -- `↓` rewrites with `map_comp` backwards before `simp` visits the subterms
  add_comm := by simp [← LaxBraided.braided_assoc, ↓← map_comp, IsCommAddMonObj.add_comm]

/-- The pull-back along `b` of an `R`-module object `A` is an `R`-module object. -/
instance instModuleObjObjOverSchemePullback : ModuleObj R ((pullback b).obj A) where
  -- Transport the module structure on the points of `A` along the adjunction bijection.
  homModule _ :=
    AddEquiv.module _
      (.symm ⟨(mapPullbackAdj b).homEquiv .., by
        delta pullbackAddObj
        simp [homEquiv, Functor.map_add', comp_add]⟩)
  comp_smul := by simp [smul_def, ← homEquiv_naturality_left, homEquiv_counit]

variable (c : Pic A.left) (x y : T ⟶ A) (f : X ⟶ Y) (z : 𝟙_ (Over S) ⟶ A)

/-- An isomorphism over `S` is an isomorphism of schemes. -/
instance instIsIsoSchemeLeftOfOver_solutions [IsIso f] : IsIso f.left := map_isIso (forget S) f

/-- A morphism `f` over `S` from a proper `S`-scheme to a separated `S`-scheme is proper; `f.1`
is the underlying morphism of schemes `f.left`. -/
instance instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions [IsProper X.hom] [IsSeparated Y.hom] : IsProper f.1 := by
  -- `f.left ≫ Y.hom` is the proper structure morphism `X.hom`
  have h_comp : IsProper (f.left ≫ Y.hom) := by simpa
  exact IsProper.of_comp f.left Y.hom

/-! ### Translations -/

/-- Translation by a section z of A over S: the S-morphism x ↦ x + z from A to itself. -/
@[simp]
abbrev translation : A ⟶ A := 𝟙 A + toUnit A ≫ z

/-- Translation by `z` is an isomorphism, with inverse the translation by `-z`. -/
instance instIsIsoOverSchemeTranslation : IsIso (translation z) where
  out := ⟨translation (-z), by simp [comp_neg, comp_add]⟩

namespace Pic

/-! ### Classes of line bundles at points -/

/-- For c in Pic A and a T-point x of A, the pull-back x^*c in Pic T. -/
def atPoint : Pic T.left := c.pull x.left

/-- For c in Pic A and T-points x, y of A, the class ⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in
Pic T. -/
def pairing : Pic T.left := c.atPoint (x + y) - c.atPoint x - c.atPoint y + c.atPoint 0

/-- The parallelogram law for a class c in Pic A: (x+y)^*c + (x−y)^*c + 2·0^*c = 2(x^*c + y^*c)
in Pic T for all T-points x, y of A and all S-schemes T. -/
def ParallelogramLaw : Prop :=
  ∀ ⦃T : Over S⦄ (x y : T ⟶ A),
    c.atPoint (x + y) + c.atPoint (x - y) + 2 • c.atPoint 0 = 2 • (c.atPoint x + c.atPoint y)

end Pic

end New

end AbelianScheme

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory in
open _root_.CategoryTheory _root_.CategoryTheory.Over in
/-- For `b : X ⟶ Y` in a category, a commuting square `(Over.map b).map u ≫ p = p ≫ v` of morphisms
over `Y` gives the square `u.left ≫ p.left = p.left ≫ v.left` of the underlying morphisms. -/
lemma CategoryTheory.Over.left_comp_left_eq_of_map_comp_eq {C : Type*} [Category C]
    {X Y : C} {b : X ⟶ Y} {U : Over X} {V : Over Y} {p : (Over.map b).obj U ⟶ V} {u : U ⟶ U}
    {v : V ⟶ V} (h_comm : (Over.map b).map u ≫ p = p ≫ v) : u.left ≫ p.left = p.left ≫ v.left := by
  simpa using congrArg CommaMorphism.left h_comm

/-!
## Points, sections and homomorphisms under base change

Throughout, `h : New.IsGroupBaseChange b p` says that `p` presents the group object `A'` over `S'`
as the base change of `A` along `b : S' ⟶ S`.
-/

namespace New.IsGroupBaseChange

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Over _root_.CategoryTheory.CartesianMonoidalCategory

variable {S S' : AlgebraicGeometry.Scheme} {b : S' ⟶ S} {O : Type} [CommRing O] {A' : Over S'}
  {A : Over S} [AddObj (S := S') A'] [AddObj (S := S) A] [ModuleObj O A'] [ModuleObj O A]
  {p : (Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange (A := A) (B := A') b p)

/-- For an O-compatible base change p : A' → A and an S'-scheme T, the O-linear bijection
x ↦ (Over.map b).map x ≫ p from T-points of A' over S' to T-points of A over S. -/
@[simps! -isSimp apply]
def pointEquiv {T : Over S'} : (T ⟶ A') ≃ₗ[O] ((Over.map b).obj T ⟶ A) :=
  -- the linear map `u ↦ (map b).map u ≫ p`, inverted by the universal property of the pull-back
  LinearEquiv.mk (h.linear (U := T)).mk' (fun u ↦ homMk (h.isPullback.lift u.left T.hom u.w))
    (by
      -- `cat_disch` uses this: two morphisms into the pull-back `A'` agree if they agree after `p`
      -- and after `A'.hom`
      have h_ext : ∀ (W : AlgebraicGeometry.Scheme) (k l : W ⟶ A'.left),
          k ≫ p.left = l ≫ p.left → k ≫ A'.hom = l ≫ A'.hom → k = l :=
        fun W k l ↦ h.isPullback.hom_ext
      cat_disch)
    (by cat_disch)

/-- For a base change A' of A along b : S' → S, the O-linear map pulling sections of A over S
back to sections of A' over S'. -/
def pullSection : (𝟙_ (Over S) ⟶ A) →ₗ[O] 𝟙_ (Over S') ⟶ A' :=
  h.pointEquiv.symm.toLinearMap ∘ₗ
    ⟨⟨fun z ↦ toUnit ((Over.map b).obj (𝟙_ (Over S'))) ≫ z,
        comp_add (toUnit ((Over.map b).obj (𝟙_ (Over S'))))⟩,
      by simp⟩

@[reassoc]
lemma pullSection_comp (z : 𝟙_ (Over S) ⟶ A) : (h.pullSection z).left ≫ p.left = b ≫ z.left := by
  simp [pullSection, pointEquiv]

/-- `p` commutes with multiplication by `m` in `O` on `A'` and on `A`. -/
lemma smul_id_comp (h : IsGroupBaseChange (A := A) (B := A') b p) (m : O) :
    (m • 𝟙 A').left ≫ p.left = p.left ≫ (m • 𝟙 A).left := by
  -- the map `u ↦ (map b).map u ≫ p` is linear; apply this to `m • 𝟙 A'`
  have h_comm : (map b).map (m • 𝟙 A') ≫ p = p ≫ (m • 𝟙 A) := by
    simpa using h.linear.map_smul m (𝟙 A')
  exact Over.left_comp_left_eq_of_map_comp_eq h_comm

/-- `p` commutes with multiplication by a natural number `m` on `A'` and on `A`. -/
lemma nsmul_id_comp (h : IsGroupBaseChange (A := A) (B := A') b p) (m : ℕ) :
    (m • 𝟙 A').left ≫ p.left = p.left ≫ (m • 𝟙 A).left :=
  mod_cast h.smul_id_comp m

end New.IsGroupBaseChange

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
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Kronecker
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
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

open _root_.Matrix _root_.Kronecker

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Applying a ring homomorphism `f` entrywise commutes with the Kronecker product:
(A ⊗ B).map f = A.map f ⊗ B.map f. -/
lemma New.map_kronecker {a b c d R S : Type*} [Ring R] [Ring S] (f : R →+* S) (A : Matrix a b R)
    (B : Matrix c d R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  aesop
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.SieveSystem
attribute [-instance] _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sieve systems over places: products, positivity and lower semicontinuity

An abstract sieve. A system `New.SieveSystem` over a ring `C` with a measure (a place, or a product
of places) consists of forms `J i p q`, `i ≤ n + 1`, on pairs of sequences ("heads"), each but the
last the integral of the next one over a common entry, with bounds `B₀`, `Λ`, `β`.

* `New.SieveSystem.pi`: a product of finitely many systems on `ℂ` (one for each real
  place in the application) and one more system is a system.
* `New.SieveSystem.integrable_sum_update`, `New.SieveSystem.integral_sum_update`,
  `New.SieveSystem.norm_integral_mul_sum_update_le`: sum the forms `J (i + 1)` over all pairs of
  heads from one finite family, with a common entry at position `i ≤ n`. The sum is integrable in
  the common entry, its integral is the sum of the `J i`, and its twisted integrals are bounded by
  `β` and `Λ`. `New.SieveSystem.integrable_and_integral_sum_update` collects the three.
* `New.SieveSystem.sum_nonneg`, `New.SieveSystem.lowerSemicontinuousAt_sum`: such a sum is
  nonnegative, and its real part is lower semicontinuous in a parameter `x : C` at each point where
  every head is continuous. `New.SieveSystem.sum_nonneg_and_lowerSemicontinuousAt` collects the two.
* `New.dampedPower`, `New.headWeight`: the decay in the frequency and the weights `Λ` of the heads
  at the real places.

## Relation to the literature

See `New.Spanning.MainTerm.GlobalSieve` for related work.
-/

noncomputable section

open _root_.MeasureTheory _root_.Finset _root_.Function _root_.Matrix _root_.ComplexOrder

namespace New

/-- The gain at the ratio `r`: the function `r ^ k * min 1 r ^ 6`. -/
def dampedPower (k : ℕ) (r : ℝ) : ℝ := r ^ k * min 1 r ^ 6

/-- The weight of a head `p` (with entries in `ℂˣ`) of length `i` at a real place. It is zero unless
the partial products `δ = p 0 * ⋯ * p l`, `l < i`, have modulus at most `R`, and then it is the
product of the numbers `max 1 ‖δ‖⁻¹ ^ K`. -/
def headWeight (R : ℝ) (K i : ℕ) (p : ℕ → ℂˣ) : ℝ :=
  ∏ l ∈ range i,
    let δ : ℂ := ∏ a ∈ range (l + 1), (p a : ℂ)
    if ‖δ‖ ≤ R then max 1 ‖δ‖⁻¹ ^ K else 0

variable {C U τ : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U] [Fintype τ]

/-- The axioms of the sieve at a place or a product of places: `C` is a ring with a measure, `u c`
is the entry given by `c ∈ C`, and `ι` maps entries back to `C` (in the applications `x ↦ x⁻¹`,
times a constant at the finite places). The forms `J i p q`, `i ≤ n + 1`, pair two sequences of
entries, called heads, with weights `Λ i p`. The field `integrable_and_integral_update` makes each
form but the top one the integral of the next over a common entry, and bounds the same integral
twisted by `ψ (ξ * c)` at a unit `ξ` in terms of the decay `β ξ`. The top form `J (n + 1)` is
continuous, and positive semidefinite on heads with a common entry at position `n`. The bottom form
`J 0` has modulus at most `En`. -/
structure SieveSystem (u : C → U) (ι : U → C) (n : ℕ) (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (ψ : C → ℂ)
    (En : ℝ) (Λ : ℕ → (ℕ → U) → ℝ) (β : C → ℝ) : Prop where
  /-- The function `ψ` takes the value `1` at `0`. -/
  psi_zero : ψ 0 = 1
  /-- For `i ≤ n`, give both heads the entry `u c` at position `i`. Then `ψ (ξ * c)` times the form
  `J (i + 1)` is integrable in `c`; its integral is `J i p q` if `ξ = 0`, and has modulus at most
  `β ξ * (Λ i p * Λ i q)` if `ξ` is a unit. -/
  integrable_and_integral_update (i : ℕ) (p q : ℕ → U) (ξ : C) :
      i ≤ n →
      let f (c : C) : ℂ := ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c))
      Integrable f ∧
      (ξ = 0 → ∫ c : C, f c = J i p q) ∧
      (IsUnit ξ → ‖∫ c : C, f c‖ ≤ β ξ * (Λ i p * Λ i q))
  /-- The top form `J (n + 1)` is a positive semidefinite kernel on heads with the same entry at
  position `n`. -/
  posSemidef {κ : Type} [Fintype κ] (a : κ → ℕ → U) (t : U) :
      (∀ i : κ, a i n = t) → (Matrix.of fun i j : κ ↦ J (n + 1) (a i) (a j)).PosSemidef
  /-- The top form `J (n + 1)` is jointly continuous. -/
  continuous : Continuous (J (n + 1)).uncurry
  /-- The bottom form `J 0` has modulus at most `En`. -/
  norm_bot_le (p q : ℕ → U) : ‖J 0 p q‖ ≤ En
  /-- For `i < n`, if `ξ = ι (p i) - ι (q i)` is a unit, then `J (i + 1) p q` has modulus at most
  `β ξ * (Λ (i + 1) p * Λ (i + 1) q)`. -/
  norm_le_of_isUnit_sub (i : ℕ) (p q : ℕ → U) :
      i < n →
      let ξ : C := ι (p i) - ι (q i)
      IsUnit ξ → ‖J (i + 1) p q‖ ≤ β ξ * (Λ (i + 1) p * Λ (i + 1) q)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.TwistingData
attribute [-instance] _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frobenius cycles, the twisted action of GL_k(W), depth and defect

This file contains the definitions for the theorem on elementary divisors
(`New.FrobeniusCycle.elementary_divisors`). Let `W` be a local ring with finite residue field.
Variables are pairs `(b, s)` of an index `b : Fin k` and a letter `s : ZMod N`.

## Main definitions and results

* `New.FrobeniusCycle`: a prime number `p` with a square root `sqrtPrime` in `R`, a power `P` of
  `p`, and ring maps `embedding s : W → R`, each marked even or odd, and each the `P`-th power of
  the one before modulo `p`.
* `New.FrobeniusCycle.letterMatrix`, `New.FrobeniusCycle.polyAction`,
  `New.FrobeniusCycle.letterRep`: `g` acts on the letter `s` through the image under `embedding s`
  of `g` (even) or of its inverse transpose (odd), both on polynomials and on coefficient vectors of
  forms of degree `n` in each letter. `New.FrobeniusCycle.polyAction_polyOfCoeffs` says that the two
  actions agree.
* `New.FrobeniusCycle.depth`, `New.FrobeniusCycle.defectWeight`: the depth of a monomial, and the
  weight of a variable in the defect of a monomial at a letter.
* `New.FrobeniusCycle.translatesIn`, `New.FrobeniusCycle.defectConditions`: vectors whose
  translates have given coefficients in an ideal.
* `New.FrobeniusCycle.deepForms`: vectors all of whose translates have only monomials of large
  depth.

Notions from other files:
* `New.linSubst z`: for a matrix `z` over `R`, the `R`-algebra map of polynomial rings that sends
  `X b` to `∑ t, z t b • X t`.
* `New.Monomials σ n`: the exponent vectors of degree `n` on the variables `σ`.
* `New.exponentOf β`, `New.polyOfCoeffs F`: the exponent vector on the variables `(b, s)` that is
  `β s` in the letter `s`, and the polynomial `∑ β, F β • x ^ β`.
* `New.symPowMatrix n`, `New.kroneckerPi`: the `n`-th symmetric power of a matrix, and the Kronecker
  product of a family of matrices.
* `New.levi W τ`, `New.parahoric W τ`: for a labelling `τ : Fin k → ℕ` of the indices, the matrices
  in `GL_k(W)` whose entry `(i, j)` is zero whenever `τ i ≠ τ j`, and those whose entry `(i, j)`
  lies in the maximal ideal of `W` whenever `τ i < τ j`.

## Notation

Matrices act on vectors of coefficients, so they are the transposes of the matrices substituted in
the variables: for both parities, the translate of a polynomial `h` in the letter `s` by `g` is
`h ∘ g_sᵀ`, where `g_s = T.letterMatrix s g`.

## Relation to the literature

See `New.UpperBound.ElementaryDivisors.DefectCount` for related work.
-/

noncomputable section

namespace New

open _root_.Fintype _root_.Finset _root_.MvPolynomial _root_.Matrix _root_.IsLocalRing _root_.Ideal

/-- The exponents of the monomials that are homogeneous of degree `n` in each of the `N` letters,
with `k` variables in each letter. -/
abbrev Exponents (N k n : ℕ) : Type := ZMod N → Monomials (Fin k) n

/-- For natural `r`, the labelling of the indices `b : Fin k` that is `0` if `b < r` and `1`
otherwise. -/
def twoBlock (k r : ℕ) (b : Fin k) : ℕ := if (b : ℕ) < r then 0 else 1

/-- The number `c* = 3 k c`, for the rank `k` and a precision `c` of congruences modulo powers of
the square root of `p`. It is the unit in which later files state their thresholds for defects. -/
def defectThreshold (k c : ℕ) : ℕ := 3 * k * c

lemma three_mul_le_defectThreshold {k : ℕ} (hk : 0 < k) (c : ℕ) : 3 * c ≤ defectThreshold k c :=
  Nat.mul_le_mul_right c (Nat.le_mul_of_pos_right 3 hk)

/-- A Frobenius cycle: a prime `p` with `P = p ^ frobExp ≥ 5`, where the residue field of `W` has
`P ^ N` elements. It also gives ring maps `embedding s : W → R` for `s` in `ℤ/N`, alternately even
and odd, with `embedding (s + 1) ≡ embedding s ^ P` modulo `p`, and an element `sqrtPrime` of `R`
with `sqrtPrime ^ 2 = p`. -/
structure FrobeniusCycle (N : ℕ) (W R : Type) [CommRing W] [IsLocalRing W] [CommRing R] where
  /-- The prime `p`. -/
  p : ℕ
  /-- The exponent `frobExp`, with `P = p ^ frobExp`. -/
  frobExp : ℕ
  /-- The ring maps `ι_s : W → R`, one for each letter `s ∈ ℤ/N`. -/
  embedding : ZMod N → W →+* R
  /-- Whether the letter `s` is even (`true`) or odd (`false`). -/
  isEven : ZMod N → Bool
  /-- A square root of `p` in `R`. -/
  sqrtPrime : R
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `P = p ^ frobExp` is at least `5`. -/
  five_le_P : 5 ≤ p ^ frobExp
  /-- `sqrtPrime ^ 2 = p` in `R`. -/
  sqrtPrime_sq : sqrtPrime ^ 2 = p
  /-- `embedding (s + 1) ≡ embedding s ^ P` modulo `p`. -/
  frobenius_congr (s : ZMod N) (x : W) : (p : R) ∣ embedding (s + 1) x - embedding s x ^ p ^ frobExp
  /-- Even and odd letters alternate. -/
  isEven_succ (s : ZMod N) : isEven (s + 1) = !isEven s
  /-- The residue field of `W` has `(p ^ frobExp) ^ N` elements. -/
  card_residueField : Nat.card (IsLocalRing.ResidueField W) = (p ^ frobExp) ^ N

namespace FrobeniusCycle

variable {k N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R') [NeZero N] (T : FrobeniusCycle N W R) (n r : ℕ) (i : ZMod N) (a a' : Fin k)
  (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × ZMod N)

/-! ### The twisted action -/

/-- The prime power `P = p ^ frobExp` of the Frobenius cycle. -/
abbrev P : ℕ := T.p ^ T.frobExp

/-- The number `q = P ^ N` of elements of the residue field of `W`. -/
abbrev q : ℕ := T.P ^ N

/-- For a Frobenius cycle over `R` and a ring map `φ : R →+* R'`, the Frobenius cycle over `R'`
obtained by composing each ring map `embedding s` with `φ` and applying `φ` to `sqrtPrime`. -/
def map : FrobeniusCycle N W R' :=
  { T with
    embedding := φ.comp ∘ T.embedding
    sqrtPrime := φ T.sqrtPrime
    sqrtPrime_sq := by simp [← map_pow, sqrtPrime_sq]
    frobenius_congr s x := by simpa using map_dvd φ (T.frobenius_congr s x) }

/-- The homomorphism sending g in GL_k(W) to the matrix g_s over R: ι_s(g) if the letter s is
even, ι_s of the inverse transpose if s is odd. -/
@[simps -isSimp]
def letterMatrix : GL (Fin k) W →* Matrix (Fin k) (Fin k) R where
  toFun g := (if T.isEven s then ↑g else g⁻¹.1ᵀ).map (T.embedding s)
  map_one' := by simp
  map_mul' g h := by cases T.isEven s <;> simp [Matrix.map_mul]

/-- The action of GL_k(W) on polynomials in the variables x_{bs}: g sends x_{bs} to ∑_c
(g_s)_{cb} x_{cs}, with g_s = `New.FrobeniusCycle.letterMatrix` s g. -/
def polyAction :
    GL (Fin k) W →* MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) R where
  toFun g := linSubst (blockDiagonal fun s : ZMod N ↦ T.letterMatrix s g)
  map_one' := by simp [← Pi.one_def, AlgHom.ext_iff]
  map_mul' := by simp [AlgHom.ext_iff, linSubst_mul]

/-- The matrix ρ(g) of g in GL_k(W) on forms of degree n in each letter: the Kronecker product
over s of the n-th symmetric powers of `New.FrobeniusCycle.letterMatrix` s g. -/
@[simps -isSimp]
def letterRep : GL (Fin k) W →* Matrix (Exponents N k n) (Exponents N k n) R :=
  ({ toFun g := kroneckerPi fun s : ZMod N ↦ symPowMatrix n (T.letterMatrix s g)
     map_one' := by simp
     map_mul' := by simp [kroneckerPi_mul] } : GL (Fin k) W →* _)

/-! ### Depth, defect and the coefficient condition -/

/-- The indicator of the deep variables `x = (b, s)`, with `b` counted from `0`: it is `1` if `s`
is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise. -/
def deepIndicator : ℕ := if T.isEven x.2 ↔ r ≤ (x.1 : ℕ) then 1 else 0

/-- The depth of a family β of exponent vectors of degree n, one for each letter: the total degree
of the monomial x^β in the variables that are deep for r (`New.FrobeniusCycle.deepIndicator`). -/
def depth (k n r : ℕ) (β : Exponents N k n) : ℕ := (exponentOf β).weight (T.deepIndicator r)

/-- For indices a,a' and letter s, the variable index (a',s) if s is even and (a,s) if s is odd. -/
@[simps]
def rootVar : Fin k × ZMod N := (if T.isEven s then a' else a, s)

/-- The weight of the variable `x = (b, s)` in the defect of a monomial at the letter `i` along the
root `(a, a')`; the defect is the sum of these weights over the monomial. Write
`u_s = T.rootVar a a' s` and `ū_s = T.rootVar a' a s`. The weight is `P ^ ((s - i) mod N) / (q - 1)`
times `[x = u_s] - [x = ū_s]`, plus `1` if `x = u_i`. For the recursive description of the defect
see `New.FrobeniusCycle.defectWeight_dotProduct_permStep`. -/
def defectWeight : ℝ :=
  ((if x = T.rootVar a a' x.2 then (T.P : ℝ) ^ (1 + (x.2 - 1 - i).val) else 0) -
    if x = T.rootVar a' a x.2 then (T.P : ℝ) ^ (x.2 - i).val else 0) / (T.q - 1)

/-! ### First properties -/

omit [NeZero N] in
lemma one_lt_P : (1 : ℝ) < T.P := mod_cast Nat.one_lt_ofNat.trans_le T.five_le_P

lemma one_lt_q : (1 : ℝ) < T.q := by simpa using one_lt_pow₀ T.one_lt_P (NeZero.ne N)

omit [NeZero N] in
/-- For a Frobenius cycle `T` and natural `n`, the ring map of the letter `s + n` is the `P ^ n`-th
power of that of the letter `s` modulo `p`. -/
lemma frobenius_pow_congr (x : W) : (T.p : R) ∣ T.embedding (s + n) x - T.embedding s x ^ T.P ^
  n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Raise the induction hypothesis to the power `P`, then take one step by `T.frobenius_congr`.
    have h_pow : (T.p : R) ∣ T.embedding (s + n) x ^ T.P - (T.embedding s x ^ T.P ^ n) ^ T.P :=
      ih.trans (sub_dvd_pow_sub_pow ..)
    simpa [← add_assoc, pow_succ, pow_mul] using (T.frobenius_congr (s + n) x).add h_pow

variable {n r i a a' g x}

omit [NeZero N] in
lemma sqrtPrime_ne_zero [CharZero R] : T.sqrtPrime ≠ 0 := by
  intro hw
  have hp : (T.p : R) = 0 := by simp [← T.sqrtPrime_sq, hw]
  exact T.prime.ne_zero (Nat.cast_eq_zero.1 hp)

omit [NeZero N] in
lemma finite_residueField (T : FrobeniusCycle N W R) : Finite (IsLocalRing.ResidueField W) :=
  Nat.finite_of_card_ne_zero (by simp [T.card_residueField, T.prime.ne_zero])

/-- The ring map `T.embedding s : W → R` of the letter `s` sends the maximal ideal of `W` into
`(p)`. -/
lemma p_dvd_embedding_of_mem_maximalIdeal {y : W} (hy_mem : y ∈ maximalIdeal W) :
    (T.p : R) ∣ T.embedding s y := by
  -- As `ι s y ≡ (ι s y) ^ q` modulo `p`, the prime `p` divides `ι s y * ι s (1 - y ^ (q - 1))`,
  -- whose last factor is a unit.
  have hq : 1 < T.q := mod_cast T.one_lt_q
  have h_unit : IsUnit (1 - y ^ (T.q - 1)) :=
    isUnit_one_sub_self_of_mem_nonunits _ (pow_mem_of_mem _ hy_mem _ (Nat.sub_pos_of_lt hq))
  have h_factor : T.embedding s y * T.embedding s (1 - y ^ (T.q - 1)) = T.embedding s y -
    T.embedding s y ^ T.q := by
    simp [mul_sub, mul_pow_sub_one, T.prime.ne_zero]
  rw [← (h_unit.map (T.embedding s)).dvd_mul_right, h_factor]
  simpa [ZMod.natCast_self] using T.frobenius_pow_congr N s y

/-- Under `T.polyAction`, an element `g` of GL_k(W) sends the variable `X x`, where `x = (c, s)`, to
`∑ b, (g_s) b c • X (b, s)`, where `g_s = T.letterMatrix s g`. -/
lemma polyAction_X (T : FrobeniusCycle N W R) {g : GL (Fin k) W} {x : Fin k × ZMod N} :
    T.polyAction g (X x) = ∑ b : Fin k, C (T.letterMatrix x.2 g b x.1) * X (b, x.2) := by
  simp [polyAction, linSubst, blockDiagonal, smul_eq_C_mul, sum_prod_type_right]

/-- Fix a threshold `r`. The variable `(b, s)` is deep if `s` is even and `r ≤ b`, or `s` is odd and
`b < r`; the number `T.deepIndicator r (b, s)` is `1` on deep variables and `0` on the others.
An element `β` of `Exponents N k n` is a monomial of degree `n` in each letter, and
`T.depth k n r β` is its degree in the deep variables. The diagonal matrix with entries
`t ^ T.depth k n r β` is the Kronecker product over the letters `s` of the `n`-th symmetric powers
of the diagonal matrices that scale the deep variables of `s` by `t` and fix the others. -/
lemma diagonal_pow_depth (T : FrobeniusCycle N W R) {n r : ℕ} (t : R) :
    diagonal (fun β : Exponents N k n ↦ t ^ T.depth k n r β) =
      kroneckerPi fun s : ZMod N ↦
        symPowMatrix n (diagonal fun b : Fin k ↦ t ^ T.deepIndicator r (b, s)) := by
  -- In each letter a diagonal substitution scales a monomial by the product of the factors of its
  -- variables, and the exponents of `t` add up to the depth.
  set δ : Fin k × ZMod N → ℕ := T.deepIndicator r with hδ
  have h_scale (s : ZMod N) (α : Fin k →₀ ℕ) :
      linSubst (diagonal fun b : Fin k ↦ t ^ δ (b, s)) (monomial α 1) =
        monomial α (t ^ ∑ b : Fin k, α b * δ (b, s)) := by
    simp [monomial_eq, linSubst, diagonal_apply, smul_eq_C_mul, Finsupp.prod_fintype, mul_pow,
      prod_mul_distrib, ← prod_pow_eq_pow_sum, pow_mul']
  have h_letter (s : ZMod N) : symPowMatrix n (diagonal fun b : Fin k ↦ t ^ δ (b, s)) =
      diagonal fun α : Monomials (Fin k) n ↦ t ^ ∑ b : Fin k, α.val b * δ (b, s) := by
    ext α β
    by_cases h_eq : α = β
    · simp [symPowMatrix, h_scale, h_eq]
    · simp [symPowMatrix, h_scale, coeff_monomial, h_eq, Ne.symm h_eq]
  have h_depth (β : Exponents N k n) :
      T.depth k n r β = ∑ s : ZMod N, ∑ b : Fin k, (β s).val b * δ (b, s) := by
    simp [depth, exponentOf, Finsupp.weight_eq_sum, sum_prod_type_right, hδ]
  ext α β
  simp [h_letter, h_depth, kroneckerPi, diagonal_apply, Fintype.prod_ite_zero, funext_iff,
    prod_pow_eq_pow_sum]

/-- For a Frobenius cycle `T`, an element `g` of `GL_k(W)` acts on polynomials in the variables
`x_{(b, s)}` by `T.polyAction g`: in each letter `s` it substitutes linearly by the matrix
`T.letterMatrix s g`, which is the image in `R` of `g` (even `s`) or of its inverse transpose
(odd `s`). A coefficient vector `F` stands for the form `∑ β, F β • x ^ β` of degree `n` in each
letter. The matrix `T.letterRep n g`, the Kronecker product over the letters of the `n`-th symmetric
powers of these matrices, represents the action on such forms. -/
lemma polyAction_polyOfCoeffs (T : FrobeniusCycle N W R) {n : ℕ} {g : GL (Fin k) W}
    (F : Exponents N k n → R) :
    T.polyAction g (polyOfCoeffs F) = polyOfCoeffs (T.letterRep n g *ᵥ F) := by
  -- `mono s` renames to the variables of the letter `s`. The image of the monomial `α s` is a form
  -- of degree `n`, which we expand in monomials; then we multiply over the letters.
  let mono (s : ZMod N) (f : MvPolynomial (Fin k) R) : MvPolynomial (Fin k × ZMod N) R :=
    rename (fun b : Fin k ↦ (b, s)) f
  have expand (α : Exponents N k n) (s : ZMod N) :
      linSubst (T.letterMatrix s g) (monomial (α s) 1) =
        ∑ β : Monomials (Fin k) n, symPowMatrix n (T.letterMatrix s g) β (α s) • monomial β 1 :=
    (sum_monomials_eq_of_isHomogeneous ((α s).isHomogeneous_linSubst (T.letterMatrix s g))).symm
  calc T.polyAction g (polyOfCoeffs F)
      = ∑ α, F α • ∏ s, mono s (linSubst (T.letterMatrix s g) (monomial (α s) 1)) := by
        simp [mono, monomial_eq, polyAction, linSubst, blockDiagonal, smul_eq_C_mul,
          sum_prod_type_right, polyOfCoeffs, exponentOf, prod_prod_type_right]
    _ = ∑ α, F α • ∑ β, T.letterRep n g β α • ∏ s, mono s (monomial (β s) 1) := by
        simp [expand, mono, prod_univ_sum, prod_smul, letterRep, kroneckerPi, -univ_eq_attach]
    _ = polyOfCoeffs (T.letterRep n g *ᵥ F) := by
        simp [mono, monomial_eq, polyOfCoeffs, exponentOf, prod_prod_type_right, mulVec_eq_sum,
          smul_eq_C_mul, Finset.mul_sum]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The matrix of `g` on forms for the Frobenius cycle `T.map φ`, obtained from `T` along the ring
map `φ : R →+* R'`, is the entrywise image under `φ` of the matrix of `g` for `T`. -/
lemma letterRep_map : (T.map φ).letterRep n g = (T.letterRep n g).map φ := by
  have h_letterMatrix_map (s : ZMod N) :
      (T.map φ).letterMatrix s g = (T.letterMatrix s g).map φ := rfl
  ext β α
  simp [h_letterMatrix_map, letterRep, kroneckerPi, symPowMatrix, linSubst, smul_eq_C_mul,
    map_bind₁, ← coeff_map]

@[simp]
lemma one_add_val_sub_one_sub : 1 + (s - 1 - i).val = if s = i then N else (s - i).val := by
  zify
  simp [sub_right_comm, ZMod.cast_sub_one, sub_eq_zero]

/-! ### Bounds on the defect weights -/

/-- For a Frobenius cycle `T`, let `P = T.P` be its prime power, which is at least `5`, and let
`q = T.q = P ^ N`. For every letter `s` one has `5 P ^ s ≤ q`, where `s` is read in
`{0, …, N - 1}`. -/
lemma five_mul_P_pow_le_q : 5 * T.P ^ s.val ≤ T.q :=
  calc 5 * T.P ^ s.val ≤ T.P ^ (s.val + 1) := by grw [pow_succ', T.five_le_P]
    _ ≤ T.P ^ N := Nat.pow_le_pow_right (pow_pos T.prime.pos T.frobExp) s.val_lt

lemma five_le_q : (5 : ℝ) ≤ T.q := mod_cast T.five_le_P.trans (Nat.le_self_pow (NeZero.ne N) T.P)

end FrobeniusCycle

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.RootLemma
attribute [-instance] _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.IsRealFiltration end GRHReadable.New.IsRealFiltration
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gauss filtrations, Stepanov's count and the root lemma

The group GL_k(W) acts on polynomials over R in variables x_{b,s} (b < k, s ∈ ℤ/N) through a
`New.FrobeniusCycle`: a power P of a prime p, ring maps ι_s : W → R with ι_{s+1} ≡ ι_s^P mod p,
and w in R with w² = p. The indices s ∈ ℤ/N are called letters and are alternately even and odd.
This file shows which monomials can carry the least w-adic order plus weight among all translates
of a polynomial.

* `New.stepanov_count`: Stepanov's count of zeros at the residue classes of a local ring.
* `New.IsRealFiltration`, `New.adicFiltration`, `New.gaussFiltration`: multiplicative filtrations
  indexed by ℝ, the w-adic one, and the Gauss filtration on polynomials with weighted variables.
* `New.FrobeniusCycle.RootAt`: a root and a letter, with the variables X_s, Y_s, the substitution
  that defines the auxiliary polynomial, and its expansions at the rational points.
* `New.FrobeniusCycle.defect_nonpos_of_extreme_term`: for weights that rise by an amount in [1/2, 1]
  from X_s to Y_s, a term of least order plus weight among all translates by SL₂(W) has defect at
  most 0 (see `New.FrobeniusCycle.defectWeight`).

The proof compares the degree of an auxiliary binary form with its zeros at the q + 1 rational
points of the projective line, in the affine coordinate t. For an extreme term it writes the defect
in the two variables X_s, Y_s of each letter, substitutes polynomials in t for them, and expands one
coefficient at infinity (which gives its degree) and at the q finite points.

Notions from other files:
* `New.FrobeniusCycle.polyAction`: the action of GL_k(W) on polynomials in the variables x_{b,s}; g
  sends x_{b,s} to ∑_c (g_s)_{cb} x_{c,s}, where g_s is ι_s(g) for even letters s and ι_s of the
  inverse transpose of g for odd s.
* `New.levi`: the Levi subgroup of a labelling τ of the indices, the matrices in GL_k(W) whose (i,j)
  entry vanishes whenever τ(i) ≠ τ(j).
* `New.FrobeniusCycle.rootVar`: for indices a, a' and a letter s, the variable (a',s) if s is even
  and (a,s) if s is odd.
* `New.FrobeniusCycle.defectWeight`: at a letter i along a root (a, a'), the weight of x_{b,s} is a
  signed multiple of P^((s - i) mod N) / (q - 1) at the variables X_s, Y_s and 0 elsewhere, plus 1
  at Y_i; the sum of these weights over a monomial is its defect.

## Notation

After the substitution the variable Y_s, s ≠ i, is kept by `mainSubst` as the variable
`X (D.varY s)` of the letter s. The functions `RootAt.sign` and `RootAt.moveSign` carry the signs.

## Relation to the literature

The group SL₂(W), placed in two rows and columns of GL_k(W), acts on polynomials in a circle of
variable sets, alternately by Frobenius twists and by inverse transposes, and a term that is least
for valuation plus a suitable weight among all translates has exponents obeying linear inequalities.
Other files use them to bound the elementary divisors of the Hecke operator. Twisted Dickson forms
on Frobenius twists of symmetric powers, weight inequalities via the Lang map, and the count of
zeros against degree are known in the literature. Related work: Ghate–Jana, Modular representations
of GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of
G-zips, 2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.
-/

namespace New

/-! ### Filtrations and Gauss weights -/

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where
  /-- The filtration is decreasing: `F t ≤ F s` for `s ≤ t`. -/
  antitone : Antitone F

open _root_.MvPolynomial _root_.Matrix _root_.Finsupp _root_.SetLike _root_.GRHReadable.Nat _root_.Nat _root_.Ideal.Quotient _root_.GRHReadable.New.IsRealFiltration _root_.AddSubgroup

section Filtration

variable {σ : Type*} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- For a ring element `w` and real `t`, the additive subgroup of elements divisible by `w` to the
power `max(⌈t⌉, 0)`. -/
@[simp] def adicFiltration (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp
  neg_mem' := by simp

instance instIsRealFiltrationAdicFiltration (w : R) : IsRealFiltration (adicFiltration w) where
  one_mem := by simp
  mul_mem s t x y hx hy :=
    calc w ^ ⌈s + t⌉₊ ∣ w ^ (⌈s⌉₊ + ⌈t⌉₊) := pow_dvd_pow w (ceil_add_le s t)
      _ ∣ x • y := by simpa [pow_add] using mul_dvd_mul hx hy
  antitone s t hst x hx := (pow_dvd_pow w (ceil_mono hst)).trans hx

/-- The Gauss filtration: for subgroups `F t` of `R` and weights `c` of the variables, the additive
group of polynomials whose coefficient at each `x ^ α` lies in `F (t - c · α)`. -/
def gaussFiltration (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α)}
  add_mem' hf hg α := by simpa using add_mem (hf α) (hg α)
  zero_mem' := by simp
  neg_mem' := by simp

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {w : R} {t : ℝ}

lemma mem_gaussFiltration_iff {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α) := Iff.rfl

lemma mem_adicFiltration_of_nonpos {x : R} (h_nonpos : x ≠ 0 → t ≤ 0) :
    x ∈ adicFiltration w t := by
  by_cases hx : x = 0 <;> simp_all [ceil_eq_zero.2]

/-- The term `x * X ^ α` lies in the level `t` of the Gauss filtration if `x` lies in
`F (t - c · α)`. -/
lemma monomial_mem_gaussFiltration {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - weight c α)) :
    monomial α x ∈ gaussFiltration F c t := by
  classical grind [mem_gaussFiltration_iff, coeff_monomial, zero_mem]

lemma C_mem_gaussFiltration {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t := monomial_mem_gaussFiltration (by simpa)

open scoped _root_.Classical in
instance instIsRealFiltrationMvPolynomialGaussFiltration {σ R : Type} [CommRing R] {F : ℝ → AddSubgroup R} {c : σ → ℝ} [IsRealFiltration F] :
    IsRealFiltration (gaussFiltration F c) where
  one_mem := monomial_mem_gaussFiltration (by simp [one_mem_graded])
  mul_mem s t f g hf hg α := by
    -- The coefficient at `α` is a sum of products of coefficients at `β`, `γ` with `β + γ = α`.
    rw [coeff_mul]
    refine sum_mem fun (β, γ) hβγ ↦ ?_
    obtain rfl : β + γ = α := by simpa using hβγ
    simpa [add_sub_add_comm] using mul_mem_graded (hf β) (hg γ)
  antitone s t hst f hf α := antitone (sub_le_sub_right hst _) (hf α)

end Filtration

/-! ### One root and one letter -/

section Root

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]
  (T : FrobeniusCycle N W R) {a a' : Fin k}

/-- A root `(a, a')` of `GL_k` and a letter `i`, the data at which a defect is measured. -/
structure FrobeniusCycle.RootAt (T : FrobeniusCycle N W R) (k : ℕ) where
  /-- The letter `i`. -/
  letter : ZMod N
  /-- The index `a`. -/
  fst : Fin k
  /-- The index `a'`. -/
  snd : Fin k
  /-- The two indices differ. -/
  ne : fst ≠ snd

namespace FrobeniusCycle.RootAt

variable {T} (D : T.RootAt k) {s : ZMod N} {z : Fin k × ZMod N}

/-- The variable `X_s`: index `a` at even and `a'` at odd letters `s`. -/
def varX (s : ZMod N) : Fin k × ZMod N := T.rootVar D.snd D.fst s

/-- The variable `Y_s`: index `a'` at even and `a` at odd letters `s`. -/
def varY (s : ZMod N) : Fin k × ZMod N := T.rootVar D.fst D.snd s

/-- The variables whose index is neither `a` nor `a'`. -/
def IsFixed (z : Fin k × ZMod N) : Prop := z.1 ≠ D.fst ∧ z.1 ≠ D.snd

/-- The permutation of the variables that swaps `X_s` and `Y_s` in each letter. -/
def swapVar (z : Fin k × ZMod N) : Fin k × ZMod N := (Equiv.swap D.fst D.snd z.1, z.2)

/-- The map of variables that sends `Y_i` to `X_i` and fixes the others. -/
def merge (z : Fin k × ZMod N) : Fin k × ZMod N :=
  if z = D.varY D.letter then D.varX D.letter else z

/-- The sign at `Y_s`: `-1` if `s` has the parity of `i = D.letter` and `1` otherwise. It is `0` at
the other variables. The parity of a letter is its mark `T.isEven` in the twisting data, which
alternates from `s` to `s + 1`. -/
def sign (z : Fin k × ZMod N) : ℤ :=
  if z = D.varY z.2 then if T.isEven z.2 = T.isEven D.letter then -1 else 1 else 0

/-- The number `q = P ^ N` of residue classes of `W`, as a constant whose casts `simp` keeps. -/
def card (_ : T.RootAt k) : ℕ := T.q

/-- The power `P_s = P ^ (s - i)`, with `s - i` read in `[0, N)`. -/
def frobPower (s : ZMod N) : ℕ := T.P ^ (s - D.letter).val

/-- The weights `q P_s` at `X_s` and `0` at the other variables, where `q = D.card` and
`P_s = D.frobPower s`. Under the hypotheses of `HasBoundedIncrements.weight_zeroOrder_mul_card_le`,
the weight of the exponent `α` bounds the degree in `t` of the auxiliary polynomial: the coefficient
`D.mergedCoeff α` after the substitution `D.mainSubst - D.crossSubst`, modulo `w ^ (l + 1)`. -/
def poleOrder (z : Fin k × ZMod N) : ℕ := if z = D.varX z.2 then D.card * D.frobPower z.2 else 0

/-- The weights `q = D.card` at `Y_i`, `P_s = D.frobPower s` at `Y_s` for `s ≠ i`, and `0` at the
other variables, where `i = D.letter`. Under the hypotheses of
`HasBoundedIncrements.weight_zeroOrder_mul_card_le`, the weight of the exponent `α` bounds from
below the order of vanishing of the auxiliary polynomial (see `poleOrder`) at the points
`t = ι_i(r)`, `r ∈ W`. -/
def zeroOrder (z : Fin k × ZMod N) : ℕ :=
  if z = D.varY z.2 then if z.2 = D.letter then D.card else D.frobPower z.2 else 0

/-- The sign of `Y_s` at both `X_s` and `Y_s` for `s ≠ i`, and `0` at the other variables. -/
def crossSign (z : Fin k × ZMod N) : R :=
  if z.2 = D.letter then 0 else D.sign z + D.sign (D.swapVar z)

lemma cast_card_pos [NeZero N] : (0 : ℝ) < D.card := by simpa [card] using one_pos.trans T.one_lt_q

@[simp] lemma varX_snd : (D.varX s).2 = s := rfl

@[simp] lemma varY_snd : (D.varY s).2 = s := rfl

@[simp] lemma varX_ne_varY (s t : ZMod N) : D.varX s ≠ D.varY t := by
  grind [varX, varY, rootVar, D.ne]

@[simp] lemma varY_ne_varX (s t : ZMod N) : D.varY s ≠ D.varX t := (D.varX_ne_varY t s).symm

@[simp] lemma varY_inj {t : ZMod N} : D.varY s = D.varY t ↔ s = t :=
  ⟨congrArg Prod.snd, congrArg D.varY⟩

@[simp] lemma swapVar_snd : (D.swapVar z).2 = z.2 := rfl

@[simp] lemma swapVar_varX : D.swapVar (D.varX s) = D.varY s := by
  grind [swapVar, varX, varY, rootVar]

@[simp] lemma swapVar_varY : D.swapVar (D.varY s) = D.varX s := by
  grind [swapVar, varX, varY, rootVar]

/-- Every variable is `Y_i`, `X_i`, some `Y_s` or `X_s` with `s ≠ i`, or lies off the root. -/
lemma var_cases (z : Fin k × ZMod N) : z = D.varY D.letter ∨ z = D.varX D.letter ∨
    (∃ s : ZMod N, s ≠ D.letter ∧ (z = D.varY s ∨ z = D.varX s)) ∨ D.IsFixed z := by
  have h_letter : z = D.varY z.2 ∨ z = D.varX z.2 ∨ D.IsFixed z := by
    grind [varX, varY, rootVar, IsFixed]
  grind

@[simp] lemma sign_varX : D.sign (D.varX s) = 0 := by simp [sign]

@[simp] lemma sign_varY_letter : D.sign (D.varY D.letter) = -1 := by simp [sign]

lemma sign_varY_eq_one_or_neg_one (s : ZMod N) :
    D.sign (D.varY s) = 1 ∨ D.sign (D.varY s) = -1 := by
  grind [sign, varY_snd]

@[simp] lemma frobPower_letter : D.frobPower D.letter = 1 := by simp [frobPower]

@[simp] lemma merge_varX : D.merge (D.varX s) = D.varX s := by simp [merge]

@[simp] lemma merge_varY :
    D.merge (D.varY s) = if s = D.letter then D.varX D.letter else D.varY s := by simp [merge]

@[simp] lemma poleOrder_varX : D.poleOrder (D.varX s) = D.card * D.frobPower s := by
  simp [poleOrder]

@[simp] lemma poleOrder_varY : D.poleOrder (D.varY s) = 0 := by simp [poleOrder]

@[simp] lemma zeroOrder_varX : D.zeroOrder (D.varX s) = 0 := by simp [zeroOrder]

end FrobeniusCycle.RootAt

end Root

namespace FrobeniusCycle.RootAt

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]

/-! ### The auxiliary polynomial -/

/-- The substitution `t ↦ t + x` in the coefficients. -/
noncomputable def _root_.GRHReadable.New.shiftCoeff (σ : Type*) (x : R) :
    MvPolynomial σ (MvPolynomial Unit R) →ₐ[R] MvPolynomial σ (MvPolynomial Unit R) :=
  mapAlgHom (((uniqueAlgEquiv R Unit).arrowCongr (uniqueAlgEquiv R Unit)).symm
    (Polynomial.taylorAlgHom x))

end FrobeniusCycle.RootAt

/-! ### Consequences -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.FrobeniusFactors
attribute [-instance] _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.IsRealFiltration end GRHReadable.New.IsRealFiltration
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The substitution by Frobenius powers of generic matrices; weight and defect

Fix a Frobenius cycle `T` (`New.FrobeniusCycle`; letters `s : ZMod N`, even or odd, `P` a power of
the prime `p`, `q = P ^ N`, `w ^ 2 = p`). The twists `T.embedding s g` are not algebraic in `g`, but
modulo `p` they are entrywise powers of one another. So we take one generic `k × k` matrix for each
letter (a copy) and let the copy `s - d`, `0 ≤ d ≤ ℓ`, act on the letter `s` through its entrywise
power `P ^ d`, or through the cofactor matrix of this power if `s` is odd; the last factor, `d = ℓ`,
acts on the deep variables only. The matrix of this substitution on forms is
`New.FrobeniusCycle.substitutionOperator` at the factors `New.FrobeniusCycle.frobGenericMatrix`.
Matrices act on vectors of coefficients, so they are the transposes of the matrices that are
substituted in the variables: the row index of an entry here is its column index there.

* `New.FrobeniusCycle.substitutionOperator_map_eq_conj`: conjugation of the factors by a block
  diagonal matrix.
* `New.FrobeniusCycle.copyWeight`: the weight of a monomial in the entries of all copies.
* `New.FrobeniusCycle.abs_defect_sub_copyWeight_le`: let `a' = a + 1`, `ℓ ≤ N` and
  `N n k (ℓ + 2) ≤ P ^ ℓ`, and take an entry in row `β` of the operator with `r = a'` at the factors
  `New.FrobeniusCycle.conjFrobGenericMatrix h` (the generic factors after a change of frame by `h`).
  If the coefficient of a monomial in it is not divisible by `w ^ c`, the weight of the monomial at
  the copy `i` is within `c* = 3 k c` of the defect of `β` at the letter `i + ℓ`.

A term of an entry of a product of matrices belongs to a path of indices. The weight of a step is a
difference of two scaled index weights (`New.FrobeniusCycle.scaledIndexWeight`) up to `1 / P ^ ℓ`,
so the weights telescope along a path and leave the scaled index weight of its last index, up to
`(ℓ + 2) / P ^ ℓ`. For an even letter this scaled index weight is `1 - 1 / q` times the defect
weight. For an odd letter the cofactor matrix changes its sign, which again gives this multiple of
the defect weight, and multiplies the loss by at most `k`. What remains, the defect divided by `q`,
has size at most `1`, as `2 n ≤ q`. `New.FrobeniusCycle.substitutionOperator_mem` carries this out
for all terms at once. An element has level `t` in a filtration `G` (`New.IsRealFiltration`) if it
lies in `G t`, and the levels of the entries are bounded from the levels of the factors. The main
filtrations used are `New.gaussFiltration (New.adicFiltration w) ω`: divisibility of coefficients by
powers of `w`, shifted by weights `ω` of the variables. They also absorb the error terms, which are
multiples of `p` (`New.FrobeniusCycle.conjFrobGenericMatrix_mem_gaussFiltration`). With `0` in place
of `w` the level bounds the weights of the monomials that occur.

Notions from other files:
* `New.FrobeniusCycle.deepIndicator`: the indicator of the deep variables `(b, s)`: it is `1` if `s`
  is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise.
* `New.FrobeniusCycle.defectWeight i a a'`: the weight of `(b, s)` is
  `± P ^ ((s - i) mod N) / (q - 1)` for `b = a, a'` (with the sign `+` at `a'` for even and at `a`
  for odd `s`, and `1` added to the positive weight at `s = i`), and `0` for other `b`. The defect
  of a monomial at the letter `i` is the sum of these weights over its variables.
* `New.exponentOf`: a family `β` of exponent vectors, one for each letter, as one exponent vector on
  the variables `(b, s)`.
* `New.levi W (New.twoBlock k r)`: the block diagonal matrices in `GL_k(W)` with blocks of sizes `r`
  and `k - r`.

## Notation

Here `h` is a matrix in `GL_k(W)`, not a form.
-/

noncomputable section

namespace New.FrobeniusCycle

open _root_.MvPolynomial _root_.Matrix _root_.Finsupp _root_.SetLike _root_.GRHReadable.New.IsRealFiltration _root_.Ideal.Quotient _root_.Fintype _root_.Function _root_.List _root_.GRHReadable.Nat _root_.Nat _root_.List.Nat

variable {N k : ℕ} {W O R : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [CommRing R] (T : FrobeniusCycle N W O)

/-! ### The substitution and the weights -/

/-- The integer vector `ρ = e_{a'} - e_a`: its entry at `a'` is `1`, at `a` it is `-1`, and the
other entries are `0` (for `a ≠ a'`). For `a' = a + 1` it is minus the simple root
`e_a - e_{a + 1}` of `GL_k`. -/
def _root_.GRHReadable.New.rootVector (a a' b : Fin k) : ℤ :=
  (if b = a' then 1 else 0) - if b = a then 1 else 0

/-! ### Levels of the entries in a filtration -/

/-! ### Degrees -/

end New.FrobeniusCycle

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.InvariantAverage
attribute [-instance] _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.adicFiltration
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# An average on polynomials in the entries of a matrix

Let `L` be a Levi subgroup of `GL_k`, `W` a local ring with large finite residue field, and
`ι : W → O` a ring map to a valuation domain of characteristic `0` in which the prime `p` is not a
unit. Let `ρ ∈ ℤ ^ k` weigh the indices, and call a monomial in the matrix entries *bad* if its row
weight exceeds a threshold. The file constructs an `O`-linear form `I` on polynomials in the matrix
entries (`New.Average.exists_isAverage`) that is invariant under conjugation by `L(W)`, vanishes
on bad monomials, and agrees modulo an ideal `J` with a power of `p` times evaluation at the matrix
`1` on every polynomial of small degree whose conjugates have no bad monomial modulo `J`
(`New.Average.IsAverage`, `New.Average.evalAtOne`).

* `New.Average.exists_isAdjointWeight`: the multinomial coefficients of the monomials of
  degree `< p ^ f` in `m` variables divide `p ^ (m f)` in `O`, and the quotients make the
  substitutions by a matrix and by its transpose adjoint.
* `New.Average.eq_top_of_schurMap_eq_leviMonomialValues`: the points of `L(W)` span the Schur
  algebra of `L` of degree `d`, which acts on `U = (O ^ k)^{⊗ d}`.
* `New.Average.dualOperator`: with the quotients above, a polynomial `ψ` gives an element `ψ♯`
  of the Schur algebra. For `d < p ^ f` its trace on `U` is the scaled value at `1` of the part of
  degree `d` of `ψ`, and conjugation of `ψ` becomes conjugation of `ψ♯`.
* `New.Average.averagePart`: in degree `d ≤ D` the form `I` is the trace of `ψ♯` on `U` minus its
  trace on the submodule `U₊` (`New.Average.largeWeightSubmodule`) generated by the basis tensors of
  large weight.

All `k ^ 2` entries are variables; a monomial with an entry outside the blocks has `ψ♯ = 0`.
The row weight of a monomial `α` is `∑ α (i, j) • ρ i`; the column weight has `ρ j` in place of
`ρ i`. The Schur algebra is built on the transpose of the matrix of variables, so the row indices
of a monomial are the column indices of `ψ♯`, and no transpose appears in the rule for conjugation.
Transposing the variables gives the same statements with column weights, since `L(W)` is closed
under transposition.

Notions from other files:
* `New.linSubst z`: for an `m × σ` matrix `z` over `R`, the `R`-algebra map from polynomials in
  variables indexed by `σ` to those indexed by `m` that sends `X b` to `∑ t, z t b • X t`.
* `New.levi W τ`: the Levi subgroup of a labelling `τ` of the indices, made of the matrices in
  `GL_k(W)` whose entry `(i, j)` vanishes whenever `τ i ≠ τ j`.
* `New.kroneckerPi A`: the Kronecker product of a family of matrices `A s`; its entry at `(β, α)`
  is `∏ s, A s (β s) (α s)`.
* `New.fockPairing`: the bilinear form on polynomials for which monomials are orthogonal and
  `⟨x ^ α, x ^ α⟩ = α!`.

The average serves the map `Av` of `New.UpperBound.ElementaryDivisors.AveragingMap`.

## Relation to the literature

Known result: the Schur algebra, and that group elements span it in degrees below the size of the
field. Here this is proved for Levi subgroups over local rings, in degrees `d` with `d + k` at most
the size of the residue field. Source: Green, Polynomial representations of GL_n, 1980; Benson–Doty,
Schur–Weyl duality over finite fields, 2009.
-/

namespace New.Average

open _root_.MvPolynomial _root_.Matrix _root_.IsLocalRing _root_.Finsupp _root_.Module _root_.Matrix.Module _root_.LinearMap _root_.Submodule _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype

/-! ### Multinomial coefficients and adjoint substitutions -/

/-- Let the prime `p` be a non-unit of the valuation domain `O`. A binomial coefficient with upper
index `< p ^ f` divides `p ^ f` in `O`. -/
lemma cast_choose_dvd_pow {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) {f n m : ℕ} (h_lt : n + m < p ^ f) :
    ((n + m).choose n : O) ∣ p ^ f := by
  -- The coefficient `c` is a unit times `p ^ v`, where `v ≤ f` is its `p`-adic valuation.
  set c : ℕ := (n + m).choose n
  have h_coprime : p.Coprime (ordCompl[p] c) :=
    coprime_ordCompl hp_prime (choose_ne_zero le_self_add)
  have h_unit : IsUnit ((ordCompl[p] c : ℕ) : O) :=
    notMem_maximalIdeal.1 (Ideal.IsPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp)
  have h_le : c.factorization p ≤ f :=
    calc c.factorization p ≤ log p (n + m) := factorization_choose_le_log
      _ ≤ log p (p ^ f) := log_mono_right h_lt.le
      _ = f := log_pow hp_prime.one_lt f
  rw [← ordProj_mul_ordCompl_eq_self c p, cast_mul, cast_pow, h_unit.mul_right_dvd]
  exact pow_dvd_pow (p : O) h_le

/-- Let the prime `p` be a non-unit of the valuation domain `O`. A multinomial coefficient over `s`
of total degree `< p ^ f` divides `p ^ (#s * f)` in `O`. -/
lemma cast_multinomial_dvd_pow {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) {κ : Type*} {f : ℕ} (s : Finset κ) (α : κ → ℕ)
    (h_lt : ∑ i ∈ s, α i < p ^ f) : (multinomial s α : O) ∣ p ^ (#s * f) := by
  -- The coefficient is a product of `#s` binomial coefficients.
  induction s using cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [multinomial_cons, cast_mul, card_cons, Nat.add_one_mul, pow_add, mul_comm]
    exact mul_dvd_mul (ih (by grind)) (cast_choose_dvd_pow hp_prime hp (by simpa using h_lt))

/-- Give the polynomials in the variables `σ` the bilinear form for which monomials are orthogonal
and `⟨x ^ α, x ^ α⟩ = η α`. The weights `η` are adjoint weights if, for every matrix `A`, the linear
substitutions of the variables (`linSubst`) by `A` and by `Aᵀ` are adjoint for this form. -/
def IsAdjointWeight {O σ : Type} [CommRing O] [Fintype σ] (η : (σ →₀ ℕ) → O) : Prop :=
  ∀ (A : Matrix σ σ O) (α β : σ →₀ ℕ),
    (linSubst A (monomial β 1)).coeff α * η α = η β * (linSubst Aᵀ (monomial α 1)).coeff β

/-- A linear substitution of the variables preserves the degree: the image of the monomial `δ` has
no monomial `γ` of another degree. -/
lemma coeff_linSubst_monomial_eq_zero {O σ : Type} [CommRing O] [Fintype σ] (B : Matrix σ σ O)
    {γ δ : σ →₀ ℕ} (h_ne : ∑ i : σ, γ i ≠ ∑ i : σ, δ i) :
    (linSubst B (monomial δ 1)).coeff γ = 0 := by
  classical exact (Monomials.isHomogeneous_linSubst B
    (⟨δ, by simp⟩ : Monomials σ (∑ i : σ, δ i))).coeff_eq_zero (by rwa [degree_eq_sum])

/-! ### Conjugation and averages -/

/-- Conjugation of the generic matrix: the `O`-algebra map that substitutes `ι(a⁻¹) * X * ι(a)` for
`X`, so `X (i, j) ↦ ∑ s t, ι (a⁻¹ i s) * ι (a t j) • X (s, t)`. It is written as the linear
substitution `New.linSubst` by the Kronecker product of `ι(a⁻¹)ᵀ` and `ι(a)`, whose entry at
`((s, t), (i, j))` is that coefficient. -/
noncomputable def conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (a : GL (Fin k) W) :
    MvPolynomial (Fin k × Fin k) O →ₐ[O] MvPolynomial (Fin k × Fin k) O :=
  linSubst (a⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val)

/-- The form `ψ ↦ c * ψ(1)`: evaluation at the identity matrix, times `c`. -/
noncomputable def evalAtOne {k : ℕ} {O : Type} [CommRing O] (c : O) :
    Dual O (MvPolynomial (Fin k × Fin k) O) :=
  c • (aeval (vec (1 : Matrix (Fin k) (Fin k) O))).toLinearMap

/-- The form `evalAtOne c` sends `ψ` to `c` times the value of `ψ` at the identity matrix. -/
lemma evalAtOne_apply {k : ℕ} {O : Type} [CommRing O] (c : O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    evalAtOne c ψ = c * eval (vec (1 : Matrix (Fin k) (Fin k) O)) ψ := by
  simp [evalAtOne]

/-- Let `ι : W → O` be a map of commutative rings and `a ∈ GL_k(W)`. The substitution
`conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` of the matrix of variables does not change
`evalAtOne c ψ = c * ψ(1)`, because conjugation fixes the identity matrix. -/
lemma evalAtOne_conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O) (c : O)
    (a : GL (Fin k) W) (ψ : MvPolynomial (Fin k × Fin k) O) :
    evalAtOne c (conjSubst ι a ψ) = evalAtOne c ψ := by
  have hev : (aeval (vec 1)).comp (conjSubst ι a) = aeval (vec (1 : Matrix (Fin k) (Fin k) O)) := by
    ext ⟨i, j⟩
    calc _ = ∑ s : Fin k, ι (a⁻¹.val i s) * ι (a.val s j) := by
          simp [conjSubst, linSubst, sum_prod_type, Matrix.one_apply]
      _ = ι ((a⁻¹ * a).val i j) := by simp only [Units.val_mul, Matrix.mul_apply, map_sum, map_mul]
      _ = _ := by simp [Matrix.one_apply, apply_ite ι, eq_comm]
  simpa [evalAtOne] using congrArg (c * ·) (AlgHom.congr_fun hev ψ)

/-- A product of integer powers of one element of a commutative group adds the exponents. -/
lemma prod_zpow_eq_zpow_sum {G κ : Type*} [CommGroup G] (x : G) (s : Finset κ) (e : κ → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ ∑ i ∈ s, e i := by
  induction s using Finset.cons_induction <;> simp [_root_.zpow_add, *]

/-- An `O`-linear form `l` on polynomials, applied entry by entry to a matrix `X`, commutes with
multiplication by constant matrices `A` and `B`. -/
lemma map_C_mul_mul_C {O σ : Type} [CommRing O] [Fintype σ] {ν : Type*} (A B : Matrix σ σ O)
    (X : Matrix σ σ (MvPolynomial ν O)) (l : Dual O (MvPolynomial ν O)) :
    (A.map C * X * B.map C).map l = A * X.map l * B := by
  ext i j
  simp [mul_comm (∑ _, _), C_mul', Matrix.mul_apply]

/-- A form of Nakayama's lemma: a submodule `V` of a finite module `M` over a local ring `W` is
everything if every linear map from `M ⧸ V` to the residue field is zero. -/
lemma eq_top_of_forall_linearMap_residueField_eq_zero {W : Type} [CommRing W] [IsLocalRing W]
    {M : Type*} [AddCommGroup M] [Module W M] [Module.Finite W M] {V : Submodule W M}
    (h_zero : ∀ l : (M ⧸ V) →ₗ[W] ResidueField W, l = 0) :
    V = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff, ← subsingleton_tensorProduct (R := W),
    ← subsingleton_dual_iff (ResidueField W),
    ← (liftBaseChangeEquiv (ResidueField W)).subsingleton_congr]
  exact subsingleton_of_forall_eq 0 h_zero

/-- Zariski density over local rings. Let the polynomial `g` over the local ring `W` be homogeneous
of degree `e` and take a unit value at some point `b₀`, and let `n + e ≤ Nat.card` of the residue
field of `W`. Let `γ` run over `Monomials σ n`, the exponent vectors of degree `n`, and let
`ι : W → O` be a ring map. Then the vectors `γ ↦ ι (b ^ γ)`, at the points `b` where `g (b)` is a
unit, span `Monomials σ n → O`: a submodule `V` that contains them is everything. -/
lemma eq_top_of_eval_monomial {W O σ : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (ι : W →+* O) [Fintype σ] [DecidableEq σ] (n : ℕ) {e : ℕ} {g : MvPolynomial σ W}
    (hg : g.IsHomogeneous e) (hW : n + e ≤ Nat.card (ResidueField W)) {b₀ : σ → W}
    (hb₀ : IsUnit (eval b₀ g)) {V : Submodule O (Monomials σ n → O)}
    (hV : ∀ b : σ → W, IsUnit (eval b g) →
      (fun γ : Monomials σ n ↦ ι (eval b (monomial γ.val 1))) ∈ V) : V = ⊤ := by
  -- Pull `V` back to a submodule `V'` over `W`; if `V'` is everything, then `V` contains a basis.
  let ιPi : (Monomials σ n → W) →ₛₗ[ι] Monomials σ n → O :=
    { toFun v := ι ∘ v, map_add' := by simp, map_smul' := by simp [_root_.funext_iff] }
  let V' : Submodule W (Monomials σ n → W) := V.comap ιPi
  suffices hV' : V' = ⊤ by
    refine (eq_top_iff_forall_basis_mem (Pi.basisFun O (Monomials σ n))).2 fun γ ↦ ?_
    simpa [Pi.single, Function.comp_update, ιPi, V'] using hV'.ge (mem_top (x := Pi.single γ 1))
  -- By Nakayama's lemma it suffices that every linear map `l` from the quotient to the residue
  -- field is zero. Its values are the coefficients of a form `F` of degree `n`.
  refine eq_top_of_forall_linearMap_residueField_eq_zero fun l ↦ ?_
  let F : MvPolynomial σ (ResidueField W) :=
    ∑ γ : Monomials σ n, monomial γ.val (l (V'.mkQ (Pi.single γ 1)))
  suffices hF_zero : F = 0 by
    ext γ
    simpa [F, coeff_sum] using congrArg (·.coeff γ.val) hF_zero
  have hF_hom : F.IsHomogeneous n := .sum _ _ _ fun γ _ ↦ isHomogeneous_monomial _ γ.degree_eq
  have hg_ne : g.map (residue W) ≠ 0 := fun h ↦ by simpa [h, map_eval] using hb₀.map (residue W)
  -- Where `g` is a unit the vector of values of the monomials lies in `V'`, so `F` vanishes there.
  have h_eval (z : σ → ResidueField W) : eval z (F * g.map (residue W)) = 0 := by
    obtain ⟨b, rfl⟩ : ∃ b : σ → W, residue W ∘ b = z := residue_surjective.comp_left z
    let v : Monomials σ n → W := fun γ ↦ eval b (monomial γ.val 1)
    have h_value : eval (residue W ∘ b) F = l (V'.mkQ v) := calc
      eval (residue W ∘ b) F = ∑ γ : Monomials σ n, v γ • l (V'.mkQ (Pi.single γ 1)) := by
        simp [F, v, mul_comm, Algebra.smul_def, eval_monomial]
      _ = l (V'.mkQ v) := by simp_rw [← map_smul, ← map_sum, ← pi_eq_sum_univ' v]
    rw [map_mul, h_value, ← map_eval]
    by_cases hb : IsUnit (eval b g)
    · simp [(Quotient.mk_eq_zero V').2 (show v ∈ V' from hV b hb)]
    · simp [(residue_eq_zero_iff _).2 hb]
  -- A form of degree `n + e` that vanishes on a field with at least `n + e` elements is zero.
  refine (mul_eq_zero_iff_right hg_ne).1 ?_
  exact (hF_hom.mul (hg.map _)).eq_zero_of_forall_eval_eq_zero_of_le_card h_eval
    ((Nat.cast_le.2 hW).trans (Cardinal.natCast_toNat_le _))

section SchurAlgebra

/-- The generic block matrix of the labelling `τ` of the indices, transposed: the entry at `(i, j)`
is the variable `X (j, i)` if `τ i = τ j` and `0` otherwise. This is the index order of
`Matrix.vec`. -/
noncomputable def leviGeneric {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) O) :=
  of fun i j : Fin k ↦ C (if τ i = τ j then 1 else 0) * X (j, i)

/-- The `d`-th tensor power of the generic block matrix `leviGeneric O τ`. -/
noncomputable def leviTensor {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) (d : ℕ) :
    Matrix (Fin d → Fin k) (Fin d → Fin k) (MvPolynomial (Fin k × Fin k) O) :=
  kroneckerPi fun _ : Fin d ↦ leviGeneric O τ

/-- The map onto the Schur algebra of degree `d`: a linear form, given by its values on the
monomials of degree `d`, is applied to the entries of `leviTensor O τ d`. -/
noncomputable def schurMap {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) (d : ℕ) :
    (Monomials (Fin k × Fin k) d → O) →ₗ[O] Matrix (Fin d → Fin k) (Fin d → Fin k) O :=
  (Pi.basisFun O (Monomials (Fin k × Fin k) d)).constr O fun γ : Monomials (Fin k × Fin k) d ↦
    (leviTensor O τ d).map (·.coeff γ.val)

/-- The coefficients of degree `d` of a polynomial, scaled by `η`: `ψ ↦ (γ ↦ coeff γ ψ * η γ)`. -/
noncomputable def scaledCoeff {k : ℕ} {O : Type} [CommRing O] (η : (Fin k × Fin k →₀ ℕ) → O)
    (d : ℕ) :
    MvPolynomial (Fin k × Fin k) O →ₗ[O] Monomials (Fin k × Fin k) d → O :=
  pi fun γ : Monomials (Fin k × Fin k) d ↦ (lcoeff O γ.val).smulRight (η γ.val)

/-- Polynomials as operators: the element `ψ♯` of the Schur algebra of degree `d` dual to the
polynomial `ψ`, a matrix that acts on `(O ^ k)^{⊗ d}`. For multi-indices `i, j : Fin d → Fin k` its
entry at `(i, j)` is `η α` times the coefficient in `ψ` of the monomial `α = ∏ l, X (j l, i l)` if
`τ (i l) = τ (j l)` for all `l`, and `0` otherwise. Only the part of degree `d` of `ψ` matters. -/
noncomputable def dualOperator {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    (η : (Fin k × Fin k →₀ ℕ) → O) (d : ℕ) :
    MvPolynomial (Fin k × Fin k) O →ₗ[O] Matrix (Fin d → Fin k) (Fin d → Fin k) O :=
  schurMap O τ d ∘ₗ scaledCoeff η d

/-- The map that sends `c` to the image of the basis tensor with indices `j` under the element
`schurMap O τ d c` of the Schur algebra. -/
noncomputable def tensorOrbit {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (j : Fin d → Fin k) : (Monomials (Fin k × Fin k) d → O) →ₗ[O] (Fin d → Fin k) → O :=
  toLin'.toLinearMap.flip (Pi.single j 1) ∘ₗ schurMap O τ d

/-- The submodule `U₊` of the `d`-th tensor power of `O ^ k` that is generated under the Schur
algebra by the basis tensors `j` whose weight `∑ l, ρ (j l)` exceeds `t`. -/
noncomputable def largeWeightSubmodule {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ)
    (ρ : Fin k → ℤ) (t : ℤ) (d : ℕ) : Submodule O ((Fin d → Fin k) → O) :=
  ⨆ j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)}, range (tensorOrbit O τ j.val)

/-- `largeWeightSubmodule` is a finite sum of images of finite modules. -/
instance finite_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) :
    Module.Finite O (largeWeightSubmodule O τ ρ t d) :=
  inferInstanceAs (Module.Finite O (⨆ j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)},
    range (tensorOrbit O τ j.val) : Submodule O ((Fin d → Fin k) → O)))

lemma tensorOrbit_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (j : Fin d → Fin k) (c : Monomials (Fin k × Fin k) d → O) :
    tensorOrbit O τ j c = schurMap O τ d c *ᵥ Pi.single j 1 := rfl

/-- An element `schurMap O τ d c` of the Schur algebra maps a basis tensor `j` of weight
`∑ l, ρ (j l) > t` into `largeWeightSubmodule O τ ρ t d`, which such images generate. -/
lemma schurMap_mulVec_single_mem_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O]
    (τ : Fin k → ℕ) {d : ℕ} {ρ : Fin k → ℤ} {t : ℤ} {j : Fin d → Fin k}
    (hj : t < ∑ l : Fin d, ρ (j l)) (c : Monomials (Fin k × Fin k) d → O) :
    schurMap O τ d c *ᵥ Pi.single j 1 ∈ largeWeightSubmodule O τ ρ t d :=
  mem_iSup_of_mem ⟨j, hj⟩ ⟨c, rfl⟩

/-- The entry `(i, j)` of `leviTensor O τ d`, the `d`-th tensor power of the generic block matrix,
is the monomial `∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`, and zero otherwise. -/
lemma leviTensor_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (i j : Fin d → Fin k) :
    leviTensor O τ d i j = monomial (∑ l : Fin d, single (j l, i l) 1)
      (∏ l : Fin d, if τ (i l) = τ (j l) then 1 else 0) := by
  simp only [leviTensor, leviGeneric, kroneckerPi, of_apply, C_mul_X_eq_monomial, monomial_sum_prod]

lemma scaledCoeff_apply {k : ℕ} {O : Type} [CommRing O] {d : ℕ} (η : (Fin k × Fin k →₀ ℕ) → O)
    (ψ : MvPolynomial (Fin k × Fin k) O) (γ : Monomials (Fin k × Fin k) d) :
    scaledCoeff η d ψ γ = ψ.coeff γ.val * η γ.val := rfl

lemma dualOperator_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    dualOperator τ η d ψ = schurMap O τ d (scaledCoeff η d ψ) := rfl

/-- If `α` has a nonzero coefficient in the entry `(i, j)` of the tensor power `leviTensor O τ d` of
the generic block matrix, then the weight of `α` under `w` is `∑ l, w (j l, i l)`. -/
lemma weight_eq_of_coeff_leviTensor_ne_zero {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {d : ℕ} (i j : Fin d → Fin k) (α : Fin k × Fin k →₀ ℕ) (w : Fin k × Fin k → ℤ)
    (h_coeff : (leviTensor O τ d i j).coeff α ≠ 0) :
    weight w α = ∑ l : Fin d, w (j l, i l) := by
  obtain rfl : ∑ l : Fin d, single (j l, i l) 1 = α := by simp_all [leviTensor_apply]
  simp [weight]

lemma isHomogeneous_leviTensor {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (i j : Fin d → Fin k) : (leviTensor O τ d i j).IsHomogeneous d := by
  simpa [leviTensor_apply] using isHomogeneous_monomial _ (by simp)

/-- Let `T = leviTensor O τ d` be the `d`-th tensor power of the generic block matrix of `τ`, a
matrix of polynomials. The linear map `schurMap O τ d` sends the basis vector at a monomial `γ` of
degree `d` to the matrix of the coefficients of `γ` in the entries of `T`. It sends the vector of
values of a linear form `l` on these monomials to `T` with `l` applied to each entry. -/
lemma schurMap_apply_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (l : Dual O (MvPolynomial (Fin k × Fin k) O)) :
    schurMap O τ d (fun γ : Monomials (Fin k × Fin k) d ↦ l (monomial γ.val 1)) =
      (leviTensor O τ d).map l := by
  ext i j
  have h_sum : ∑ γ : Monomials (Fin k × Fin k) d,
      (leviTensor O τ d i j).coeff γ.val • monomial γ.val 1 = leviTensor O τ d i j :=
    sum_monomials_eq_of_isHomogeneous (isHomogeneous_leviTensor τ i j)
  rw [Matrix.map_apply, ← h_sum]
  simp [Matrix.sum_apply, schurMap, mul_comm]

/-- Evaluation at `ι ∘ b` goes, in the Schur algebra, to the `d`-th tensor power of the generic
block matrix `leviGeneric W τ` evaluated at `b` and mapped to `O` by `ι`. -/
lemma schurMap_aeval {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O)
    {d : ℕ} (b : Fin k × Fin k → W) :
    schurMap O τ d (fun γ : Monomials (Fin k × Fin k) d ↦ aeval (ι ∘ b) (monomial γ.val (1 : O))) =
      kroneckerPi fun _ : Fin d ↦ ((leviGeneric W τ).map (eval b)).map ι := by
  refine (schurMap_apply_monomial τ (aeval (ι ∘ b)).toLinearMap).trans ?_
  ext i j
  simp [leviTensor, leviGeneric, kroneckerPi, apply_ite ι, apply_ite (eval _)]

/-- The element `dualOperator τ η d (monomial α 1)` of the Schur algebra dual to the monomial `α`
has as entries the coefficients of `α` in the entries of the tensor power `leviTensor O τ d` of the
generic block matrix, times `η α`. -/
lemma dualOperator_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    dualOperator τ η d (monomial α 1) = (leviTensor O τ d).map (η α • lcoeff O α) := by
  rw [← schurMap_apply_monomial, dualOperator_apply]
  exact congrArg _ (funext fun γ ↦ by simp +contextual [scaledCoeff_apply, eq_comm])

/-- The operator `dualOperator τ η d (monomial α 1)` dual to the monomial `α` kills the basis tensor
`Pi.single j 1` unless the weight `∑ l, ρ (j l)` of `j` equals the weight of `α`. Here the weight of
`α` is `weight (fun v ↦ ρ v.1) α`. -/
lemma dualOperator_monomial_mulVec_single_eq_zero {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {d : ℕ} (η : (Fin k × Fin k →₀ ℕ) → O) (ρ : Fin k → ℤ) {α : Fin k × Fin k →₀ ℕ}
    {j : Fin d → Fin k} (h_ne : weight (fun v : Fin k × Fin k ↦ ρ v.1) α ≠ ∑ l : Fin d, ρ (j l)) :
    dualOperator τ η d (monomial α 1) *ᵥ Pi.single j 1 = 0 := by
  have h_zero (i : Fin d → Fin k) : (leviTensor O τ d i j).coeff α = 0 :=
    by_contra fun h ↦ h_ne (weight_eq_of_coeff_leviTensor_ne_zero τ i j α _ h)
  ext i
  simp [dualOperator_monomial, mulVec_single, h_zero]

/-- The trace of the `d`-th tensor power of the generic block matrix is the `d`-th power of the sum
of the diagonal variables, written here as the linear form with coefficients the matrix `1`. -/
lemma trace_leviTensor {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ} :
    (leviTensor O τ d).trace =
      (∑ v : Fin k × Fin k, vec (1 : Matrix (Fin k) (Fin k) O) v • X v) ^ d := by
  simp [leviTensor, leviGeneric, kroneckerPi, sum_pow', Matrix.trace, Matrix.one_apply,
    sum_prod_type]

/-- The matrix `dualOperator τ η d (monomial α 1)`, indexed by multi-indices `i, j : Fin d → Fin k`,
has the entry `η α` where `α` is the monomial `∏ l, X (j l, i l)` and `τ (i l) = τ (j l)` for all
`l`, and `0` elsewhere. If `α` has degree `d`, its trace is the multinomial coefficient of `α` times
`η α` times the value of the monomial at the matrix `1`. Otherwise it is zero. -/
lemma trace_dualOperator_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    (dualOperator τ η d (monomial α 1)).trace =
      if degree α = d then evalAtOne (α.multinomial * η α) (monomial α 1) else 0 := by
  have h_trace : (dualOperator τ η d (monomial α 1)).trace =
      η α * (leviTensor O τ d).trace.coeff α := by
    simp [dualOperator_monomial, Matrix.trace, Finset.mul_sum, MvPolynomial.coeff_sum]
  have h_coeff : (leviTensor O τ d).trace.coeff α = if degree α = d then
      α.multinomial * eval (vec (1 : Matrix (Fin k) (Fin k) O)) (monomial α 1) else 0 := by
    -- This is the multinomial theorem.
    rw [trace_leviTensor, coeff_linearCombination_X_pow_of_fintype]
    simp [eval_monomial, degree_apply, Finsupp.sum]
  rw [h_trace, h_coeff, mul_ite, mul_zero, evalAtOne_apply, mul_left_comm, mul_assoc]

/-- The determinant of the generic block matrix is homogeneous of degree `k`. -/
lemma isHomogeneous_det_leviGeneric {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) :
    (leviGeneric O τ).det.IsHomogeneous k := by
  rw [det_apply']
  refine .sum _ _ _ fun π _ ↦ .C_mul ?_ _
  simpa using IsHomogeneous.prod univ (fun i : Fin k ↦ leviGeneric O τ (π i) i) 1
    fun i _ ↦ isHomogeneous_C_mul_X _ (i, π i)

end SchurAlgebra

section Trace

/-- An endomorphism of a finite free module with values in `J` times the module has its trace in
the ideal `J`. -/
lemma trace_mem_of_forall_mem_smul_top {O : Type} [CommRing O] {M : Type*} [AddCommGroup M]
    [Module O M] [Free O M] [Module.Finite O M] {J : Ideal O} {f : End O M}
    (hf : ∀ v : M, f v ∈ J • (⊤ : Submodule O M)) : trace O M f ∈ J := by
  have h_dual (l : Dual O M) : J • (⊤ : Submodule O M) ≤ Submodule.comap l J :=
    smul_le.2 fun c hc v _ ↦ by simpa using J.mul_mem_right (l v) hc
  let b := Free.chooseBasis O M
  rw [trace_eq_matrix_trace O b]
  exact J.sum_mem fun i _ ↦ by simpa [toMatrix_apply] using h_dual (b.coord i) (hf (b i))

/-- If the row weight `∑ α (r, s) • ρ r` of the monomial `α` exceeds `t`, then the operator
`dualOperator τ η d (monomial α 1)` dual to `α` maps the whole `d`-th tensor power of `O ^ k` into
`largeWeightSubmodule O τ ρ t d`. -/
lemma range_dualOperator_monomial_le {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) {α : Fin k × Fin k →₀ ℕ}
    (hα : t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α) :
    (dualOperator τ η d (monomial α 1)).toLin'.range ≤ largeWeightSubmodule O τ ρ t d := by
  rw [range_toLin', span_le]
  rintro _ ⟨j, rfl⟩
  rw [← mulVec_single_one]
  by_cases hj : t < ∑ l : Fin d, ρ (j l)
  · exact schurMap_mulVec_single_mem_largeWeightSubmodule τ hj _
  · rw [dualOperator_monomial_mulVec_single_eq_zero τ η ρ ((not_lt.1 hj).trans_lt hα).ne']
    exact zero_mem _

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `U = (O ^ k)^{⊗ d}` whose entry at `(i, j)` is
`η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`,
and `0` otherwise. Let `U₊ = largeWeightSubmodule O τ ρ t d ⊆ U` be generated under the Schur
algebra by the basis tensors `j` of weight `∑ l, ρ (j l) > t`. If the coefficients in `ψ` of the
monomials `α` of row weight `∑ α (r, s) • ρ r > t` lie in the ideal `J`, then `ψ♯` maps every basis
tensor of weight `> t` into `J U₊`. -/
lemma dualOperator_mulVec_single_mem_smul {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) {J : Ideal O}
    {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ α : Fin k × Fin k →₀ ℕ, t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → ψ.coeff α ∈ J)
    {j : Fin d → Fin k} (hj : t < ∑ l : Fin d, ρ (j l)) :
    dualOperator τ η d ψ *ᵥ Pi.single j 1 ∈ J • largeWeightSubmodule O τ ρ t d := by
  have h_expand : dualOperator τ η d ψ *ᵥ Pi.single j 1 =
      ∑ α ∈ ψ.support, ψ.coeff α • dualOperator τ η d (monomial α 1) *ᵥ Pi.single j 1 := by
    conv_lhs => rw [ψ.as_sum, map_sum, sum_mulVec]
    simp only [← smul_mulVec, ← map_smul, smul_eq_mul, mul_one]
  rw [h_expand]
  refine sum_mem fun α _ ↦ ?_
  by_cases hα : t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α
  · exact smul_mem_smul (hψ α hα) (schurMap_mulVec_single_mem_largeWeightSubmodule τ hj _)
  · rw [dualOperator_monomial_mulVec_single_eq_zero τ η ρ ((not_lt.1 hα).trans_lt hj).ne, smul_zero]
    exact zero_mem _

/-- Let `O` be a valuation domain. The submodule `largeWeightSubmodule O τ ρ t d` of the `d`-th
tensor power of `O ^ k`, generated under the Schur algebra by the basis tensors `j` of weight
`∑ l, ρ (j l) > t`, is finitely generated and torsion-free, hence free. -/
lemma free_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    [IsDomain O] [ValuationRing O] (ρ : Fin k → ℤ) (t : ℤ) :
    Free O (largeWeightSubmodule O τ ρ t d) :=
  have : Flat O (largeWeightSubmodule O τ ρ t d) :=
    Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  free_of_flat_of_isLocalRing

end Trace

/-- The matrix `dualOperator τ η d ψ` on `(O ^ k)^{⊗ d}` has at `(i, j)` the entry `η α` times the
coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`, and `0` otherwise.
If `c = multinomial α * η α` for all monomials `α` of degree at most `D` and `ψ` has degree at most
`D`, then the traces of these matrices for `d ≤ D` add up to `evalAtOne c ψ`, which is `c` times the
value of `ψ` at the matrix `1`. -/
lemma sum_trace_dualOperator {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {η : (Fin k × Fin k →₀ ℕ) → O} {c : O} {D : ℕ}
    (hc : ∀ α : Fin k × Fin k →₀ ℕ, degree α ≤ D → c = α.multinomial * η α)
    {ψ : MvPolynomial (Fin k × Fin k) O} (h_deg : ψ.totalDegree ≤ D) :
    ∑ d : Fin (D + 1), (dualOperator τ η d ψ).trace = evalAtOne c ψ := by
  have h_monomial (α : Fin k × Fin k →₀ ℕ) (hα : degree α ≤ D) : ∑ d : Fin (D + 1),
      (dualOperator τ η d (monomial α 1)).trace = evalAtOne c (monomial α 1) := by
    rw [Fin.sum_univ_eq_sum_range fun d ↦ (dualOperator τ η d (monomial α 1)).trace]
    simp [trace_dualOperator_monomial, hc α hα, hα]
  have h_expand : ψ = ∑ α ∈ ψ.support, ψ.coeff α • monomial α 1 := by simp [smul_monomial]
  rw [h_expand]
  simp only [map_sum, map_smul, trace_sum, trace_smul, sum_comm (s := univ), ← Finset.smul_sum]
  exact sum_congr rfl fun α hα ↦ by rw [h_monomial α ((le_totalDegree hα).trans h_deg)]

end New.Average
end GRHReadable
end


