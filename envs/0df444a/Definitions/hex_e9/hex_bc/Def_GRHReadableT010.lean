-- Prove2me | Definitions.hex_e9.hex_bc.Def_GRHReadableT010
-- name    : GRHReadableT010
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:16:57.477644+00:00
-- url     : https://prove2.me/theorems/e9bc825d-7831-55cd-9791-0c04a2bd394d
-- title:
--   Definitions bundle GRHReadableT010 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 197 declarations of that development: 54 definitions, 5 inductive types or structures, 6 instances and 132 theorems. The definitions and types are `GRHReadable.New.Average.IsAverage`, `GRHReadable.New.Average.averagePart`, `GRHReadable.New.Average.largeWeightRep`, `GRHReadable.New.Average.largeWeightTrace`, `GRHReadable.New.Average.leviMonomialValues`, `GRHReadable.New.FrobeniusCycle.RootAt.HasBoundedIncrements`, `GRHReadable.New.FrobeniusCycle.RootAt.crossSubst`, `GRHReadable.New.FrobeniusCycle.RootAt.mainSubst`, `GRHReadable.New.FrobeniusCycle.RootAt.mergedCoeff`, `GRHReadable.New.FrobeniusCycle.RootAt.moveSign`, `GRHReadable.New.FrobeniusCycle.RootAt.slope`, `GRHReadable.New.FrobeniusCycle.RootAt.swapTransvection`, `GRHReadable.New.FrobeniusCycle.deepForms`, `GRHReadable.New.FrobeniusCycle.deepOrder`, `GRHReadable.New.FrobeniusCycle.defectConditions`, `GRHReadable.New.FrobeniusCycle.divisorConstant`, `GRHReadable.New.FrobeniusCycle.entryCoeff`, `GRHReadable.New.FrobeniusCycle.entryCol`, `GRHReadable.New.FrobeniusCycle.entryFormValue`, `GRHReadable.New.FrobeniusCycle.entryRow`, `GRHReadable.New.FrobeniusCycle.frobGenericMatrix`, `GRHReadable.New.FrobeniusCycle.frobeniusError`, `GRHReadable.New.FrobeniusCycle.iteratedGaussFiltration`, `GRHReadable.New.FrobeniusCycle.letterConj`, `GRHReadable.New.FrobeniusCycle.lowPowerForms`, `GRHReadable.New.FrobeniusCycle.parityCofactor`, `GRHReadable.New.FrobeniusCycle.specializeShallow`, `GRHReadable.New.FrobeniusCycle.substitutionLetterMatrix`, `GRHReadable.New.FrobeniusCycle.translatesIn`, `GRHReadable.New.Parameters`, `GRHReadable.New.Parameters.q₁`, `GRHReadable.New.Parameters.q₂`, `GRHReadable.New.QuadField.embOfPrimitiveRoot`, `GRHReadable.New.QuadField.embOfSqrt`, `GRHReadable.New.Variety.Comparison.HasUniversalPoints`, `GRHReadable.New.Variety.Comparison.IsUnivPoint`, `GRHReadable.New.Variety.Comparison.restrict`, `GRHReadable.New.Variety.CrysTest`, `GRHReadable.New.Variety.HasFlatValues`, `GRHReadable.New.Variety.IsCompleteTorsionFree` and 19 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Etale.RelativeChains`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.GLn.SchurModule.Basic`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Algebra.MultivariatePolynomials`, `Lib.General.Algebra.SeriesCongruences`, `Lib.General.Groups.BesselGroups`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.HaarNormalisation`, `Lib.General.NumberTheory.EmbeddingsAndDifferent`, `Lib.General.NumberTheory.ImaginaryQuadraticField`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.Shimura.ComplexTheta.AppellHumbertData`, `New.Reduction.Data.FieldsAndPlaces`, `New.UpperBound.ElementaryDivisors.Depth`, `New.UpperBound.ElementaryDivisors.FrobeniusFactors`, `New.UpperBound.ElementaryDivisors.InvariantAverage`, `New.UpperBound.ElementaryDivisors.RootLemma`, `New.UpperBound.ElementaryDivisors.TwistingData`.
--
--   **Imports.** It imports the bundles `GRHReadableT000`, `GRHReadableT001`, `GRHReadableT002` and `GRHReadableT003` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT017`, `GRHReadableT018`, `GRHReadableT019`, `GRHReadableT020` and `GRHReadableT021`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000
import Definitions.hex_df.hex_e9.Def_GRHReadableT001
import Definitions.hex_bb.hex_fc.Def_GRHReadableT002
import Definitions.hex_7a.hex_e0.Def_GRHReadableT003

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.toAdele_half_add_half _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.New.volume_Ô _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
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

export PlaceEmbedding (Φ mk_Φ)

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

namespace New

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.WithZero _root_.WithZeroTopology _root_.IsTopologicalAddGroup _root_.Valued _root_.Valued.integer _root_.RestrictedProduct _root_.GRHReadable.Nat _root_.Nat _root_.Set _root_.NumberField.Set _root_.Fact _root_.IsRightUniformAddGroup _root_.IsIntegralClosure _root_.IsLocalRing

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E)

/-! ### The completions at finite places -/

/-! ### The topology of the finite adeles -/

/-- Let `c ≠ 0` be a natural number. Every finite adele `y₀` of a number field `E` has a
neighbourhood `U` such that `(x - x') / c` is integral for any two elements `x`, `x'` of `E` whose
images lie in `U`. -/
lemma exists_mem_nhds_isIntegral_sub_div {E : Type*} [Field E] [NumberField E] (y₀ : 𝔸f E) {c : ℕ}
    (hc : c ≠ 0) :
    ∃ U ∈ nhds y₀, ∀ x x' : E, algebraMap E (𝔸f E) x ∈ U → algebraMap E (𝔸f E) x' ∈ U →
      IsIntegral ℤ ((x - x') / c) := by
  -- Take for `U` the adeles `y₀ + c z` with `z` integral.
  let U : Set (𝔸f E) := {y | ∃ z ∈ Ô E, y - y₀ = c * z}
  have h_zero : {y : 𝔸f E | ∃ z ∈ Ô E, y = c * z} ∈ nhds 0 :=
    mem_nhds_zero_finAdele_iff.mpr ⟨c, hc, fun z hz ↦ ⟨z, hz, rfl⟩⟩
  have hU : U ∈ nhds y₀ := (continuous_sub_right y₀).tendsto' y₀ 0 (sub_self y₀) h_zero
  refine ⟨U, hU, fun x x' ⟨z, hz, hx⟩ ⟨z', hz', hx'⟩ ↦ algebraMap_mem_Ô.mp ?_⟩
  have h_diff : algebraMap E (𝔸f E) (x - x') = c * (z - z') := by simp [mul_sub, ← hx, ← hx']
  have h_mul : (c : 𝔸f E) * algebraMap E (𝔸f E) ((x - x') / c) = c * (z - z') := by
    rw [← h_diff, ← map_natCast (algebraMap E (𝔸f E)), ← map_mul, mul_div_cancel₀ _ (mod_cast hc)]
  rw [(isUnit_natCast_finAdele hc).mul_left_cancel h_mul]
  exact sub_mem hz hz'

/-! ### Density of `𝓞 E` and `E`, and complex conjugation -/

end New

/-!
## Idempotents of sets of places and units of the integral adeles

* `New.idem`: the idempotent of a set of places; `New.isUnit_Ô`: a unit of the integral adeles is
  an element with valuation `1` at every place.
* For a CM field, complex conjugation `star` acts on places and on adeles (through `New.conjLoc`).
  It carries the valuation at a place to that at the conjugate place, keeps the order of the residue
  field and permutes the idempotents (`New.v_star_apply`, `New.q_star`, `New.star_idem`).
-/

section AdeleIdempotent

open _root_.NumberField _root_.RestrictedProduct _root_.Valued _root_.StarSubsemiring _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

namespace New

variable {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x y : 𝔸f E) (w : FinPlace E)

/-! ### Components of finite adeles -/

/-! ### Idempotents, reduction and units -/

variable {S x w}

variable [IsCMField E] (x : 𝔸f E) (w : FinPlace E)

/-! ### Complex conjugation -/

attribute [local simp] _root_.GRHReadable.New.idem_apply
/-- If `w` is the conjugate of the place `u`, complex conjugation carries the adele supported at
`u` with component `x` to the adele supported at `w` with component the conjugate of `x`. -/
lemma star_singleAdele {u w : FinPlace E} (huw : star u = w) (x : LocField u) :
    star (singleAdele u x) = singleAdele w (conjLoc huw x) := by
  -- Write `u` as `star w` and compare components.
  obtain rfl : star w = u := by rw [← huw, star_star]
  ext v
  obtain rfl | hv := eq_or_ne v w
  · simp
  · simp [hv, star_injective.ne hv]

end New

end AdeleIdempotent

/-!
## Functoriality under embeddings of number fields

* `New.FinPlace.comap_surjective`: every place has a place above it.

Identities between adelic maps are checked on the field, which is dense
(`New.denseRange_algebraMap_finAdele`).
-/

section AdeleMap

open _root_.NumberField

namespace New

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [Field M]
  [NumberField M] (g : L →+* M) (f : K →+* L)

variable [NumberField L]

variable [IsCMField K] [IsCMField L]

/-- Complex conjugation of the finite adeles of a CM field is the map induced by complex conjugation
of the field. -/
lemma star_eq_adeleMap (x : 𝔸f K) : star x = adeleMap (starRingEnd K) x := rfl

end New

end AdeleMap

/-!
## Base change of finite adeles and Galois descent

Base change of finite adeles along an extension `L / K` of number fields.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

/-- For distinct indices i, j and a in R, the element 1 + aE_{ij} of GL_n(R), with inverse
1 − aE_{ij}. -/
@[simps]
def transvectionGL {i j : n} (h : i ≠ j) (a : R) : GL n R where
  val := transvection i j a
  inv := transvection i j (-a)
  val_inv := by simp [transvection_mul_transvection_same, h]
  inv_val := by simp [transvection_mul_transvection_same, h]

/-! ### Integral matrices and congruence subgroups -/

end Matrices

/-! ### Unitary groups -/

/-! ### Topology of unitary groups -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- A complex embedding `φ` is the chosen embedding `Φ` of its place or the conjugate of it. -/
lemma Φ_mk_eq_or_star_eq {E : Type*} [Field E] [PlaceEmbedding E] (φ : E →+* ℂ) :
    Φ (InfinitePlace.mk φ) = φ ∨ star (Φ (InfinitePlace.mk φ)) = φ :=
  mk_eq_iff.mp (mk_Φ _)

/-! ### Rational points, fundamental domains and lattices -/

/-! ### From a fundamental domain to a lattice -/

/-! ### The rational points of the adeles and finiteness in compact sets -/

end New

end RationalLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

/-- For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives g of G/K
(zero if infinitely many terms are nonzero). Let f be right K-invariant and supported on finitely
many cosets gK. On a vector fixed by K the value does not depend on the representatives
(`New.heckeFun_eq_sum`), and it is the action of f for the measure with vol K = 1. -/
def heckeFun (f : G → A) : Module.End A W := ∑ᶠ q : G ⧸ K, f q.out • π q.out

variable {π Γ K H} {Δ : Type*} [Group Δ]

/-- If `r` is a system of representatives of the double cosets `e(Δ) \ G / K`, every `g` is
`e γ * r c * k` with `γ ∈ Δ`, `c` a double coset and `k ∈ K`. -/
lemma exists_eq_map_mul_rep_mul (e : Δ →* G) (K : Subgroup G)
    {r : DoubleCoset.Quotient (e.range : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (e.range : Set G) (K : Set G),
      DoubleCoset.mk e.range K (r c) = c) (g : G) :
    ∃ (c : DoubleCoset.Quotient (e.range : Set G) (K : Set G)) (γ : Δ), ∃ k : K,
      g = e γ * r c * k := by
  -- `g` and the representative of its class lie in the same double coset
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, hg⟩ := (DoubleCoset.eq _ _ _ _).1 (hr ⟦g⟧)
  exact ⟨⟦g⟧, γ, ⟨k, hk⟩, hg⟩

/-- Let e : Δ → G be a homomorphism and r a system of representatives of e(Δ)\G/K, and let Δ act
freely at the point r(d)K of G/K. Then e(γ) r(d)K = r(c)K only for c = d and γ = 1. -/
lemma eq_and_eq_one_of_doubleCoset_rep {e : Δ →* G}
    {r : DoubleCoset.Quotient (e.range : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (e.range : Set G) (K : Set G),
      DoubleCoset.mk e.range K (r c) = c)
    {c d : DoubleCoset.Quotient (e.range : Set G) (K : Set G)}
    (h_free : ∀ γ : Δ, (r d)⁻¹ * e γ * r d ∈ K → γ = 1) (γ : Δ) (hγ : (r c)⁻¹ * e γ * r d ∈ K) :
    c = d ∧ γ = 1 := by
  -- `r c` lies in the double coset of `r d`, so `c = d`; then freeness gives `γ = 1`.
  have h_same : mk e.range K (r d) = mk e.range K (r c) :=
    (DoubleCoset.eq _ _ _ _).2 ⟨e γ, ⟨γ, rfl⟩, _, inv_mem hγ, by group⟩
  obtain rfl : c = d := by rw [← hr c, ← h_same, hr d]
  exact ⟨rfl, h_free γ hγ⟩

/-! ### Open and compact subgroups of a topological group -/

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

variable {K K' f}

lemma levelSpace_anti (hK : K ≤ K') : levelSpace π K' ≤ levelSpace π K :=
  fun v hv k ↦ by simpa using hv ⟨k, hK k.2⟩

end HeckeBasic

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.AdicCompletion
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

instance instIsLocalRingSubtypePadicComplexMemSubringValRingCp : IsLocalRing (valRingCp p) := ValuationRing.isLocalRing (valRingCp p)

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
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

omit [Fact p.Prime] [CharZero F] [PadicField F p] in
lemma norm_le_one_of_isIntegral {R : Type*} [CommRing R] (ι : R →+* F) {x : R}
    (hx : IsIntegral ℤ x) : ‖ι x‖ ≤ 1 :=
  -- The valuation ring of `‖ι ·‖` is integrally closed in `R`.
  (integer.integers (valuation.comap ι)).mem_of_integral hx.tower_top

omit [NumberField E] [CharZero F] in
lemma norm_ringOfIntegers_le (x : 𝓞 E) : ‖σ x‖ ≤ 1 := norm_le_one_of_isIntegral σ x.prop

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
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

variable {Y E W : C ⥤ Type 1} (ι : C ⥤ CommRingCat.{0}) (R : Type*) [Ring R]
  (N F G : AbFunctor C) (n : ℕ) (U : Subfunctor Y) (φ : C' ⥤ C) (u : W ⟶ Y) (p : E ⟶ Y)

/-! ### Cohomology, equivalences and comparisons -/

/-! ### Fibre products, points and dense subfunctors -/

/-- For u: W → Y and p: E → Y, the fibre product of W and E over Y. -/
def fibreProd : C ⥤ Type 1 :=
  CategoryTheory.Functor.mk (fun A ↦ {x : W A × E A // u A x.1 = p A x.2}) fun f ↦
    ↾fun x ↦ ⟨(W.map f x.1.1, E.map f x.1.2), by aesop⟩

/-- The first projection from the fibre product of W and E over Y to W. -/
def fibreProd.fst : fibreProd u p ⟶ W where
  app _ := ↾fun x ↦ x.1.1

/-- The second projection from the fibre product of W and E over Y to E. -/
def fibreProd.snd : fibreProd u p ⟶ E where
  app _ := ↾fun x ↦ x.1.2

/-! ### Tests with rings: idempotents and Zariski descent -/

/-! ### Pointwise surjections, integer relations and products of coefficients -/

end New.Variety

end Defs

/-!
## Test rings, functors of points and locally constant coefficients

* `New.Variety.PointFunctor`, `New.Variety.pointsToBase`: spaces, and the map from the functor of
  points of a scheme over Spec R to h_R.
-/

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

/-- For a natural transformation η: Φ → Ψ of exact functors and x in Ext^n(N,F), pushing Φ(x)
forward along η_F equals pulling Ψ(x) back along η_N, in Ext^n(ΦN,ΨF). -/
lemma mapExactFunctor_naturality :
    push (Φ.obj N) (η F) n (x.mapExactFunctor Φ) =
      H.map (Ψ.obj F) (η N) n (x.mapExactFunctor Ψ) := by
  induction x with
  | h₀ => simp [H.push, mapExactFunctor_mk₀, H.map]
  | h S hS n x ih =>
    -- The connecting classes of `Φ S` and `Ψ S` are compatible with `η` (`h_nat`). After
    -- unfolding, reassociate the composites and use `h_nat`, then `ih`.
    have h_nat : (hS.map_of_exact Φ).extClass.comp (mk₀ (η.app S.X₁)) (add_zero 1) =
        (mk₀ (η.app S.X₃)).comp (hS.map_of_exact Ψ).extClass (zero_add 1) :=
      extClass_naturality (hS.map_of_exact Φ) (hS.map_of_exact Ψ) (mapNatTrans S η)
    simp_all [← comp_assoc_of_second_deg_zero, comp_assoc (h₂₃ := rfl), H.push, H.map,
      mapExactFunctor_comp, mapExactFunctor_extClass]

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LongExactSequences
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.Comparison _root_.Function _root_.AddCommGrpCat

variable {C : Type 1} [Category C]
  {N : AbFunctor C} {I : Type} {F : I → AbFunctor C} {M G : AbFunctor C} (β : M ⟶ G)

/-- For a morphism β: M → G of abelian-group-valued functors, the three-term complex ker β → M →
G, with the kernel taken objectwise and included into M. -/
def kerComplex : ShortComplex (AbFunctor C) where
  X₁ :=
    { obj A := AddCommGrpCat.of (β.app A).hom.ker
      map f := ofHom (((M.map f).hom.domRestrict _).codRestrict _ (by simp_all)) }
  X₂ := M
  X₃ := G
  f := { app _ := ofHom (AddSubgroup.subtype _) }
  g := β
  zero := by
    ext A ⟨x, hx⟩
    exact hx

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.fibreProd end GRHReadable.New.Variety.fibreProd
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

section BijectiveEquivalence

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.New.Variety.fibreProd _root_.Fin

variable {C : Type _} [Category C] {Y E W V : C ⥤ Type 1} {p : E ⟶ Y} {u : W ⟶ Y} {q : V ⟶ W}
  {v : V ⟶ E}

attribute [local simp] _root_.GRHReadable.New.Variety.isPullback_iff
/-- The fibre product of `u : W ⟶ Y` and `p : E ⟶ Y` with its two projections is a pull-back
square. -/
lemma isPullback_fibreProd : IsPullback (snd u p) (fst u p) p u := by
  simp_all [fibreProd, fst, snd, ExistsUnique]

end BijectiveEquivalence

/-! ## Bijective comparisons: representable case, fibres, universal points -/

section BijectiveComparisons

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.Arrow _root_.GRHReadable.New.Variety.fibreProd _root_.CategoryTheory.Iso

variable {C C' C'' : Type 1} [Category C] [Category C'] [Category C'']
  {F G N : AbFunctor C} {F' G' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {Y E : C ⥤ Type 1}
  {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} (c : Comparison F F') {A : C} {B : C'}
  (u : Y' ⟶ c.functor ⋙ reprBy A)

/-! ### Bijective comparisons and representable functors -/

lemma pointMap_comp (y : E.obj A) (p : E ⟶ Y) : pointMap y ≫ p = pointMap (p A y) := by
  ext
  apply p.naturality_apply

namespace Comparison

attribute [instance] subsingleton_of_projective

end Comparison

end BijectiveComparisons

section ComparisonDescent

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.Arrow _root_.GRHReadable.New.Variety.fibreProd _root_.CategoryTheory.Iso

variable {C C' : Type 1} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'}
  {Y E : C ⥤ Type 1} {Y' E' : C' ⥤ Type 1} {r : ℕ} {φ : C' ⥤ C} {c : Comparison F F'}
  {u : Y' ⟶ c.functor ⋙ Y} {v : E' ⟶ c.functor ⋙ E} {p : E ⟶ Y} {p' : E' ⟶ Y'}

namespace Comparison

/-! ### Descent: covers and fibres -/

/-! ### Universal points -/

variable (c u) in
/-- Let `u : Y' ⟶ c.functor ⋙ Y` and let `y` be a point of `Y A`. A pair `(z, f)` of a point `z` of
`Y' D` and a map `f : A ⟶ c.functor D` lies over `y` if `u z = f y`. The pair `(x, s)` over `B` is a
universal point if it is universal among these pairs, so that `B` represents the fibre of `u` over
`y`, and the coefficients `F A` and `F' B` agree along `s`. -/
structure IsUnivPoint {A : C} (y : Y.obj A) {B : C'} (x : Y'.obj B) (s : A ⟶ c.functor.obj B) :
  Prop where
  /-- The pair `(x, s)` lies over `y`. -/
  apply_eq_map : u B x = Y.map s y
  /-- Every pair `(z, f)` that lies over `y` comes from `(x, s)` by exactly one map `g`. -/
  existsUnique_hom (D : C') (z : Y'.obj D) (f : A ⟶ c.functor.obj D) (hz : u D z = Y.map f y) :
    ∃! g : B ⟶ D, Y'.map g x = z ∧ s ≫ c.functor.map g = f
  /-- The map `F A → F (c.functor B) → F' B` on coefficients is bijective. -/
  coeff_bijective : Bijective fun a : F.obj A ↦ c.coeffHom B (F.map s a)

variable (c u) in
/-- The map `u : Y' ⟶ c.functor ⋙ Y` has universal points: over every point of `Y` there is a
universal point (`New.Variety.Comparison.IsUnivPoint`), at which the coefficients agree. -/
def HasUniversalPoints : Prop :=
  ∀ (A : C) (y : Y.obj A), ∃ (B : C') (x : Y'.obj B) (s : A ⟶ c.functor.obj B),
    c.IsUnivPoint u y x s

end Comparison

end ComparisonDescent

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.CategoryTheory.Functor _root_.DirectSum _root_.Function _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

/-! ### The pointwise tensor product and flat functors -/

/-- Every value F(c) of the functor F from C to abelian groups is a flat ℤ-module. -/
class HasFlatValues (F : AbFunctor C) where
  /-- Each value of `F` is a flat `ℤ`-module. -/
  flat (c : C) : Module.Flat ℤ (F.obj c)

instance instHasFlatValuesCompAddCommGrpCat (φ : C' ⥤ C) [HasFlatValues F] : HasFlatValues (C := C') (φ ⋙ F) :=
  ⟨fun c ↦ HasFlatValues.flat (φ.obj c)⟩

/-! ### Total cohomology and the Yoneda product -/

namespace TotalH

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.comp_of
attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.map_def
lemma comp_assoc (y : TotalH N F) (z : TotalH F G) : comp (comp x y) z = comp x (comp y z) := by
  -- Both sides are additive in each variable, so reduce to homogeneous classes.
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => simp_all
  | of c z =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp_all
    | of b y =>
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x x' hx hx' => simp_all
      | of a x => simp [add_assoc, comp_of, Ext.comp_assoc]

/-- For f: N → F, the additive map from total Ext(F,G) to total Ext(N,G) given by precomposition
with f. -/
abbrev pullbackAlong (f : N ⟶ F) : TotalH F G →+ TotalH N G := comp (homClass f)

lemma map_comp : map Φ (comp x y) = comp (map Φ x) (map Φ y) := by
  -- Both sides are additive in `x` and `y`, so reduce to homogeneous classes.
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp_all
    | of b y => simp [comp_of, mapExactFunctor_comp]

variable {y}

/-! ### Reassociated forms -/

/-- Associativity, with the product `comp x y` given by an equation `h`. -/
lemma comp_assoc_of_eq {z : TotalH M F} (h : comp x y = z) (u : TotalH F G) :
    comp x (comp y u) = comp (F := G) z u := by
  rw [← h, comp_assoc]

/-! ### The exact triangle and representable functors -/

end TotalH

/-! ### External products -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.RelativeChains
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The free abelian groups `ℤ[V(A)]` are flat, being free. -/
instance instHasFlatValuesObjFunctorTypeAbFreeAb : HasFlatValues (freeAb V) := ⟨fun _ ↦ .of_linearEquiv (basis _).repr⟩

/-! ### Locally zero functors, locally bijective maps and the transfer -/

/-- The zero section of N: the subfunctor c ↦ {0} of the set-valued functor underlying N. -/
def zeroSection (N : C ⥤ Ab) : Subfunctor (N ⋙ forget Ab) where
  obj _ := {0}
  map _ := OrderBot.bot_le (ker _)

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

variable {R n n'} (y : (Σ τ : Φ, n τ) × ℕ → R) (α : σ →₀ ℕ) (a : R) (f g : MvPolynomial σ R) (i : σ)
  (F : MvPowerSeries σ R)

/-! ### Substitutions and evaluations -/

attribute [local simp] _root_.GRHReadable.New.fockPairing
attribute [local simp↓ low] _root_.GRHReadable.New.jet_eq_sum
attribute [local simp↓] _root_.GRHReadable.New.jet_mul_X
/-- The Fock pairing `⟨a * X ^ α, g⟩` is `α! * a * g.coeff α`, where `α!` is the product of the
factorials of the exponents. -/
lemma fockPairing_monomial :
    fockPairing R (monomial α a) g = α.prod (fun (_k : σ) (j : ℕ) ↦ j !) * (a * g.coeff α) := by
  classical
  simp
  grind

/-! ### Linear substitutions, symmetric powers and polynomials from coefficients -/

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
-- module Solutions.GRHReadable.Lib.General.Algebra.MultivariatePolynomials
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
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

/-! ## Polynomials in two covering sets of variables -/

/-!
## Vanishing to order d and the cost of monomials

Each variable `u` has the cost `1/κ_u`, and a monomial costs the sum of the costs of its variables.
-/

section ZerosCostDegree

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Finsupp _root_.Submodule _root_.GRHReadable.Ideal _root_.Ideal

/-- If `p` vanishes to order `d` at the point `w`, then after translating `w` to the origin the
coefficients of `p` of degree below `d` are zero. -/
lemma New.coeff_translate_eq_zero_of_mem_vanishingIdeal_pow {K ι : Type} [Field K] [Fintype ι]
    {w : ι → K} {d : ℕ} {p : MvPolynomial ι K} (hp : p ∈ vanishingIdeal K {w} ^ d) {γ : ι →₀ ℕ}
    (hγ : γ.degree < d) : (bind₁ (X + C ∘ w) p).coeff γ = 0 := by
  let T : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := bind₁ (X + C ∘ w)
  have h_origin : vanishingIdeal K {w} ≤ (idealOfVars ι K).comap T := fun q hq ↦ by
    have h_const : constantCoeff (T q) = 0 := by simpa [T, hom_bind₁] using hq
    rw [Ideal.mem_comap, ← pow_one (idealOfVars ι K), mem_pow_idealOfVars_iff']
    simpa [degree_eq_zero_iff, ← constantCoeff_eq] using h_const
  have h_mem : T p ∈ idealOfVars ι K ^ d := le_comap_pow T d (pow_right_mono h_origin d hp)
  exact (mem_pow_idealOfVars_iff' d _).1 h_mem γ hγ

/-- If the polynomials `φ u` vanish at the point `w`, the product `∏ φ u ^ γ u` vanishes at `w` to
every order `d ≤ |γ|`. -/
lemma New.bind₁_monomial_mem_vanishingIdeal_pow {K ι : Type} [Field K] [Fintype ι] {w : ι → K}
    {φ : ι → MvPolynomial ι K} (hφ : ∀ u : ι, eval w (φ u) = 0) {d : ℕ} {γ : ι →₀ ℕ}
    (hγ : d ≤ γ.degree) : bind₁ φ (monomial γ 1) ∈ vanishingIdeal K {w} ^ d := by
  classical
  have h_vars : idealOfVars ι K ≤ (vanishingIdeal K {w}).comap (bind₁ φ) := by
    simp [Ideal.span_le, hφ, Set.range_subset_iff]
  have h_mem : monomial γ 1 ∈ idealOfVars ι K ^ d := (mem_pow_idealOfVars_iff d _).2 (by simpa)
  exact le_comap_pow _ d (pow_right_mono h_vars d h_mem)

/-- Chinese remainder theorem for jets: at finitely many distinct points `z t`, the coefficients
of degree below `d` after translation to the origin can be prescribed arbitrarily. -/
lemma New.exists_forall_coeff_translate_eq {K ι S : Type} [Field K] [Fintype ι] [Fintype S]
    {z : S → ι → K} (hz_inj : z.Injective) {d : ℕ} {Γ : Finset (ι →₀ ℕ)}
    (hΓ : ∀ γ ∈ Γ, γ.degree < d) (y : S × Γ → K) :
    ∃ p : MvPolynomial ι K, ∀ (t : S) (γ : Γ), (bind₁ (X + C ∘ z t) p).coeff γ = y (t, γ) := by
  classical
  have h_ideal_inj : Function.Injective fun w : ι → K ↦ vanishingIdeal K {w} := fun w w' h_eq ↦ by
    funext u
    simpa [sub_eq_zero] using h_eq.ge (show X u - C (w' u) ∈ vanishingIdeal K {w'} by simp)
  have h_coprime : Pairwise (Function.onFun IsCoprime fun t : S ↦ vanishingIdeal K {z t} ^ d) :=
    fun t t' h_ne ↦ .pow (isCoprime_of_isMaximal ((h_ideal_inj.comp hz_inj).ne h_ne))
  -- The polynomial `q t` has the prescribed jet at `z t`.
  let q (t : S) : MvPolynomial ι K := bind₁ (X + C ∘ (-z t)) (∑ γ : Γ, monomial γ (y (t, γ)))
  obtain ⟨p, hp⟩ := exists_forall_sub_mem_ideal h_coprime q
  refine ⟨p, fun t γ ↦ ?_⟩
  have h_jet : (bind₁ (X + C ∘ z t) (p - q t)).coeff γ = 0 :=
    New.coeff_translate_eq_zero_of_mem_vanishingIdeal_pow (hp t) (hΓ γ γ.property)
  simpa [q, bind₁_bind₁, coeff_sum, sub_eq_zero] using h_jet

/-- A submodule that contains the monomials occurring in `p` contains `p`. -/
lemma New.mem_of_forall_monomial_mem {K ι : Type} [Field K] {N : Submodule K (MvPolynomial ι K)}
    {p : MvPolynomial ι K} (h_monomial : ∀ α ∈ p.support, monomial α 1 ∈ N) : p ∈ N := by
  rw [p.as_sum]
  exact N.sum_mem fun α hα ↦ by simpa [smul_monomial] using N.smul_mem _ (h_monomial α hα)

/-- Comparing exponents by a monotone real function is well founded (Dickson's lemma). -/
lemma New.wellFounded_lt_of_monotone_finsupp {ι : Type} [Fintype ι] {c : (ι →₀ ℕ) → ℝ}
    (hc : Monotone c) : WellFounded fun α β : ι →₀ ℕ ↦ c α < c β := by
  let e : (fun α β : ι →₀ ℕ ↦ α ≤ β) →r fun α β : ι →₀ ℕ ↦ c α ≤ c β := ⟨id, fun h_le ↦ hc h_le⟩
  have h_wqo : WellQuasiOrdered fun α β : ι →₀ ℕ ↦ c α ≤ c β :=
    wellQuasiOrdered_le.of_surjective e Function.surjective_id
  simpa only [lt_iff_le_not_ge] using h_wqo.wellFounded

/-- Division by the polynomials `ψ u = X u ^ κ u - g u`, where the variable `u` costs `1 / κ u` and
the monomials of `g u` cost less than `1`. If a submodule `N` contains the products
`X ^ α * ψ ^ γ` with `α < κ` and `|γ| + cost α ≤ r`, then it contains all the products with
`|γ| + cost α ≤ r`. -/
lemma New.monomial_mul_bind₁_mem_of_weight_le {K ι : Type} [Field K] [Fintype ι] {κ : ι → ℕ}
    (hκ : ∀ u : ι, 0 < κ u) {g : ι → MvPolynomial ι K}
    (hg : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    {N : Submodule K (MvPolynomial ι K)} {r : ℝ}
    (hN : ∀ α γ : ι →₀ ℕ, (∀ u : ι, α u < κ u) →
      γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α ≤ r →
      monomial α 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1) ∈ N)
    (α γ : ι →₀ ℕ) (h_le : γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α ≤ r) :
    monomial α 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1) ∈ N := by
  set cost : (ι →₀ ℕ) →+ ℝ := weight (fun u : ι ↦ (κ u : ℝ))⁻¹ with h_cost
  have h_mono : Monotone cost := fun α β h_exp ↦ by
    simp only [h_cost, weight_eq_sum, nsmul_eq_mul, Pi.inv_apply]
    gcongr with u
    exact h_exp u
  let b (α γ : ι →₀ ℕ) : MvPolynomial ι K :=
    monomial α 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1)
  change b α γ ∈ N
  induction α using (New.wellFounded_lt_of_monotone_finsupp h_mono).induction generalizing γ with
  | _ α ih => ?_
  by_cases! hα : ∀ u : ι, α u < κ u
  · exact hN α γ hα h_le
  -- Otherwise `X ^ α = X ^ β * X u ^ κ u`, and `X u ^ κ u = ψ u + g u` lowers the cost.
  obtain ⟨u, hu : κ u ≤ α u⟩ := hα
  obtain ⟨β, rfl⟩ : ∃ β : ι →₀ ℕ, α = single u (κ u) + β := exists_add_of_le (single_le_iff.2 hu)
  have cost_eq : cost (single u (κ u) + β) = 1 + cost β := by simp [h_cost, weight, hκ, ne_of_gt]
  have h_split : b (single u (κ u) + β) γ = b β (single u 1 + γ) + g u * b β γ := by
    simp only [b, monomial_single_add, map_mul, pow_one, bind₁_X_right]
    ring
  rw [cost_eq] at ih h_le
  rw [h_split]
  refine add_mem (ih β (by simp) _ (by simpa [add_assoc, add_comm, add_left_comm] using h_le)) ?_
  suffices g u ∈ N.comap (LinearMap.mulRight K (b β γ)) by simpa
  refine New.mem_of_forall_monomial_mem fun δ hδ ↦ ?_
  have h_lt : cost (δ + β) < 1 + cost β := by simpa using hg u δ hδ
  simpa [b, ← mul_assoc] using ih (δ + β) h_lt γ (by linarith)

/-- Combinatorial Nullstellensatz with multiplicity. Give the variable `u` the cost `1 / κ u`; the
cost of a monomial is its `weight`. Take at least `∏ κ u` distinct points `z t` at which each
`X u ^ κ u` agrees with a polynomial `g u` whose monomials cost less than `1`. Then every `f ≠ 0`
that vanishes to order `d` at these points has a monomial of cost at least `d`. -/
theorem New.exists_le_weight_of_mem_vanishingIdeal_pow {K ι S : Type} [Field K] [Fintype ι]
    [Fintype S] (κ : ι → ℕ) (hκ : ∀ u : ι, 0 < κ u) (z : S → ι → K) (hz_inj : z.Injective)
    (h_card : ∏ u : ι, κ u ≤ Fintype.card S) (g : ι → MvPolynomial ι K)
    (hg_cost : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    (hg_eval : ∀ (u : ι) (t : S), eval (z t) (g u) = z t u ^ κ u)
    (d : ℕ) (f : MvPolynomial ι K) (hf_ne : f ≠ 0) (hf : ∀ t : S, f ∈ vanishingIdeal K {z t} ^ d) :
    ∃ α ∈ f.support, (d : ℝ) ≤ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α := by
  classical
  -- Put `ψ u = X u ^ κ u - g u`, which vanishes at the points. The products `X ^ α * ψ ^ γ` with
  -- `α < κ`, `|γ| < d` span modulo the kernel of the jet map `J` and are at most as many as the
  -- jets, so they are independent modulo that kernel. A polynomial of cost below `d` lies in their
  -- span; if its jets vanish, it is zero.
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Finset (ι →₀ ℕ), ∀ γ : ι →₀ ℕ, γ ∈ Γ ↔ γ.degree < d :=
    ⟨(finite_of_degree_lt d).toFinset, fun γ ↦ Set.Finite.mem_toFinset _⟩
  -- The jets of order below `d` at the points: the low coefficients after translation.
  let J : MvPolynomial ι K →ₗ[K] (S × Γ → K) :=
    LinearMap.pi fun (t, γ) ↦ lcoeff K γ ∘ₗ (bind₁ (X + C ∘ z t)).toLinearMap
  have mem_ker {p : MvPolynomial ι K} (hp : ∀ t : S, p ∈ vanishingIdeal K {z t} ^ d) : p ∈ J.ker :=
    LinearMap.mem_ker.2 <| funext fun (t, γ) ↦
      New.coeff_translate_eq_zero_of_mem_vanishingIdeal_pow (hp t) ((hΓ γ).1 γ.property)
  have J_surj : Function.Surjective J := fun y ↦
    (New.exists_forall_coeff_translate_eq hz_inj (fun γ ↦ (hΓ γ).1) y).imp
      fun p hp ↦ funext fun (t, γ) ↦ hp t γ
  -- The products `b α γ = X ^ α * ψ ^ γ`; they vanish to order `|γ|` at the points.
  let b (α γ : ι →₀ ℕ) : MvPolynomial ι K :=
    monomial α 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1)
  let v : univ.finsupp (range ∘ κ) × Γ → MvPolynomial ι K := fun (α, γ) ↦ b α γ
  have b_span (α γ : ι →₀ ℕ) (hα : ∀ u : ι, α u < κ u) (hγ : γ.degree < d) :
      b α γ ∈ span K (Set.range v) :=
    subset_span ⟨(⟨α, by simpa [mem_finsupp_iff]⟩, ⟨γ, (hΓ γ).2 hγ⟩), rfl⟩
  have b_ker (α γ : ι →₀ ℕ) (hγ : d ≤ γ.degree) : b α γ ∈ J.ker :=
    mem_ker fun t ↦ mul_mem_left _ _
      (New.bind₁_monomial_mem_vanishingIdeal_pow (fun u ↦ by simp [hg_eval]) hγ)
  -- By division, every polynomial lies in the span of the `v x` modulo the kernel of `J`.
  have mem_sup (p : MvPolynomial ι K) : p ∈ span K (Set.range v) ⊔ J.ker := by
    refine New.mem_of_forall_monomial_mem fun α _ ↦ ?_
    suffices b α 0 ∈ span K (Set.range v) ⊔ J.ker by simpa [b]
    refine New.monomial_mul_bind₁_mem_of_weight_le hκ hg_cost (fun β γ hβ _ ↦ ?_) α 0 le_rfl
    obtain hγ | hγ := lt_or_ge γ.degree d
    · exact mem_sup_left (b_span β γ hβ hγ)
    · exact mem_sup_right (b_ker β γ hγ)
  have h_span : ⊤ ≤ span K (Set.range (J ∘ v)) := fun y _ ↦ by
    obtain ⟨p, rfl⟩ := J_surj y
    simpa only [Set.range_comp, span_image, ← Submodule.mem_comap, Submodule.comap_map_eq]
      using mem_sup p
  have h_indep : LinearIndependent K (J ∘ v) :=
    linearIndependent_of_top_le_span_of_card_le_finrank h_span
      (by simpa using Nat.mul_le_mul_right Γ.card h_card)
  -- If all monomials of `f` cost less than `d`, division stays in the span of the `v x`.
  by_contra! h_low
  have hf_span : f ∈ span K (Set.range v) := New.mem_of_forall_monomial_mem fun α hα ↦ by
    suffices b α 0 ∈ span K (Set.range v) by simpa [b]
    refine New.monomial_mul_bind₁_mem_of_weight_le hκ hg_cost (fun β γ hβ h_le ↦ ?_) α 0 le_rfl
    have h_nonneg : 0 ≤ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ β := by
      simp only [weight_eq_sum, Pi.inv_apply]
      positivity
    simp only [map_zero, Nat.cast_zero, zero_add] at h_le
    have h_degree : (γ.degree : ℝ) < d := by linarith [h_low α hα]
    exact b_span β γ hβ (Nat.cast_lt.1 h_degree)
  exact hf_ne ((range_ker_disjoint h_indep).le_bot ⟨hf_span, mem_ker hf⟩)

end ZerosCostDegree

/-! ## Homogenization with respect to a linear form -/

/-! ## The weak Nullstellensatz for finite type algebras -/

/-! ## Nakayama's lemma in tangent form -/

/-! ## Hensel's lemma in several variables -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesCongruences
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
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

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Finset _root_.Finset

namespace New
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {I J : Set ℕ}

section Sums
open _root_.PowerSeries.WithPiTopology
variable [TopologicalSpace R]

/-- Let `p` be an odd prime, let `half` be an inverse of `2` in `R`, let `l ∈ R` and
`P = primePowerSeries R p Set.univ = ∑_i z ^ p ^ i`. Then `l (P ^ 2 - z ^ 2 / 2)` is the sum of the
`l_{e j} (z ^ p ^ e z) ^ p ^ j` over all `e` and `j`, where `l_{0 0} = l / 2`, `l_{0 j} = l` for
`j ≥ 1`, and `l_{e j} = 2 l` for `e ≥ 1`. -/
lemma hasSum_primePowerSeries_univ_sq_sub (hp : p ≠ 2) {half : R} (h_half : 2 * half = 1) (l : R) :
    HasSum (fun x : ↥(Set.univ : Set ℕ) × ℕ ↦
        (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
          (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)
      (l • (primePowerSeries R p Set.univ ^ 2 - half • X ^ 2)) := by
  have h_two {e j : ℕ} : (p ^ e + 1) * p ^ j = 2 ↔ e = 0 ∧ j = 0 := by
    simpa using (injective_pow_add_one_mul_pow hp).eq_iff (a := (e, j)) (b := (0, 0))
  refine hasSum_smul_X_pow_mul_X_pow hp
    (l := fun e j ↦ if e = 0 then if j = 0 then l * half else l else 2 * l)
    (fun e _ j ↦ ?_) fun n hn ↦ ?_
  · simp only [coeff_smul, map_sub, coeff_primePowerSeries_univ_sq hp, coeff_X_pow, h_two,
      smul_eq_mul, ite_and]
    split_ifs <;> grind
  · obtain rfl | h_ne := eq_or_ne n 2
    · exact ⟨0, Set.mem_univ 0, 0, (h_two.2 ⟨rfl, rfl⟩).symm⟩
    rw [coeff_smul, map_sub, coeff_smul, coeff_X_pow, ite_eq_right h_ne, smul_zero, sub_zero,
      sq] at hn
    obtain ⟨i, -, i', -, rfl⟩ :=
      exists_eq_pow_add_pow_of_coeff_mul_ne_zero (right_ne_zero_of_smul hn)
    obtain ⟨e, j, -, h_eq⟩ := exists_pow_add_pow_eq p i i'
    exact ⟨e, Set.mem_univ e, j, h_eq⟩

end Sums

end New

end PrimePowerSeries

/-! ## Congruences and infinite sums of power series -/

section SeriesCongruences

open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

namespace New

variable {R σ τ ι : Type*} [CommRing R]

variable {p : ℕ} [Fact p.Prime]

/-- In the valuation ring of `ℂ_[p]` the element `x` divides `y` exactly if `‖y‖ ≤ ‖x‖`. -/
lemma dvd_iff_norm_le {x y : valRingCp p} : x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    simpa using mul_le_of_le_one_right (norm_nonneg _) z.property
  obtain rfl | hx := eq_or_ne x 0
  · simpa using h
  have h_div : ‖(y / x : ℂ_[p])‖ ≤ 1 := by simpa using div_le_one_of_le₀ h (norm_nonneg _)
  exact ⟨⟨y / x, h_div⟩, Subtype.ext (mul_div_cancel₀ _ (by simpa using hx)).symm⟩

/-- In the valuation ring of `ℂ_[p]` the sum of a convergent family of multiples of `π` is a
multiple of `π`. -/
lemma dvd_of_hasSum {π a : valRingCp p} {f : ι → valRingCp p} (h_sum : HasSum f a)
    (hf : ∀ i : ι, π ∣ f i) : π ∣ a := by
  have h_closed : IsClosed {y : valRingCp p | π ∣ y} := by
    simpa only [dvd_iff_norm_le] using isClosed_le continuous_subtype_val.norm continuous_const
  exact h_closed.mem_of_tendsto h_sum (.of_forall fun t ↦ Finset.dvd_sum fun i _ ↦ hf i)

/-- A convergent sum of power series over the valuation ring `valRingCp p` of `ℂ_[p]`, each
divisible by the constant `π`, is divisible by `π`. -/
lemma C_dvd_of_hasSum {π : valRingCp p} {F : MvPowerSeries σ (valRingCp p)}
    {f : ι → MvPowerSeries σ (valRingCp p)} (h_sum : HasSum f F) (hf : ∀ i : ι, C π ∣ f i) :
    C π ∣ F :=
  C_dvd_iff_forall_dvd_coeff.2 fun d ↦ dvd_of_hasSum (hasSum_iff_hasSum_coeff.1 h_sum d) fun i ↦
    C_dvd_iff_forall_dvd_coeff.1 (hf i) d

end New

end SeriesCongruences

/-! ## Congruences in one variable -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.BesselGroups
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α] (lev : n → α)

variable {𝔰} (T : 𝔰.Form R)

/-! ### Block triangular groups -/

/-! ### Minors, diagonal scalings, frame matrices and the unitary group -/

variable [StarRing R] (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R)

/-- The columns of γ at the frame indices, that is the image γf of the frame f = (e₁,…,e_ϱ,z). -/
abbrev frameImage : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) R := γ.submatrix id 𝔰.besselFrame

variable {T}

/-! ### The Bessel groups, Levi and parahoric subgroups -/

export Shape (besselFrame middleGram)

export Shape.Form (splitGram frameGram )

variable {k : ℕ} (W : Type) [CommRing W] [IsLocalRing W] (τ : Fin k → ℕ)

/-- The Levi subgroup of a labelling τ of the indices: matrices in GL_k(W), W local, whose (i,j)
entry vanishes whenever τ(i) ≠ τ(j). -/
def levi : Subgroup (GL (Fin k) W) :=
  (agreeWithOneOn (fun i j : Fin k ↦ τ i ≠ τ j) W fun _ l _ hij ↦
      (hij.ne_or_ne (τ l)).imp_right Ne.symm).copy
      {g : GL (Fin k) W | ∀ i j : Fin k, τ i ≠ τ j → g i j = 0} <| by
    ext g
    simp +contextual [ne_of_apply_ne τ]

/-- The parahoric subgroup of a labelling τ: matrices in GL_k(W), W local, whose (i,j) entry
lies in the maximal ideal whenever τ(i) < τ(j). -/
def parahoric : Subgroup (GL (Fin k) W) :=
  (parabolic (OrderDual.toDual ∘ τ)).comap (GeneralLinearGroup.map (residue W))

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.HaarNormalisation
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Uniqueness of Haar measure, integrals over subgroups and Gaussian normalisation of volumes

The file treats three topics of measure theory. Two additive Haar measures on a locally compact,
second countable group agree if some real function has integral 1 for both. Integrals over compact
or open subgroups are computed by translation invariance, orthogonality of characters and reduction
to finite sums. A normalisation of volumes by Gaussian integrals is defined. It holds for `ℝ` and
`ℂ` and passes to binary products and finite powers under σ-finiteness assumptions.

## Main definitions and results

* `New.addHaar_eq_of_integral_eq_one`: uniqueness of additive Haar measure, with the constant fixed
  by the integral of one test function.
* `New.setIntegral_char`: orthogonality for a multiplicative function over an open subgroup.
* `New.setIntegral_eq_finsum`: over a compact `M`, a function constant on the cosets of an open
  subgroup `L` integrates to `ν (L ∩ M)` times a finite sum over `M ⧸ (L ∩ M)`.
* `New.HasGaussianIntegral`: the Gaussian normalisation of a volume.
* `New.HasGaussianIntegral.pi`: the normalisation on a finite power.
* `New.lintegral_inv_add_rpow`: the integral of `(c + q x) ^ (-s)`, computed through the Gamma
  function.
-/

/-! ## Uniqueness of Haar measure -/

/-!
## Integrals over subgroups

Integrals over a subgroup `M` of a topological abelian group `V`, for a translation-invariant Borel
measure `ν`.
-/

/-!
## Volumes normalised by a Gaussian integral

A way to fix the normalisation of a volume without choosing a basis. For σ-finite volumes it passes
to binary products and finite powers, with the sum of the functions and the sum of the exponents.
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Real _root_.GaussianFourier _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

/-- If `f` is nonnegative almost everywhere and its Bochner integral is `v ≠ 0`, then its lower
Lebesgue integral is `v`. No integrability is assumed: it follows from `v ≠ 0`. -/
lemma lintegral_ofReal_eq_of_integral_eq {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f : β → ℝ} {v : ℝ} (hv : ∫ x : β, f x ∂ν = v) (hv_ne : v ≠ 0) (hf : 0 ≤ᵐ[ν] f) :
    ∫⁻ x : β, ENNReal.ofReal (f x) ∂ν = ENNReal.ofReal v := by
  rw [← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (hv.trans_ne hv_ne)) hf, hv]

/-- The Gamma integral as a lower integral: for positive `b`, `r` and `K`, the integral of
`K t ^ (b - 1) exp (-r t)` over `t > 0` is `K r ^ (-b) Γ(b)`. -/
lemma lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi {b r K : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hK : 0 < K) :
    ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (K * (t ^ (b - 1) * rexp (-(r * t)))) =
      ENNReal.ofReal (K * ((1 / r) ^ b * Gamma b)) := by
  refine lintegral_ofReal_eq_of_integral_eq ?_ (by positivity)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hb hr]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.EmbeddingsAndDifferent
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The maximal real subfield of a CM field is the fixed field of complex conjugation. -/
lemma mem_maximalRealSubfield_iff_star_eq {x : E} : x ∈ maximalRealSubfield E ↔ star x = x :=
  (complexConj_eq_self_iff E x).symm

end New

end RealSubfield

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.ImaginaryQuadraticField
attribute [-instance] _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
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

instance instUniqueInfinitePlaceSubtypeComplexMemIntermediateFieldRat : Unique (InfinitePlace (QuadField d)) where
  default := mk (val (QuadField d)).toRingHom
  -- `K` is totally complex of degree `2`, so it has one infinite place
  uniq w := Fintype.card_le_one_iff.mp
    (by grind [finrank_eq_two_mul_card_infinitePlace, finrank_eq_two]) w _

attribute [local simp] _root_.GRHReadable.New.QuadField.sqrtNegD_sq
/-- For d ≡ 3 mod 4 and y with y² = −d in a field M of characteristic zero, the embedding of
K = ℚ(i√d) into M sending i√d to y. -/
def embOfSqrt (d : ℕ) {M : Type} [Field M] [CharZero M] {y : M} [h : Fact (d % 4 = 3)]
    (e : y ^ 2 = -d) : QuadField d →ₐ[ℚ] M :=
  (adjoin.powerBasis (isIntegral_I_mul_sqrt d)).lift y
    (by simp [minpoly_gen, ← minpoly_I_mul_sqrt, e])

open _root_.Subalgebra _root_.Int _root_.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ZMod

/-- For a prime d ≡ 3 mod 4, an embedding of ℚ(√−d) in a field M of characteristic zero that
contains a primitive d-th root of unity, given by the quadratic Gauss sum. -/
def embOfPrimitiveRoot (d : ℕ) {M : Type} [Field M] [CharZero M] {x : M} [h : Fact (d % 4 = 3)]
    [Fact d.Prime] (hx : IsPrimitiveRoot x d) : QuadField d →ₐ[ℚ] M :=
  embOfSqrt d <| by
    -- the square of the quadratic Gauss sum is `χ(-1) d`, and `χ(-1) = -1` as `d ≡ 3` mod `4`
    have h_neg_one : quadraticChar (ZMod d) (-1) = -1 := by
      simp [quadraticCharFun, exists_sq_eq_neg_one_iff, (Fact.out : d % 4 = 3)]
    have h_ne_one : (quadraticChar (ZMod d)).ringHomComp (castRingHom M) ≠ 1 :=
      MulChar.ne_one_iff.2 ⟨-1, by simp [h_neg_one, neg_eq_self]⟩
    rw [gaussSum_sq h_ne_one ((quadraticChar_isQuadratic _).comp (castRingHom M))
      (zmodChar_primitive_of_primitive_root d hx)]
    simp [h_neg_one]

/-! ### The ring of integers of `K` -/

end QuadField

end New

end QuadField

/-! ## Residue degrees, Frobenius, and 2-adic lifting the exponent -/

section PrimesInK

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Ideal.Quotient _root_.FiniteField _root_.legendreSym _root_.CharP _root_.ZMod _root_.Int

attribute [local instance] Quotient.field ZMod.algebra

namespace New

variable (F : Type*) [Field F] [NumberField F] (d p : ℕ) [hp : Fact p.Prime]

namespace FinPlace

/-! ### Primes above a rational prime -/

variable {F p} (w : FinPlace F)

lemma charP_quotient (hw : (p : 𝓞 F) ∈ w.asIdeal) : CharP (𝓞 F ⧸ w.asIdeal) p :=
  (CharP.charP_iff_prime_eq_zero hp.1).2 (eq_zero_iff_mem.2 hw)

protected lemma natCast_mem_iff_dvd (hw : (p : 𝓞 F) ∈ w.asIdeal) {n : ℕ} :
    (n : 𝓞 F) ∈ w.asIdeal ↔ p ∣ n := by
  rw [← (w.charP_quotient hw).cast_eq_zero_iff, ← map_natCast (Ideal.Quotient.mk _),
    eq_zero_iff_mem]

/-- If `(a) = w`, then `w` is the only finite place that contains `a`. -/
lemma mem_asIdeal_iff_of_span_eq {a : 𝓞 F} (h_span : span {a} = w.asIdeal) (u : FinPlace F) :
    a ∈ u.asIdeal ↔ u = w := by
  rw [← dvd_span_singleton, h_span, prime_dvd_prime_iff_eq u.prime w.prime,
    IsDedekindDomain.HeightOneSpectrum.ext_iff]

/-- If `(a) = w w'`, then the finite places that contain `a` are `w` and `w'`. -/
lemma mem_asIdeal_iff_of_span_eq_mul {w' : FinPlace F} {a : 𝓞 F}
    (h_span : span {a} = w.asIdeal * w'.asIdeal) (u : FinPlace F) :
    a ∈ u.asIdeal ↔ u = w ∨ u = w' := by
  rw [← dvd_span_singleton, h_span, u.prime.dvd_mul, prime_dvd_prime_iff_eq u.prime w.prime,
    prime_dvd_prime_iff_eq u.prime w'.prime, IsDedekindDomain.HeightOneSpectrum.ext_iff,
    IsDedekindDomain.HeightOneSpectrum.ext_iff]

end FinPlace

/-! ### The norm `q` and the values of the Legendre symbol -/

/-! ### Lifting the exponent at `2` -/

end New

end PrimesInK

/-! ## Decomposition of rational primes in K -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

/-- The ideal 𝔡(S) of the elements x of S such that n! divides x^n for every n. -/
def pdIdeal : Ideal S where
  carrier := {x : S | ∀ n : ℕ, ↑n ! ∣ x ^ n}
  add_mem' {x y : S} hx hy n := by
    rw [add_pow]
    refine dvd_sum fun j hj ↦ ?_
    -- Each term of the binomial expansion is divisible by `n ! = j ! * (n - j)! * n.choose j`.
    have h_fact : (n ! : S) = j ! * (n - j)! * n.choose j := by
      rw [← choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hj), cast_mul, cast_mul,
        mul_assoc, mul_comm]
    rw [h_fact]
    exact mul_dvd_mul_right (mul_dvd_mul (hx j) (hy (n - j))) _
  zero_mem' n := by cases n <;> simp
  smul_mem' (c : S) {x : S} hx n := by
    simpa [mul_pow] using dvd_mul_of_dvd_right (hx n) (c ^ n)

/-- A ring map `f : B → k` sends the ideal `pdIdeal B` of the `x` with `n! ∣ x ^ n` for all `n`
into `pdIdeal k`. -/
lemma pdIdeal_le_comap : pdIdeal B ≤ comap f (pdIdeal k) :=
  fun x hx n ↦ by simpa using map_dvd f (hx n)

/-- The quotient map S → S/𝔡(S), where 𝔡(S) = `New.Variety.pdIdeal` S is the ideal of the x with n!
dividing x^n for all n. -/
abbrev pdQuotientMk : S →+* S ⧸ pdIdeal S := Ideal.Quotient.mk (pdIdeal S)

/-- For a ring homomorphism f: B → k, the induced homomorphism B/𝔡(B) → k/𝔡(k), where 𝔡 is the ideal
`New.Variety.pdIdeal`. -/
abbrev pdQuotientMap : B ⧸ pdIdeal B →+* k ⧸ pdIdeal k :=
  quotientMap (pdIdeal k) f (pdIdeal_le_comap f)

/-- The ring S is p-torsion-free and p-adically complete. -/
structure IsCompleteTorsionFree [ThePrime p] where
  /-- `S` is `p`-torsion-free: multiplication by `p` is injective. -/
  regular : IsSMulRegular S p
  /-- `S` is `p`-adically complete. -/
  complete : IsAdicComplete (span {(p : S)}) S

/-- The full subcategory of commutative S-algebras that are p-torsion-free and p-adically
complete. -/
abbrev CrysTest : Type 1 := FullSubcategory fun A : CommAlg S ↦ IsCompleteTorsionFree A

/-- For a ring map r: k → B/𝔡(B), the functor A ↦ A/𝔡(A) from p-torsion-free p-complete B-algebras
to k-algebras, with 𝔡 the ideal `New.Variety.pdIdeal`. -/
def pdReduction (r : k →+* B ⧸ pdIdeal B) : CrysTest B ⥤ CommAlg k := by
  -- `A ⧸ pdIdeal A` is a `k`-algebra through `k → B ⧸ pdIdeal B → A ⧸ pdIdeal A`.
  let (A : CrysTest B) := ((pdQuotientMap (algebraMap B A.1)).comp r).toAlgebra
  refine
    { obj A := .of k (A.1.1 ⧸ pdIdeal A.1.1)
      map f :=
        ConcreteCategory.ofHom ⟨pdQuotientMap f.1.1.1, fun a ↦ by
          -- On a representative `b : B` of `r a` this says that `f` is a `B`-algebra map.
          change pdQuotientMap _ (pdQuotientMap _ (r a)) = pdQuotientMap _ (r a)
          obtain ⟨b⟩ := r a
          exact congrArg (pdQuotientMk _) (f.1.1.commutes' b)⟩
      map_id _ := ?_
      map_comp _ _ := ?_ }
  -- Both functor laws hold on representatives.
  all_goals
    ext ⟨⟩
    rfl

end CrystallineTests

/-!
## The test category and coefficient functors

The test category and the coefficient functors of the p-adic comparison theorems. Cohomology
`New.Variety.H` N F n is an Ext group of functors C → Ab, and `New.Variety.moduleCoeff` makes a
functor to modules into coefficients.
-/

section PadicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AdicCompletion _root_.GRHReadable.New.Period _root_.WittVector _root_.ModuleCat _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S] (p : ℕ) [ThePrime p]
  (T M : Type) [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

/-! ### Tensor products of coefficients -/

variable {Φ}

/-- The cohomological comparison datum along a functor φ: C' → C from an abelian-group-valued
functor N to N∘φ, with identity coefficient map. -/
abbrev Comparison.restrict : Comparison N (φ ⋙ N) := of φ (𝟙 (φ ⋙ N))

/-- Base change along S → T: the functor B ↦ T ⊗_S B from commutative S-algebras to commutative
T-algebras. -/
def algBaseChange : CommAlg S ⥤ CommAlg T where
  obj A := CommAlgCat.of T (T ⊗[S] A)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.lTensor T f.1)

/-! ### Cells and p-adic tests -/

open _root_.Int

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
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.AppellHumbertData
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

lemma riemannForm_pullForm (u v : V') :
    riemannForm (B.pullForm φ) u v = B.riemannForm (φ u) (φ v) :=
  rfl

/-! ### Consequences of the Appell–Humbert conditions -/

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.FieldsAndPlaces
attribute [-instance] _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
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

/-- The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
`d ≡ q₀/2 - 1 mod q₀`. The congruence is stated as: `q₀` divides `2 (d + 1)` but not `d + 1`.
The first part forces `q₀ ≠ 0`; as `q₀` is even, it says that `q₀/2` divides `d + 1`, and the
second part says that the quotient is odd. The exponent `ε` of the scales is not a field: it enters
only the existence of admissible data (`New.eventually_exists_data`). -/
@[local grind]
structure New.Parameters where
  /-- The modulus `q₀`. -/
  q₀ : ℕ
  /-- The prime `d` with `K = ℚ(√-d)`. -/
  d : ℕ
  /-- `q₀` is a multiple of `18480 = 16 · 3 · 5 · 7 · 11`. -/
  dvd_q₀ : 18480 ∣ q₀
  /-- `d` is prime. -/
  d_prime : d.Prime
  /-- `d ≡ q₀/2 - 1 mod q₀`, stated as: `q₀` divides `2 (d + 1)` but not `d + 1`. -/
  q₀_dvd_and_not_dvd : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

instance instNeZeroNatQ₀ : NeZero P.q₀ := ⟨by grind [zero_dvd_iff]⟩

/-- The prime `d` is congruent to 7 modulo 8: `d + 1` is an odd multiple of `q₀/2`, and `16` divides
`q₀`. -/
@[local grind! .]
instance instPrimeSevenModEight : PrimeSevenModEight P.d where
  out := P.d_prime
  mod_eight := by grind [→ dvd_trans]

/-- The number `l₀`: for `s ≥ 1`, the least power of `3` above `27 s`. -/
def _root_.GRHReadable.New.l₀ (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 4)

/-- The ratio `q₁ / q₀ = 3 l₀ 2 ^ s`; see `towerDeg_eq`. -/
def _root_.GRHReadable.New.towerDeg : ℕ := 3 ^ (Nat.log 3 s + 5) * 2 ^ s
  deriving NeZero

/-- The order `q₁ = q₀ * towerDeg s` of the root of unity `ζ` that generates `E` over `K`. -/
abbrev q₁ : ℕ := P.q₀ * towerDeg s

lemma two_dvd_q₀ : 2 ∣ P.q₀ := (by norm_num : 2 ∣ 18480).trans P.dvd_q₀

lemma three_dvd_q₀ : 3 ∣ P.q₀ := (by norm_num : 3 ∣ 18480).trans P.dvd_q₀

/-- Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. Every
prime `p` dividing `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s` is a power of `3` times `2 ^ s`,
divides `(d + 1) / 4`, the norm of `(1 + √-d) / 2`. -/
lemma dvd_d_add_one_div_four_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) :
    p ∣ (P.d + 1) / 4 := by
  -- The primes of `towerDeg s` are among `2` and `3`, and both divide `q₀`.
  have h_dvd_q₀ : p ∣ P.q₀ := by
    obtain h_left | h_three | h_two := (hp.dvd_mul.1 hp_dvd).imp_right hp.dvd_mul.1
    · exact h_left
    · exact (hp.dvd_of_dvd_pow h_three).trans P.three_dvd_q₀
    · exact (hp.dvd_of_dvd_pow h_two).trans P.two_dvd_q₀
  have h_mod_eight : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_dvd : p ∣ 2 * (P.d + 1) := h_dvd_q₀.trans P.q₀_dvd_and_not_dvd.1
  -- As `d % 8 = 7`, this number is `2 ^ 3` times the even number `(d + 1) / 4`.
  rw [show 2 * (P.d + 1) = 2 ^ 3 * ((P.d + 1) / 4) by omega] at h_dvd
  obtain h_two | h_quot := hp.dvd_mul.1 h_dvd
  · exact (hp.dvd_of_dvd_pow h_two).trans (by omega)
  · exact h_quot

/-- The prime `d` exceeds `64`, as `2 (d + 1)` is a positive multiple of `q₀ ≥ 18480`. -/
lemma sixty_four_lt_d : 64 < P.d := by
  have h_le : 18480 ≤ 2 * (P.d + 1) := Nat.le_of_dvd (by omega)
    (P.dvd_q₀.trans P.q₀_dvd_and_not_dvd.1)
  omega

/-- Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. For every
prime `p` dividing `P.q₁ s = q₀ * towerDeg s`, the Legendre symbol `chiK d p = (p / d)` is `1`,
which is the criterion for `p` to split in `K = ℚ(√-d)`. -/
lemma chiK_eq_one_of_dvd {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) : chiK P.d p = 1 := by
  -- The Jacobi symbol `(p / d)` depends on `d` only modulo `4 p`, and `d ≡ -1 mod 4 p`.
  have hp_pos : 0 < p := hp.pos
  have h_mod_eight : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_dvd : 4 * p ∣ P.d + 1 := Nat.mul_dvd_of_dvd_div (by omega)
    (P.dvd_d_add_one_div_four_of_dvd_q₁ hp hp_dvd)
  have h_mod : P.d % (4 * p) = 4 * p - 1 := (Nat.mod_eq_sub_iff one_pos (by omega)).2 h_dvd
  have h_cast : (4 * p : ℤ) = 1 + (4 * p - 1 : ℕ) := by omega
  calc chiK P.d p = jacobiSym p (4 * p - 1) := by
        rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym,
          mod_right' p (Nat.odd_iff.2 (by omega)), h_mod]
    -- the factor `4` is a square prime to the odd modulus
    _ = jacobiSym (4 * p : ℤ) (4 * p - 1) := by
        rw [← div_four_left (a := 4 * p) (by omega) (by omega),
          Int.mul_ediv_cancel_left _ four_ne_zero]
    _ = 1 := by rw [h_cast, mod_left' (Int.add_emod_right 1 _), one_left]

/-! ### The fields `K` and `E` -/

/-- The number `q₂ = (q₀ d) ^ (s + 6)`, a multiple of `q₁ d`; the three primes of the data are `≡ 1`
modulo its square. -/
def q₂ : ℕ := (P.q₀ * P.d) ^ (s + 6)
  deriving NeZero

/-- Let `P` consist of the modulus `q₀` and the prime `d`. The product `q₁ d`, where
`q₁ = q₀ * towerDeg s = q₀ * 3 ^ (⌊log₃ s⌋ + 5) * 2 ^ s` is the order of `ζ`, divides
`q₂ = (q₀ d) ^ (s + 6)`. -/
lemma q₁_mul_d_dvd_q₂ {P : Parameters} {s : ℕ} : q₁ P s * P.d ∣ P.q₂ s := by
  have h_six : 3 * 2 ∣ P.q₀ * P.d := ((by norm_num : 3 * 2 ∣ 18480).trans P.dvd_q₀).mul_right _
  calc P.q₁ s * P.d = P.q₀ * P.d * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := mul_right_comm ..
    _ ∣ P.q₀ * P.d * (3 ^ (s + 5) * 2 ^ (s + 5)) := by grw [Nat.log_le_self, ← s.le_add_right 5]
    _ ∣ P.q₀ * P.d * (P.q₀ * P.d) ^ (s + 5) := by grw [← mul_pow, h_six]
    _ = P.q₂ s := (pow_succ' ..).symm

lemma coprime_q₁_d : (P.q₁ s).Coprime P.d := by
  -- If the prime `d` divided `q₁` then `chiK d d = 1`, but the character vanishes at `d`.
  refine (P.d_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ ?_).symm
  simpa [chiK, ZMod.natCast_self] using P.chiK_eq_one_of_dvd P.d_prime h_dvd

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
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.TwistingData
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.RootAt.frobPower_letter _root_.GRHReadable.New.FrobeniusCycle.RootAt.merge_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.merge_varY _root_.GRHReadable.New.FrobeniusCycle.RootAt.poleOrder_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.poleOrder_varY _root_.GRHReadable.New.FrobeniusCycle.RootAt.sign_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.sign_varY_letter _root_.GRHReadable.New.FrobeniusCycle.RootAt.swapVar_snd _root_.GRHReadable.New.FrobeniusCycle.RootAt.swapVar_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.swapVar_varY _root_.GRHReadable.New.FrobeniusCycle.RootAt.varX_ne_varY _root_.GRHReadable.New.FrobeniusCycle.RootAt.varX_snd _root_.GRHReadable.New.FrobeniusCycle.RootAt.varY_inj _root_.GRHReadable.New.FrobeniusCycle.RootAt.varY_ne_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.varY_snd _root_.GRHReadable.New.FrobeniusCycle.RootAt.zeroOrder_varX _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.GRHReadable.Ideal _root_.Ideal

namespace FrobeniusCycle

variable {k N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R') [NeZero N] (T : FrobeniusCycle N W R) (n r : ℕ) (i : ZMod N) (a a' : Fin k)
  (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × ZMod N)

/-! ### The twisted action -/

/-! ### Depth, defect and the coefficient condition -/

/-- The submodule of the coefficient vectors `F : Exponents N k n → R` with `(ρ(g) F) β ∈ I` for
all `g` in the Levi subgroup `levi W τ` and all `β` in the set `B` of exponents, where
`ρ = T.letterRep n`. Here `τ` labels the indices `Fin k` by natural numbers, and `levi W τ`
consists of the matrices in `GL_k(W)` whose entry `(i, j)` is zero whenever `τ i ≠ τ j`. -/
def translatesIn (τ : Fin k → ℕ) (I : Ideal R) (B : Set (Exponents N k n)) :
    Submodule R (Exponents N k n → R) :=
  { carrier := {F : Exponents N k n → R | ∀ g ∈ levi W τ, ∀ β ∈ B, (T.letterRep n g *ᵥ F) β ∈ I}
    add_mem' hF hG g hg β hβ := by simpa [mulVec_add] using add_mem (hF g hg β hβ) (hG g hg β hβ)
    zero_mem' := by simp
    smul_mem' c F hF g hg β hβ := by
      simpa [mulVec_smul] using I.mul_mem_left c (hF g hg β hβ) }

/-- The coefficient vectors F such that (ρ(g)F)_β lies in I, with ρ = `New.FrobeniusCycle.letterRep`
n. This must hold whenever g is block diagonal with blocks of sizes a' and k − a' and β has defect
along the root (a, a') (`New.FrobeniusCycle.defectWeight`) above h at some letter. -/
abbrev defectConditions (I : Ideal R) (h : ℝ) : Submodule R (Exponents N k n → R) :=
  T.translatesIn n (twoBlock k a') I
    {β : Exponents N k n | ∃ i : ZMod N, h < (exponentOf β).weight (T.defectWeight i a a')}

/-- The coefficient vectors F of forms of degree n in each letter such that, for every g in GL_k(W),
all monomials of ρ(g)F have depth (`New.FrobeniusCycle.depth`, for r) at least d. -/
abbrev deepForms (k n r d : ℕ) : Submodule R (Exponents N k n → R) :=
  T.translatesIn n 0 ⊥ {β : Exponents N k n | T.depth k n r β < d}

/-! ### First properties -/

variable {n r i a a' g x}

/-- Let `g` lie in the parahoric subgroup of `τ`. Each letter `s` in `ℤ/N` is marked even or odd by
`T.isEven s`, neighbouring letters differently, and on an even letter the matrix
`T.letterMatrix s g` is the entrywise image of `g` under the ring map `T.embedding s : W → R`. If
`s` is even and `τ i < τ j`, then `p` divides the entry `(i, j)` of this matrix. -/
lemma p_dvd_letterMatrix_of_mem_parahoric_of_isEven {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (hs : T.isEven s = true) {i j : Fin k} (hij : τ i < τ j) :
    (T.p : R) ∣ T.letterMatrix s g i j := by
  have h_entry : T.letterMatrix s g i j = T.embedding s (g i j) := by simp [letterMatrix_apply, hs]
  rw [h_entry]
  exact T.p_dvd_embedding_of_mem_maximalIdeal s ((residue_eq_zero_iff _).1 (hg hij))

/-- Let `g` lie in the parahoric subgroup of `τ`. Each letter `s` in `ℤ/N` is marked even or odd by
`T.isEven s`, neighbouring letters differently, and on an odd letter the matrix `T.letterMatrix s g`
is the entrywise image of the transpose of `g⁻¹` under the ring map `T.embedding s : W → R`. If `s`
is odd and `τ j < τ i`, then `p` divides the entry `(i, j)` of this matrix. -/
lemma p_dvd_letterMatrix_of_mem_parahoric_of_not_isEven {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (hs : T.isEven s = false) {i j : Fin k} (hji : τ j < τ i) :
    (T.p : R) ∣ T.letterMatrix s g i j := by
  -- The entry comes from the entry `(j, i)` of `g⁻¹`, which is parahoric too.
  have h_entry : T.letterMatrix s g i j = T.embedding s (g⁻¹ j i) := by
    simp [letterMatrix_apply, hs]
  rw [h_entry]
  exact T.p_dvd_embedding_of_mem_maximalIdeal s ((residue_eq_zero_iff _).1 (inv_mem hg hji))

/-- Let `g` lie in the parahoric subgroup of `τ`. Suppose that `τ i < τ j` if `s` is even, and
`τ j < τ i` if it is odd. Then `p` divides the entry `(i, j)` of `T.letterMatrix s g`. -/
lemma p_dvd_letterMatrix_of_mem_parahoric {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (i j : Fin k) (h_even : T.isEven s = true → τ i < τ j)
    (h_odd : T.isEven s = false → τ j < τ i) : (T.p : R) ∣ T.letterMatrix s g i j := by
  cases hs : T.isEven s with
  | true => exact T.p_dvd_letterMatrix_of_mem_parahoric_of_isEven s hg hs (h_even hs)
  | false => exact T.p_dvd_letterMatrix_of_mem_parahoric_of_not_isEven s hg hs (h_odd hs)

/-! ### Bounds on the defect weights -/

/-- Let `a ≠ a'`. In the letter `s` let `u = T.rootVar a a' s` be the variable `(a', s)` if `s` is
even and `(a, s)` if `s` is odd, and let `ū = T.rootVar a' a s` be the other of these two variables.
The defect of a monomial at the letter `i` along the root `(a, a')` is its weighted degree for the
real weights `T.defectWeight i a a'`. These are `P ^ (1 + (s - 1 - i).val) / (q - 1)` at `u`,
`-P ^ (s - i).val / (q - 1)` at `ū` and `0` at the other variables. The weight of `u` minus the
weight of `ū` lies in `[0, 3 / 2]`. -/
lemma defectWeight_sub_mem_Icc (T : FrobeniusCycle N W R) {i : ZMod N} {a a' : Fin k} (s : ZMod N)
    (ha : a ≠ a') :
    T.defectWeight i a a' (T.rootVar a a' s) - T.defectWeight i a a' (T.rootVar a' a s) ∈
      Set.Icc 0 (3 / 2) := by
  have q_sub_one_pos : (0 : ℝ) < T.q - 1 := sub_pos.2 T.one_lt_q
  have h_ne : T.rootVar a a' s ≠ T.rootVar a' a s := by grind [rootVar]
  have h_diff :
      T.defectWeight i a a' (T.rootVar a a' s) - T.defectWeight i a a' (T.rootVar a' a s) =
        (T.P ^ (1 + (s - 1 - i).val) + T.P ^ (s - i).val) / (T.q - 1) := by
    simp only [defectWeight, rootVar_snd, ite_true, ite_eq_right h_ne, ite_eq_right h_ne.symm]
    ring
  have h_first : (T.P : ℝ) ^ (1 + (s - 1 - i).val) ≤ T.q :=
    mod_cast Nat.pow_le_pow_right (pow_pos T.prime.pos _) (by linarith [(s - 1 - i).val_lt])
  have h_second : (5 * T.P ^ (s - i).val : ℝ) ≤ T.q := mod_cast T.five_mul_P_pow_le_q (s - i)
  rw [h_diff]
  exact ⟨by positivity, (div_le_iff₀ q_sub_one_pos).2 (by linarith [T.five_le_q])⟩

end FrobeniusCycle

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.Depth
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.RootAt.frobPower_letter _root_.GRHReadable.New.FrobeniusCycle.RootAt.merge_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.merge_varY _root_.GRHReadable.New.FrobeniusCycle.RootAt.poleOrder_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.poleOrder_varY _root_.GRHReadable.New.FrobeniusCycle.RootAt.sign_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.sign_varY_letter _root_.GRHReadable.New.FrobeniusCycle.RootAt.swapVar_snd _root_.GRHReadable.New.FrobeniusCycle.RootAt.swapVar_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.swapVar_varY _root_.GRHReadable.New.FrobeniusCycle.RootAt.varX_ne_varY _root_.GRHReadable.New.FrobeniusCycle.RootAt.varX_snd _root_.GRHReadable.New.FrobeniusCycle.RootAt.varY_inj _root_.GRHReadable.New.FrobeniusCycle.RootAt.varY_ne_varX _root_.GRHReadable.New.FrobeniusCycle.RootAt.varY_snd _root_.GRHReadable.New.FrobeniusCycle.RootAt.zeroOrder_varX _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Few forms have only deep translates

Let `T` be a Frobenius cycle over a field `K` of characteristic `p`. The space
`New.FrobeniusCycle.deepForms` consists of the forms all of whose translates have only monomials of
depth at least `δ`. Such a form vanishes to order `δ` at many points, which are cut out by equations
with small leading powers, so it has a monomial of large weighted degree. The sum of the weighted
degrees of all monomials therefore bounds the sum of the dimensions of these spaces. With
`New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`, the bound leads to the theorem on
elementary divisors, `New.FrobeniusCycle.elementary_divisors`.

Notions from other files:
* `New.FrobeniusCycle N W K`: a prime `p` with a power `P`, ring maps `embedding s : W → K` for the
  letters `s` in `ZMod N`, which are alternately even and odd, and a residue field of `W` with
  `q = P ^ N` elements.
* `New.FrobeniusCycle.deepIndicator`: the indicator of the variables `(b, s)` that are deep for `r`,
  that is, `s` is even and `r ≤ b`, or `s` is odd and `b < r`.
* `New.Exponents N k n`, `New.polyOfCoeffs`: the exponents of the monomials in the variables
  `(b, s)` of degree `n` in each letter, and the polynomial with given coefficients at them.
* `New.FrobeniusCycle.polyAction`: the action of `GL_k(W)` on polynomials in the variables `(b, s)`.

## Main definitions and results

* `New.FrobeniusCycle.entryRow`, `New.FrobeniusCycle.entryCol`: for `k = 2 r + m`, the row `< r` and
  the column `≥ r` of the position in a `k × k` matrix named by `t` in `Fin r × Fin (m + 1)`.
* `New.FrobeniusCycle.entryFormValue`: the point attached to residues `y t` at the positions. Its
  coordinates are linear forms in lifts of the `y t`, with coefficients
  `New.FrobeniusCycle.entryCoeff`, each zero or a variable up to sign.
* `New.FrobeniusCycle.exists_le_weight_of_mem_deepForms`: a non-zero form in
  `New.FrobeniusCycle.deepForms` has a monomial of large weight.
* `New.FrobeniusCycle.sum_finrank_deepForms_le`: the dimensions of the spaces of forms all of whose
  translates have depth at least `1, 2, …, M` add up to at most `New.FrobeniusCycle.divisorConstant`
  times the number of exponents.

## Relation to the literature

See `New.UpperBound.ElementaryDivisors.DefectCount` for related work.
-/

noncomputable section

/-! ## Deep forms have a monomial of large weight -/

namespace New.FrobeniusCycle

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Finsupp _root_.IsLocalRing _root_.Fintype _root_.GRHReadable.Ideal _root_.Ideal

section DeepForms

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

theorem deepIndicator_eq_zero_or_eq_one (r : ℕ) (v : Fin k × ZMod N) :
    T.deepIndicator r v = 0 ∨ T.deepIndicator r v = 1 :=
  (ite_eq_or_eq _ 1 0).symm

/-- For every `r` and every index `b`, the variable `(b, s)` is deep for half of the letters `s` in
`ZMod N`: even and odd letters (`T.isEven`) alternate, and `T.deepIndicator r (b, s)` is `1` if `s`
is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise. -/
theorem sum_deepIndicator [NeZero N]
    (r : ℕ) (b : Fin k) : ∑ s : ZMod N, T.deepIndicator r (b, s) = N / 2 := by
  -- Shifting `s` by one swaps deep and shallow, so twice the sum is `N`.
  have h_pair (s : ZMod N) : T.deepIndicator r (b, s + 1) + T.deepIndicator r (b, s) = 1 := by
    cases h_even : T.isEven s <;> by_cases hb : r ≤ b <;>
      simp [deepIndicator, T.isEven_succ, h_even, hb]
  have h_shift : ∑ s : ZMod N, T.deepIndicator r (b, s + 1) = ∑ s, T.deepIndicator r (b, s) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun s ↦ T.deepIndicator r (b, s)
  have h_twice : ∑ s : ZMod N, (T.deepIndicator r (b, s + 1) + T.deepIndicator r (b, s)) = N := by
    simp [h_pair]
  simp only [sum_add_distrib, h_shift] at h_twice
  lia

/-- Even and odd letters alternate, so for every `b` the letter `i - j` is even for one of
`j = 2 b` and `j = 2 b + 1`. -/
theorem exists_div_two_eq_and_isEven_sub (i : ZMod N) (b : ℕ) :
    ∃ j : ℕ, j / 2 = b ∧ T.isEven (i - j) := by
  have h_succ : T.isEven (i - (2 * b : ℕ)) = !T.isEven (i - (2 * b + 1 : ℕ)) := by
    rw [← T.isEven_succ, Nat.cast_succ, sub_add_eq_sub_sub, sub_add_cancel]
  cases h_even : T.isEven (i - (2 * b : ℕ))
  · exact ⟨2 * b + 1, by lia, by rwa [h_even, eq_comm, Bool.not_eq_false'] at h_succ⟩
  · exact ⟨2 * b, by lia, h_even⟩

/-- Elements of the local ring `W` with the same image under the ring map `T.embedding s` to the
field `K` have the same residue. -/
theorem residue_eq_of_embedding_eq {s : ZMod N} {u v : W}
    (huv : T.embedding s u = T.embedding s v) :
    residue W u = residue W v := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact fun h_unit ↦ (h_unit.map (T.embedding s)).ne_zero (by rw [map_sub, huv, sub_self])

variable [NeZero N]

/-- The degree given to the variable `v = (b, s)` in the count of common zeros behind
`New.FrobeniusCycle.exists_le_weight_of_mem_deepForms`, a power of `P = T.P`: it is `P ^ (2 r)` if
`v` is deep for `r` (`T.deepIndicator r v = 1`) and `2 r ≤ b`, `P` if `v` is deep and `b < 2 r`, and
`1` if `v` is not deep. -/
def deepOrder (r : ℕ) (v : Fin k × ZMod N) : ℕ :=
  T.P ^ (T.deepIndicator r v * if 2 * r ≤ v.1 then 2 * r else 1)

/-- For `k = 2 r + m`, the product of the degrees `T.deepOrder r v` over all variables is at most
`q ^ (r (m + 1))`, the number of families of `r (m + 1)` residues of `W`, whose residue field has
`q = T.q = P ^ N` elements. -/
theorem prod_deepOrder_le {r m : ℕ} (hm : 2 * r + m = k) :
    ∏ v : Fin k × ZMod N, T.deepOrder r v ≤ T.q ^ (r * (m + 1)) := by
  subst hm
  -- Each index `b` has `N / 2` deep variables; `2 r` indices are below `2 r`, and `m` are not.
  have h_sum : ∑ v : Fin (2 * r + m) × ZMod N,
      (T.deepIndicator r v * if 2 * r ≤ v.1 then 2 * r else 1) =
        2 * r * (N / 2) + m * (N / 2 * (2 * r)) := by
    rw [sum_prod_type, Fin.sum_univ_add]
    simp [← Finset.sum_mul, sum_deepIndicator, Nat.not_le_of_lt (Fin.is_lt _)]
  calc ∏ v : Fin (2 * r + m) × ZMod N, T.deepOrder r v
      = T.P ^ (N / 2 * 2 * (r * (m + 1))) := by
        simp only [deepOrder, prod_pow_eq_pow_sum, h_sum]
        ring
    _ ≤ T.P ^ (N * (r * (m + 1))) := by
        gcongr
        exacts [mod_cast T.one_lt_P.le, N.div_mul_le_self 2]
    _ = T.q ^ (r * (m + 1)) := by rw [q, pow_mul T.P]

/-- If `F` lies in `T.deepForms k n r τ`, the coefficient of its translate by `g` (the matrix of `g`
on coefficient vectors is `T.letterRep n g`) vanishes at every monomial `β` whose degree in the
variables that are deep for `r` is below `τ`. -/
theorem letterRep_mulVec_eq_zero_of_mem_deepForms {n r τ : ℕ} {F : Exponents N k n → K}
    (hF : F ∈ T.deepForms k n r τ) (g : GL (Fin k) W) {β : Exponents N k n}
    (hβ : T.depth k n r β < τ) : (T.letterRep n g *ᵥ F) β = 0 := by
  -- With a single block, the Levi subgroup is all of `GL_k(W)`.
  exact Ideal.mem_bot.1 (hF g (fun i j hij ↦ absurd rfl hij) β hβ)

/-- Let `F` lie in `T.deepForms k n r τ`. If a ring map `ψ` sends the translates by `g⁻¹` of the
deep variables into an ideal `𝔪`, then it sends the form with coefficients `F` into `𝔪 ^ τ`. -/
theorem map_polyOfCoeffs_mem_pow_of_mem_deepForms {n r τ : ℕ} {F : Exponents N k n → K}
    (hF : F ∈ T.deepForms k n r τ) {L : Type} [CommRing L]
    (ψ : MvPolynomial (Fin k × ZMod N) K →+* L) (𝔪 : Ideal L) (g : GL (Fin k) W)
    (h_var : ∀ v : Fin k × ZMod N, ψ (T.polyAction g⁻¹ (X v)) ∈ 𝔪 ^ T.deepIndicator r v) :
    ψ (polyOfCoeffs F) ∈ 𝔪 ^ τ := by
  -- `F` is the translate by `g⁻¹` of its translate `G` by `g`, whose monomials are deep.
  let G : Exponents N k n → K := T.letterRep n g *ᵥ F
  have hF_eq : F = T.letterRep n g⁻¹ *ᵥ G := by simp [G, ← map_mul]
  have h_expand : ψ (polyOfCoeffs F) = ∑ β : Exponents N k n,
      ψ (C (G β)) * ∏ v : Fin k × ZMod N, ψ (T.polyAction g⁻¹ (X v)) ^ exponentOf β v := by
    rw [hF_eq, ← polyAction_polyOfCoeffs]
    simp [polyOfCoeffs, monomial_eq]
  rw [h_expand]
  refine sum_mem fun β _ ↦ ?_
  obtain h_deep | h_shallow := le_or_gt τ (T.depth k n r β)
  · have h_pow : 𝔪 ^ T.depth k n r β =
        ∏ v : Fin k × ZMod N, (𝔪 ^ T.deepIndicator r v) ^ exponentOf β v := by
      simp [depth, weight_eq_sum, ← prod_pow_eq_pow_sum, pow_mul']
    refine pow_le_pow_right h_deep (mul_mem_left _ _ ?_)
    rw [h_pow]
    exact prod_mem_prod fun v _ ↦ pow_mem_pow (h_var v) _
  · simp [show G β = 0 from T.letterRep_mulVec_eq_zero_of_mem_deepForms hF g h_shallow]

/-- For a ring map `x` from the polynomials to `L`, the ring map to polynomials over `L` that keeps
the variables that are deep for `r` and sends the constants and the other variables to their images
under `x`. -/
def specializeShallow {L : Type} [CommRing L] (r : ℕ) (x : MvPolynomial (Fin k × ZMod N) K →+* L) :
    MvPolynomial (Fin k × ZMod N) K →+* MvPolynomial (Fin k × ZMod N) L :=
  eval₂Hom (C.comp (x.comp C)) fun v : Fin k × ZMod N ↦
    if T.deepIndicator r v = 0 then C (x (X v)) else X v

omit [NeZero N] in
/-- If `x` is injective, so is `T.specializeShallow r x`. This is the ring map that keeps the
variables deep for `r` and reads the constants and the other variables in `L` through `x`. A
variable `X (b, s)` is deep for `r` if `T.isEven s` and `r ≤ b`, or if `s` is odd and `b < r`. -/
theorem specializeShallow_injective {L : Type} [CommRing L] (r : ℕ)
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) :
    Function.Injective (T.specializeShallow r x) := by
  have h_factor : x = (eval (x ∘ X)).comp (T.specializeShallow r x) := by
    ext <;> simp [specializeShallow, apply_ite]
  rw [h_factor, RingHom.coe_comp] at hx
  exact hx.of_comp

/-- If `x` is injective, the ring map `T.specializeShallow r x` does not send the polynomial with
coefficients `F ≠ 0` to zero. -/
theorem specializeShallow_polyOfCoeffs_ne_zero {L : Type} [CommRing L] {n : ℕ} (r : ℕ)
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x)
    {F : Exponents N k n → K} (hF_ne : F ≠ 0) : T.specializeShallow r x (polyOfCoeffs F) ≠ 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : Exponents N k n, F β ≠ 0 := Function.ne_iff.1 hF_ne
  have h_coeff : (polyOfCoeffs F).coeff (exponentOf β) = F β := by
    simp [polyOfCoeffs, coeff_sum, coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
  rw [map_ne_zero_iff _ (T.specializeShallow_injective r hx), MvPolynomial.ne_zero_iff]
  exact ⟨exponentOf β, h_coeff.trans_ne hβ⟩

/-- The ring map `T.specializeShallow r x` keeps the deep variables and reads the others in `L`
through `x`. Each monomial `α` of its value at the polynomial with coefficients `F` is the deep part
(the exponents at the variables with `T.deepIndicator r v ≠ 0`) of the exponent vector
`exponentOf β` of a monomial `β` with `F β ≠ 0`. -/
theorem exists_eq_of_mem_support_specializeShallow {L : Type} [CommRing L] {n r : ℕ}
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} {F : Exponents N k n → K}
    {α : Fin k × ZMod N →₀ ℕ} (hα : α ∈ (T.specializeShallow r x (polyOfCoeffs F)).support) :
    ∃ β : Exponents N k n, F β ≠ 0 ∧
      ∀ v : Fin k × ZMod N, α v = if T.deepIndicator r v = 0 then 0 else exponentOf β v := by
  let deep : Finset (Fin k × ZMod N) := {v | ¬T.deepIndicator r v = 0}
  let deepPart (β : Exponents N k n) : Fin k × ZMod N →₀ ℕ :=
    Finsupp.indicator deep fun v _ ↦ exponentOf β v
  let c (β : Exponents N k n) : L :=
    x (C (F β)) * x (∏ v with T.deepIndicator r v = 0, X v ^ exponentOf β v)
  have h_expand : T.specializeShallow r x (polyOfCoeffs F) =
      ∑ β : Exponents N k n, C (c β) * ∏ v ∈ deep, X v ^ exponentOf β v := by
    simp [polyOfCoeffs, specializeShallow, prod_fintype, prod_ite, c, deep, mul_assoc]
  have h_coeff : ∑ β : Exponents N k n, (if α = deepPart β then c β else 0) ≠ 0 := by
    simpa [h_expand, coeff_sum, coeff_prod_X_pow] using hα
  obtain ⟨β, h_eq, hc⟩ : ∃ β : Exponents N k n, α = deepPart β ∧ c β ≠ 0 := by
    simpa using exists_ne_zero_of_sum_ne_zero h_coeff
  exact ⟨β, fun h_zero ↦ by simp [c, h_zero] at hc,
    fun v ↦ by simp [h_eq, deepPart, deep, Finsupp.indicator_apply]⟩

/-- Let the variable `v u b` determine `b`, and let the exponents `e u` be positive and distinct.
The determinant of the matrix of the powers `X (v u b) ^ e u` is a signed sum of distinct
monomials, so it is not zero. -/
lemma _root_.GRHReadable.New.det_X_pow_ne_zero {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Nontrivial R] {v : ι → ι → σ} (hv_index : ∀ u u' b b' : ι, v u b = v u' b' → b = b')
    {e : ι → ℕ} (he_inj : Function.Injective e) (he_pos : ∀ u : ι, e u ≠ 0) :
    (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det ≠ 0 := by
  classical
  -- `d π` is the exponent of the monomial of the permutation `π`.
  let d (π : Equiv.Perm ι) : σ →₀ ℕ := ∑ b : ι, Finsupp.single (v (π b) b) (e (π b))
  have d_apply (π : Equiv.Perm ι) (b : ι) :
      d π (v b b) = if v (π b) b = v b b then e (π b) else 0 := by
    simp only [d, Finsupp.finsetSum_apply, Finsupp.single_apply]
    exact Finset.sum_eq_single b (fun b' _ hb' ↦ ite_eq_right (mt (hv_index (π b') b b' b) hb'))
      (by simp)
  have h_distinct (π : Equiv.Perm ι) (hπ : d π = d 1) : π = 1 := by
    ext b
    have h_exponent : (if v (π b) b = v b b then e (π b) else 0) = e b := by
      simpa [d_apply] using DFunLike.congr_fun hπ (v b b)
    grind [he_inj.eq_iff]
  have h_coeff : (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det.coeff (d 1) = 1 := by
    have h_expand : (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det =
        ∑ π : Equiv.Perm ι, π.sign • monomial (d π) 1 := by
      simp [det_apply, d, X_pow_eq_monomial, monomial_sum_one]
    rw [h_expand, coeff_sum, Finset.sum_eq_single 1 (fun π _ hπ ↦ by
      simp [coeff_monomial, mt (h_distinct π) hπ]) (by simp)]
    simp
  exact fun h_zero ↦ by simp [h_zero] at h_coeff

end DeepForms

section Points

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

/-!
The pairs in `Fin r × Fin (m + 1)` name the positions where a `k × k` matrix `A` over `W` may have
non-zero entries.
-/

/-- For `k = 2 r + m`, the pair `t = (a, l)` with `a < r` and `l ≤ m` names a position of a `k × k`
matrix in the row `a`. -/
def entryRow {r m : ℕ} (hm : 2 * r + m = k) (t : Fin r × Fin (m + 1)) : Fin k := ⟨t.1, by lia⟩

/-- For `k = 2 r + m`, the pair `t = (a, l)` names a position of a `k × k` matrix in the column
`a + r` if `l = 0`, and in the column `k - l ≥ 2 r` otherwise. -/
def entryCol {r m : ℕ} (hm : 2 * r + m = k) (t : Fin r × Fin (m + 1)) : Fin k :=
  ⟨if t.2 = 0 then t.1 + r else k - t.2, by lia⟩

/-- Let the position `t = (a, l)` lie in the row `a` and the column `c`, which is `a + r` if
`l = 0` and `k - l` otherwise
(`entryRow`, `entryCol`), and let `s` be the letter (second component) of `v`. This polynomial is
`X (a, s)` if `s` is even and `v = (c, s)`, it is `-X (c, s)` if `s` is odd and `v = (a, s)`, and it
is `0` otherwise; `T.rootVar` picks the index by the parity of `s`. For a matrix `A` over `W`
supported on the positions, the translate of `X v` by `(1 + A)⁻¹` is `X v` minus a linear form in
the entries of `ι_s(A)`, where `ι_s = T.embedding s`, and this is its coefficient at `t`. -/
noncomputable def entryCoeff {r m : ℕ} (hm : 2 * r + m = k) (v : Fin k × ZMod N)
    (t : Fin r × Fin (m + 1)) : MvPolynomial (Fin k × ZMod N) K :=
  (if T.rootVar (entryRow hm t) (entryCol hm t) v.2 = v then
    X (T.rootVar (entryCol hm t) (entryRow hm t) v.2) else 0) * if T.isEven v.2 then 1 else -1

/-- The span over `L` of the vectors `t ↦ x (T.entryCoeff hm v t) ^ P ^ j`, for the variables
`v = (b, s)` and the `j` with `s + j = i` and `P ^ j < T.deepOrder r v`. Let `A` be a matrix over
`W` supported on the positions `t`, and `ι_s = T.embedding s`. In characteristic `p`, the `P ^ j`-th
power of the linear form with coefficients `T.entryCoeff hm v` in the entries of `ι_s(A)` is a
linear form in the entries of `ι_i(A)`, and such a vector holds its coefficients, read in `L`
through `x`. -/
noncomputable def lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    (x : MvPolynomial (Fin k × ZMod N) K →+* L) (i : ZMod N) :
    Submodule L (Fin r × Fin (m + 1) → L) :=
  .span L {u : Fin r × Fin (m + 1) → L | ∃ (v : Fin k × ZMod N) (j : ℕ),
    v.2 + j = i ∧ T.P ^ j < T.deepOrder r v ∧ (x ∘ T.entryCoeff hm v) ^ T.P ^ j = u}

/-- If `x` embeds the polynomials over `K` in a field `L` and `l ≠ 0`, the space
`T.lowPowerForms hm x i` contains the unit vector at `(b, l)`. -/
lemma single_mem_lowPowerForms_of_ne_zero {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (b : Fin r) {l : Fin (m + 1)} (hl : l ≠ 0) : Pi.single (b, l) 1 ∈ T.lowPowerForms hm x i := by
  -- The positions `(b', l)` give an `r × r` system, with one equation for each of the `r` integers
  -- `j = J u < 2 r` such that the letter `i - j` is even.
  choose J hJ_div hJ_even using T.exists_div_two_eq_and_isEven_sub i
  have hP : 1 < T.P := mod_cast T.one_lt_P
  -- The matrix of the system is invertible over `L`, so `Pi.single b 1` is in its row span.
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin k × ZMod N) K) :=
    of fun u b' ↦ X (entryRow hm (b', l), i - J u) ^ T.P ^ J u
  have h_det : M.det ≠ 0 := by
    have h_inj : Function.Injective fun u : Fin r ↦ T.P ^ J u := fun u u' h_eq ↦
      Fin.ext (by rw [← hJ_div u, Nat.pow_right_injective hP h_eq, hJ_div u'])
    refine det_X_pow_ne_zero (fun u u' b₁ b₂ h_var ↦ ?_) h_inj fun u ↦ by positivity
    simpa [entryRow, Fin.ext_iff] using congrArg Prod.fst h_var
  have h_unit : IsUnit (x.mapMatrix M) := by
    rw [isUnit_iff_isUnit_det, ← x.map_det]
    exact ((map_ne_zero_iff x hx).2 h_det).isUnit
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → L, μ ᵥ* x.mapMatrix M = Pi.single b 1 :=
    vecMul_surjective_iff_isUnit.2 h_unit _
  let row (u : Fin r) : Fin r × Fin (m + 1) → L :=
    (x ∘ T.entryCoeff hm (entryCol hm (b, l), i - J u)) ^ T.P ^ J u
  have row_mem (u : Fin r) : row u ∈ T.lowPowerForms hm x i := by
    have h_col : 2 * r ≤ entryCol hm (b, l) := by grind [entryCol]
    have h_order : T.deepOrder r (entryCol hm (b, l), i - J u) = T.P ^ (2 * r) := by
      simp [deepOrder, deepIndicator, hJ_even, h_col, show r ≤ entryCol hm (b, l) by lia]
    refine Submodule.subset_span ⟨(entryCol hm (b, l), i - J u), J u, by simp, ?_, rfl⟩
    rw [h_order]
    exact Nat.pow_lt_pow_right hP (by grind [hJ_div u])
  have row_apply (u : Fin r) (t : Fin r × Fin (m + 1)) :
      row u t = if t.2 = l then x (M u t.1) else 0 := by
    have h_same_col : entryCol hm t = entryCol hm (b, l) ↔ t.2 = l := by grind [entryCol]
    split_ifs with ht <;>
      simp [row, entryCoeff, M, rootVar, hJ_even, h_same_col, ht, entryRow, T.prime.ne_zero]
  have h_comb : Pi.single (b, l) 1 = ∑ u : Fin r, μ u • row u := by
    ext ⟨b', l'⟩
    by_cases hl' : l' = l
    · simpa [row_apply, hl', vecMul, dotProduct, Pi.single_apply] using (congrFun hμ b').symm
    · simp [row_apply, hl']
  rw [h_comb]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (row_mem u)

/-- If `x` embeds the polynomials over `K` in a field `L`, the space `T.lowPowerForms hm x i`
contains the unit vector at `(b, 0)`. -/
lemma single_zero_mem_lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (b : Fin r) : Pi.single (b, 0) 1 ∈ T.lowPowerForms hm x i := by
  -- Take `j = 0` and one deep variable `v` of the letter `i`: its vector is non-zero at `(b, 0)`,
  -- and its other non-zero entries lie at positions `(b', l)` with `l ≠ 0`.
  let v : Fin k × ZMod N := T.rootVar (entryRow hm (b, 0)) (entryCol hm (b, 0)) i
  let row : Fin r × Fin (m + 1) → L := x ∘ T.entryCoeff hm v
  have row_mem : row ∈ T.lowPowerForms hm x i := by
    have h_deep : T.deepIndicator r v = 1 := by grind [deepIndicator, rootVar, entryRow, entryCol]
    refine Submodule.subset_span ⟨v, 0, by simp [v], ?_, by simp [row]⟩
    rw [deepOrder, h_deep, one_mul]
    exact Nat.pow_lt_pow_right (mod_cast T.one_lt_P) (by grind [b.pos])
  have h_pivot : row (b, 0) ≠ 0 := by
    cases h_even : T.isEven i <;> simp [row, entryCoeff, v, h_even, map_eq_zero_iff x hx]
  have h_other (b' : Fin r) (hb' : b' ≠ b) : row (b', 0) = 0 := by
    suffices h_var : T.rootVar (entryRow hm (b', 0)) (entryCol hm (b', 0)) v.2 ≠ v by
      simp [row, entryCoeff, h_var]
    grind [rootVar, entryRow, entryCol]
  have h_solve : row (b, 0) • (Pi.single (b, 0) 1 : Fin r × Fin (m + 1) → L) =
      row - ∑ t : Fin r × Fin (m + 1) with t.2 ≠ 0, row t • Pi.single t 1 := by
    ext ⟨b', l⟩
    obtain rfl | hl := eq_or_ne l 0
    · by_cases hb : b' = b <;> simp [hb, h_other, Pi.single_apply]
    · simp [hl, Pi.single_apply]
  rw [← Submodule.smul_mem_iff _ h_pivot, h_solve]
  refine sub_mem row_mem (Submodule.sum_mem _ fun ⟨b', l⟩ h_mem ↦ Submodule.smul_mem _ _ ?_)
  exact T.single_mem_lowPowerForms_of_ne_zero hm hx i b' (by simpa using h_mem)

/-- If `x` embeds the polynomials over `K` in a field `L`, the space `T.lowPowerForms hm x i`
contains every vector. -/
lemma mem_lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (u : Fin r × Fin (m + 1) → L) : u ∈ T.lowPowerForms hm x i := by
  rw [pi_eq_sum_univ' u]
  refine Submodule.sum_mem _ fun ⟨b, l⟩ _ ↦ Submodule.smul_mem _ _ ?_
  obtain rfl | hl := eq_or_ne l 0
  exacts [T.single_zero_mem_lowPowerForms hm hx i b,
    T.single_mem_lowPowerForms_of_ne_zero hm hx i b hl]

/-- The point attached to the matrix `A` whose entries `(y t).out` at the positions `t` lift the
residues `y t`: its coordinate `v = (b, s)` is the linear form with coefficients `T.entryCoeff hm v`
in the entries of `ι_s(A)`, where `ι_s = T.embedding s`, read in `L` through `x`. -/
noncomputable def entryFormValue {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    (x : MvPolynomial (Fin k × ZMod N) K →+* L) (y : Fin r × Fin (m + 1) → ResidueField W)
    (v : Fin k × ZMod N) : L :=
  (fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding v.2 (y t).out))) ⬝ᵥ x ∘ T.entryCoeff hm v

/-- In characteristic `p`, raising a coordinate of the point `T.entryFormValue hm x y` to the power
`P ^ j` raises its coefficients to that power and moves its letter `s` to `s + j`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`. For `k = 2 r + m`, a pair `t = (a, l)` in
`Fin r × Fin (m + 1)` names the position of a `k × k` matrix in the row `a` and the column `a + r`
if `l = 0` and `k - l` otherwise. -/
lemma entryFormValue_pow {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} [CharP K T.p] [CharP L T.p]
    (y : Fin r × Fin (m + 1) → ResidueField W) (v : Fin k × ZMod N) (j : ℕ) :
    T.entryFormValue hm x y v ^ T.P ^ j =
      (x ∘ T.entryCoeff hm v) ^ T.P ^ j ⬝ᵥ
        fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding (v.2 + j) (y t).out)) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  have h_frob (u : W) : T.embedding (v.2 + j) u = T.embedding v.2 u ^ T.P ^ j := by
    simpa [CharP.cast_eq_zero, sub_eq_zero] using T.frobenius_pow_congr j v.2 u
  -- `T.P ^ j` is a power of `p`, so raising to it commutes with the sum and with the products.
  rw [entryFormValue, dotProduct_comm, dotProduct, ← pow_mul, sum_pow_char_pow]
  simp [dotProduct, pow_mul, mul_pow, h_frob]

/-- There is `g` in `GL_k(W)` such that the ring map `T.specializeShallow r x`, which keeps the deep
variables and reads the constants and the other variables in `L` through `x`, sends the translate by
`g⁻¹` of each deep variable `X v` to `X v - z v`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`. An element `g` of `GL_k(W)` translates polynomials by the
substitution `T.polyAction g`, which sends `X (b, s)` to `∑ c, g_s c b * X (c, s)`, where `g_s` is
`ι_s` applied to the entries of `g` for even `s` and of its inverse transpose for odd `s`.

For `k = 2 r + m`, a pair `t = (a, l)` in `Fin r × Fin (m + 1)` names the position of a `k × k`
matrix in the row `a` and the column `a + r` if `l = 0` and `k - l` otherwise. For residues `y t` of
`W` with lifts `(y t).out`, the point `z = T.entryFormValue hm x y` has the coordinate
`x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)` at `v = (b, s)`. -/
lemma exists_specializeShallow_polyAction_X_eq_sub [NeZero N]
    {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (y : Fin r × Fin (m + 1) → ResidueField W) :
    ∃ g : GL (Fin k) W, ∀ v : Fin k × ZMod N, T.deepIndicator r v ≠ 0 →
      T.specializeShallow r x (T.polyAction g⁻¹ (X v)) = X v - C (T.entryFormValue hm x y v) := by
  -- Take `g = 1 + A`, where `A` has the entry `(y t).out` at each position `t`.
  let A : Matrix (Fin k) (Fin k) W :=
    ∑ t : Fin r × Fin (m + 1), Matrix.single (entryRow hm t) (entryCol hm t) (y t).out
  have A_apply (a b : Fin k) : A a b = ∑ t : Fin r × Fin (m + 1),
      if entryRow hm t = a ∧ entryCol hm t = b then (y t).out else 0 := by
    simp [A, Matrix.sum_apply, Matrix.single]
  -- The positions lie in rows `< r` and columns `≥ r`, so `A ^ 2 = 0` and `1 - A` inverts `1 + A`.
  have h_row (t : Fin r × Fin (m + 1)) : entryRow hm t < r := by simp [entryRow]
  have h_col (t : Fin r × Fin (m + 1)) : r ≤ entryCol hm t := by grind [entryCol]
  have h_sq : A * A = 0 := by
    simp [A, univ.sum_mul_sum, fun t t' ↦ (Fin.lt_def.2 ((h_row t').trans_le (h_col t))).ne']
  let g : GL (Fin k) W :=
    ⟨1 + A, 1 - A, by simp [add_mul, mul_sub, h_sq], by simp [sub_mul, mul_add, h_sq]⟩
  have h_matrix (s : ZMod N) :
      T.letterMatrix s g⁻¹ = (if T.isEven s then 1 - A else 1 + Aᵀ).map (T.embedding s) := by
    simp [letterMatrix_apply, g]
  refine ⟨g, fun v hv ↦ ?_⟩
  have h_image : T.polyAction g⁻¹ (X v) =
      X v - ∑ t : Fin r × Fin (m + 1), C (T.embedding v.2 (y t).out) * T.entryCoeff hm v t := by
    have h_sum : ∑ t : Fin r × Fin (m + 1), C (T.embedding v.2 (y t).out) * T.entryCoeff hm v t =
        if T.isEven v.2 then ∑ b : Fin k, C (T.embedding v.2 (A b v.1)) * X (b, v.2)
          else -∑ b : Fin k, C (T.embedding v.2 (A v.1 b)) * X (b, v.2) := by
      cases h_even : T.isEven v.2 <;>
        simp [A_apply, entryCoeff, rootVar, h_even, univ.sum_mul, ite_and, Prod.ext_iff,
          Finset.sum_comm (α := Fin r × Fin (m + 1)), apply_ite (DFunLike.coe _)]
    rw [polyAction_X, h_matrix, h_sum]
    cases h_even : T.isEven v.2 <;>
      simp [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Matrix.one_apply,
        apply_ite (DFunLike.coe _)]
  -- The coefficients involve only variables that are not deep.
  have h_coeff (t : Fin r × Fin (m + 1)) :
      T.specializeShallow r x (T.entryCoeff hm v t) = C (x (T.entryCoeff hm v t)) := by
    have h_zero : T.deepIndicator r (T.rootVar (entryCol hm t) (entryRow hm t) v.2) = 0 := by
      cases h_even : T.isEven v.2 <;> simp [deepIndicator, rootVar, h_even, h_row t, h_col t]
    rw [entryCoeff]
    split_ifs <;> simp [specializeShallow, h_zero]
  have h_X : T.specializeShallow r x (X v) = X v := by simp [specializeShallow, hv]
  have h_C (a : K) : T.specializeShallow r x (C a) = C (x (C a)) := by simp [specializeShallow]
  simp [h_image, h_coeff, h_X, h_C, entryFormValue, dotProduct]

end Points

section Weight

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

/-- Suppose that for each `u` in `S` there are `v` and `e < o v` with `u ⬝ᵥ a y = z y v ^ e` for
all `y`. Then for each `u` in the span of `S` one polynomial has the value `u ⬝ᵥ a y` at `z y` for
all `y`, and its monomials have cost below `1`, where the variable `v` costs `1 / o v`. -/
lemma _root_.GRHReadable.New.exists_eval_eq_dotProduct_of_mem_span {σ I Y L : Type*} [Fintype I] [Field L]
    {o : σ → ℕ} {z : Y → σ → L} {a : Y → I → L} {S : Set (I → L)}
    (hS : ∀ u ∈ S, ∃ (v : σ) (e : ℕ), e < o v ∧ ∀ y : Y, u ⬝ᵥ a y = z y v ^ e) {u : I → L}
    (hu : u ∈ Submodule.span L S) :
    ∃ g : MvPolynomial σ L,
      (∀ α ∈ g.support, weight (fun v : σ ↦ (o v : ℝ))⁻¹ α < 1) ∧
      ∀ y : Y, eval (z y) g = u ⬝ᵥ a y := by
  classical
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, e, h_lt, h_eval⟩ := hS u hu
    refine ⟨X v ^ e, fun α hα ↦ ?_, fun y ↦ by rw [h_eval, map_pow, eval_X]⟩
    obtain rfl : Finsupp.single v e = α := by simpa [X_pow_eq_monomial] using hα
    have h_cast : (e : ℝ) < o v := Nat.cast_lt.2 h_lt
    calc weight (fun v : σ ↦ (o v : ℝ))⁻¹ (Finsupp.single v e) = e / o v := by
          simp [weight_single, div_eq_mul_inv]
      _ < 1 := (div_lt_one (h_cast.trans_le' e.cast_nonneg)).2 h_cast
  | zero => exact ⟨0, by simp, by simp⟩
  | add u u' _ _ ih ih' =>
    obtain ⟨g, hg_cost, hg_eval⟩ := ih
    obtain ⟨g', hg'_cost, hg'_eval⟩ := ih'
    refine ⟨g + g', fun α hα ↦ ?_, fun y ↦ by simp [hg_eval, hg'_eval]⟩
    exact (mem_union.1 (MvPolynomial.support_add hα)).elim (hg_cost α) (hg'_cost α)
  | smul s u _ ih =>
    obtain ⟨g, hg_cost, hg_eval⟩ := ih
    exact ⟨s • g, fun α hα ↦ hg_cost α (MvPolynomial.support_smul hα), fun y ↦ by simp [hg_eval]⟩

/-- Let `x` embed the polynomials over `K` in a field `L`, both fields of characteristic `p`. Each
linear form `∑ t, u t * x (C (ι_i (y t).out))` is the value at the point `z` of a polynomial that
does not depend on `y` and whose monomials cost less than `1`, where the variable `v` costs
`1 / T.deepOrder r v`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`.

For `k = 2 r + m`, a pair `t = (a, l)` in `Fin r × Fin (m + 1)` names the position of a `k × k`
matrix in the row `a` and the column `a + r` if `l = 0` and `k - l` otherwise. For residues `y t` of
`W` with lifts `(y t).out`, the point `z = T.entryFormValue hm x y` has the coordinate
`x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)` at `v = (b, s)`. -/
lemma exists_eval_entryFormValue_eq_dotProduct [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) (i : ZMod N) (u : Fin r × Fin (m + 1) → L) :
    ∃ g : MvPolynomial (Fin k × ZMod N) L,
      (∀ α ∈ g.support, weight (fun v : Fin k × ZMod N ↦ (T.deepOrder r v : ℝ))⁻¹ α < 1) ∧
      ∀ y : Fin r × Fin (m + 1) → ResidueField W, eval (T.entryFormValue hm x y) g =
        u ⬝ᵥ fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding i (y t).out)) := by
  refine exists_eval_eq_dotProduct_of_mem_span ?_ (T.mem_lowPowerForms hm hx i u)
  -- A generator is the entrywise power of the vector of some variable `v` by some small `P ^ j`.
  rintro _ ⟨v, j, rfl, (h_lt : T.P ^ j < T.deepOrder r v), rfl⟩
  exact ⟨v, T.P ^ j, h_lt, fun y ↦ (T.entryFormValue_pow hm y v j).symm⟩

/-- Let `x` embed the polynomials over `K` in a field `L`, both fields of characteristic `p`. For
each variable `v` there is a polynomial that does not depend on `y`, has the value
`z v ^ T.deepOrder r v` at the point `z`, and whose monomials cost less than `1`, where the variable
`w` costs `1 / T.deepOrder r w`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`.

For `k = 2 r + m`, a pair `t = (a, l)` in `Fin r × Fin (m + 1)` names the position of a `k × k`
matrix in the row `a` and the column `a + r` if `l = 0` and `k - l` otherwise. For residues `y t` of
`W` with lifts `(y t).out`, the point `z = T.entryFormValue hm x y` has the coordinate
`x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)` at `v = (b, s)`. -/
lemma exists_eval_entryFormValue_eq_pow_deepOrder [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) (v : Fin k × ZMod N) :
    ∃ g : MvPolynomial (Fin k × ZMod N) L,
      (∀ α ∈ g.support, weight (fun w : Fin k × ZMod N ↦ (T.deepOrder r w : ℝ))⁻¹ α < 1) ∧
      ∀ y : Fin r × Fin (m + 1) → ResidueField W,
        eval (T.entryFormValue hm x y) g = T.entryFormValue hm x y v ^ T.deepOrder r v := by
  -- `T.deepOrder r v` is a power `P ^ j`, so the value is a linear form in the `ι_i (y t).out`,
  -- where `i` is the letter of `v` plus `j`.
  let j : ℕ := T.deepIndicator r v * if 2 * r ≤ v.1 then 2 * r else 1
  have h_pow (y : Fin r × Fin (m + 1) → ResidueField W) :
      T.entryFormValue hm x y v ^ T.deepOrder r v =
        (x ∘ T.entryCoeff hm v) ^ T.P ^ j ⬝ᵥ fun t ↦ x (C (T.embedding (v.2 + j) (y t).out)) :=
    T.entryFormValue_pow hm y v j
  obtain ⟨g, hg_cost, hg_eval⟩ := T.exists_eval_entryFormValue_eq_dotProduct hm hx (v.2 + j) _
  exact ⟨g, hg_cost, fun y ↦ (hg_eval y).trans (h_pow y).symm⟩

/-- Let `x` embed the polynomials over `K` in a field `L`, both fields of characteristic `p`. Then
the point `z` determines the residues `y t`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`. For `k = 2 r + m`, a pair `t = (a, l)` in
`Fin r × Fin (m + 1)` names the position of a `k × k` matrix in the row `a` and the column `a + r`
if `l = 0` and `k - l` otherwise. For residues `y t` of `W` with lifts `(y t).out`, the point
`z = T.entryFormValue hm x y` has the coordinate `x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)`
at `v = (b, s)`. -/
lemma entryFormValue_injective [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) : Function.Injective (T.entryFormValue hm x) := by
  intro y y' h_point
  ext t
  -- The entry at `t` is the value of one polynomial at the point.
  obtain ⟨g, -, hg⟩ := T.exists_eval_entryFormValue_eq_dotProduct hm hx 0 (Pi.single t 1)
  have h_entry (y : Fin r × Fin (m + 1) → ResidueField W) :
      eval (T.entryFormValue hm x y) g = x (C (T.embedding 0 (y t).out)) := by simp [hg]
  have h_eq : T.embedding 0 (y t).out = T.embedding 0 (y' t).out :=
    C_injective (Fin k × ZMod N) K (hx (by rw [← h_entry, ← h_entry, h_point]))
  rw [← (y t).out_eq, ← (y' t).out_eq]
  exact T.residue_eq_of_embedding_eq h_eq

variable [NeZero N]

/-- If `F` lies in `T.deepForms k n r τ`, its form vanishes to order `τ` at the point `z` once
`T.specializeShallow r x` keeps the deep variables and reads the constants and the other variables
in `L` through `x`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`. The variable `X (b, s)`, of index `b < k` and letter `s`, is
deep for `r` if `s` is even and `r ≤ b`, or `s` is odd and `b < r`; `T.deepIndicator r` is the
indicator of these `(b, s)`. An element `g` of `GL_k(W)` translates polynomials by the substitution
`T.polyAction g`, which sends `X (b, s)` to `∑ c, g_s c b * X (c, s)`, where `g_s` is `ι_s` applied
to the entries of `g` for even `s` and of its inverse transpose for odd `s`. A function `F` on
`Exponents N k n` is the coefficient vector of the form `polyOfCoeffs F` over `K`, of degree `n` in
the `k` variables of each letter. It lies in `T.deepForms k n r τ` if all translates of the form
have only monomials of degree at least `τ` in the deep variables.

For `k = 2 r + m`, a pair `t = (a, l)` in `Fin r × Fin (m + 1)` names the position of a `k × k`
matrix in the row `a` and the column `c`, where `c = a + r` if `l = 0` and `c = k - l` otherwise.
The polynomial `T.entryCoeff hm v t` is `X (a, s)` if `v = (c, s)` with `s` even, `-X (c, s)` if
`v = (a, s)` with `s` odd, and `0` otherwise. For residues `y t` of `W` with lifts `(y t).out`, the
point `z = T.entryFormValue hm x y` has the coordinate
`x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)` at `v = (b, s)`. -/
lemma specializeShallow_polyOfCoeffs_mem_vanishingIdeal_pow {n r m τ : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] (x : MvPolynomial (Fin k × ZMod N) K →+* L)
    {F : Exponents N k n → K} (hF : F ∈ T.deepForms k n r τ)
    (y : Fin r × Fin (m + 1) → ResidueField W) :
    T.specializeShallow r x (polyOfCoeffs F) ∈ vanishingIdeal L {T.entryFormValue hm x y} ^ τ := by
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin k) W, ∀ v : Fin k × ZMod N, T.deepIndicator r v ≠ 0 →
      T.specializeShallow r x (T.polyAction g⁻¹ (X v)) = X v - C (T.entryFormValue hm x y v) :=
    T.exists_specializeShallow_polyAction_X_eq_sub hm y
  refine T.map_polyOfCoeffs_mem_pow_of_mem_deepForms hF _ _ g fun v ↦ ?_
  obtain h_shallow | h_deep := T.deepIndicator_eq_zero_or_eq_one r v
  · simp [h_shallow]
  · simp [hg v (h_deep.trans_ne one_ne_zero), h_deep]

/-- Let `K` have characteristic `p` and `2 r ≤ k`. A non-zero `F` in `T.deepForms k n r τ` has
`F β ≠ 0` for a monomial `β` of weight at least `τ`. The weight is the sum over the variables of the
exponent (`exponentOf β`) times `P ^ (-2 r)` for a deep variable with `2 r ≤ b`, `1 / P` for a deep
one with `b < 2 r`, and `0` for the others. -/
theorem exists_le_weight_of_mem_deepForms [CharP K T.p] {n r τ : ℕ}
    {F : Exponents N k n → K} (hk : 2 * r ≤ k)
    (hF : F ∈ T.deepForms k n r τ) (hF_ne : F ≠ 0) :
    ∃ β : Exponents N k n,
      F β ≠ 0 ∧
      τ ≤ (exponentOf β).weight fun v : Fin k × ZMod N ↦
          (T.deepIndicator r v / T.P ^ (if 2 * r ≤ v.1 then 2 * r else 1) : ℝ) := by
  -- Read `F` as a polynomial `f` in the deep variables over the field of rational functions. Each
  -- `1 + A`, with `A` in rows `< r` and columns `≥ r`, gives a zero of order `≥ τ`, and
  -- `exists_le_weight_of_mem_vanishingIdeal_pow` turns these zeros into a costly monomial. The
  -- variables that are not deep are carried along with degree `1`.
  have : Finite (ResidueField W) := T.finite_residueField
  have : Fintype (ResidueField W) := ofFinite (ResidueField W)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * r + m = k := hk.dest
  let L : Type := FractionRing (MvPolynomial (Fin k × ZMod N) K)
  let x : MvPolynomial (Fin k × ZMod N) K →+* L := algebraMap _ L
  have hx : Function.Injective x := IsFractionRing.injective _ _
  -- The variable `v` costs `1 / κ v`.
  let κ : Fin k × ZMod N → ℕ := T.deepOrder r
  have hκ (v : Fin k × ZMod N) : 0 < κ v := pow_pos (pow_pos T.prime.pos _) _
  let point : (Fin r × Fin (m + 1) → ResidueField W) → Fin k × ZMod N → L := T.entryFormValue hm x
  let cost : (Fin k × ZMod N →₀ ℕ) →+ ℝ := weight (fun v : Fin k × ZMod N ↦ (κ v : ℝ))⁻¹
  have h_eqs (v : Fin k × ZMod N) : ∃ g : MvPolynomial (Fin k × ZMod N) L,
      (∀ α ∈ g.support, cost α < 1) ∧ ∀ y, eval (point y) g = point y v ^ κ v :=
    T.exists_eval_entryFormValue_eq_pow_deepOrder hm hx v
  choose g hg_cost hg_eval using h_eqs
  have h_card : ∏ v, κ v ≤ Fintype.card (Fin r × Fin (m + 1) → ResidueField W) := by
    rw [card_fun, card_eq_nat_card, T.card_residueField]
    simpa [κ] using T.prod_deepOrder_le hm
  let f : MvPolynomial (Fin k × ZMod N) L := T.specializeShallow r x (polyOfCoeffs F)
  have h_ne : f ≠ 0 := T.specializeShallow_polyOfCoeffs_ne_zero r hx hF_ne
  have h_order (y : Fin r × Fin (m + 1) → ResidueField W) :
      f ∈ vanishingIdeal L {point y} ^ τ :=
    T.specializeShallow_polyOfCoeffs_mem_vanishingIdeal_pow hm x hF y
  obtain ⟨α, hα, h_cost⟩ : ∃ α ∈ f.support, τ ≤ cost α :=
    exists_le_weight_of_mem_vanishingIdeal_pow κ hκ point (T.entryFormValue_injective hm hx) h_card
      g hg_cost hg_eval τ f h_ne h_order
  obtain ⟨β, hβ, hαβ⟩ : ∃ β : Exponents N k n, F β ≠ 0 ∧
      ∀ v : Fin k × ZMod N, α v = if T.deepIndicator r v = 0 then 0 else exponentOf β v :=
    T.exists_eq_of_mem_support_specializeShallow hα
  -- `α` is the deep part of `exponentOf β`, so its cost is the weight of `β`.
  have h_term (v : Fin k × ZMod N) : (α v : ℝ) * (κ v : ℝ)⁻¹ =
      exponentOf β v * (T.deepIndicator r v / T.P ^ (if 2 * r ≤ v.1 then 2 * r else 1) : ℝ) := by
    obtain h_shallow | h_deep := T.deepIndicator_eq_zero_or_eq_one r v
    · simp [hαβ, h_shallow]
    · simp [hαβ, κ, deepOrder, h_deep]
  refine ⟨β, hβ, h_cost.trans_eq ?_⟩
  simp only [cost, weight_eq_sum, nsmul_eq_mul, Pi.inv_apply, h_term]

end Weight

end New.FrobeniusCycle

/-! ## Dimension counts for forms of large depth -/

section DepthCount

open _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Finsupp _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

/-- The number `N n (P ^ (-2 r) + r ^ 2 / (k P))`, for `N` letters, `k` variables and degree `n` in
each letter, the prime power `P = T.P`, and the index `r` at which deep and shallow variables change
places. In `New.FrobeniusCycle.sum_finrank_deepForms_le`, over a field of characteristic `p` and for
`0 < 2 r ≤ k`, it bounds, up to the factor of the number of exponents, the sum of the dimensions of
the spaces of forms all of whose translates are deep. -/
def New.FrobeniusCycle.divisorConstant {N : ℕ} {W R : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] (T : FrobeniusCycle N W R) (k n r : ℕ) : ℝ :=
  N * n * (1 / T.P ^ (2 * r) + r ^ 2 / (k * T.P))

/-- `T.divisorConstant k n r` depends on `T` only through `P`, so it is unchanged when the Frobenius
cycle is pushed forward along a ring map. -/
lemma New.FrobeniusCycle.divisorConstant_map {N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] [CommRing R'] (f : R →+* R') (T : FrobeniusCycle N W R) (k n r : ℕ) :
    (T.map f).divisorConstant k n r = T.divisorConstant k n r :=
  rfl

/-- By symmetry in the variables, the entry at any variable `x = (b, s)` has the mean `n / k` over
all exponents (`New.Exponents`: `N`-tuples of exponents of monomials of degree `n` in `k` variables,
read at `x` by `New.exponentOf`). -/
lemma New.mul_sum_exponentOf {N k : ℕ} [NeZero N] (n : ℕ) (x : Fin k × ZMod N) :
    k * ∑ β : Exponents N k n, (exponentOf β x : ℝ) =
      Fintype.card (Monomials (Fin k) n) ^ N * n := by
  -- Swapping two rows permutes the monomials.
  have h_symm (a b : Fin k) (s : ZMod N) : ∑ β : Exponents N k n, (exponentOf β (a, s) : ℝ) =
      ∑ β : Exponents N k n, (exponentOf β (b, s) : ℝ) := by
    let swapRows : Equiv.Perm (Monomials (Fin k) n) :=
      Equiv.Perm.subtypePerm (equivCongrLeft (Equiv.swap a b)).symm fun α ↦ by
        simp only [mem_finsuppAntidiag']
        simp
    have h_swap (β : Exponents N k n) : exponentOf (swapRows ∘ β) (a, s) = exponentOf β (b, s) := by
      simp [swapRows, exponentOf]
    rw [← swapRows.bijective.comp_left.sum_comp]
    simp only [h_swap]
  calc k * ∑ β : Exponents N k n, (exponentOf β x : ℝ)
      = ∑ b : Fin k, ∑ β : Exponents N k n, (exponentOf β (b, x.2) : ℝ) := by
        simp [h_symm _ x.1]
    _ = ∑ β : Exponents N k n, (n : ℝ) := by
        simp [Finset.sum_comm (γ := Fin k), exponentOf, ← cast_sum, ← degree_eq_sum,
          Monomials.degree_eq]
    _ = Fintype.card (Monomials (Fin k) n) ^ N * n := by simp

/-- If every nonzero vector of a subspace `S` of functions on `ι` is nonzero at some point of a
finite set `s`, then `dim S ≤ #s`. -/
lemma New.finrank_le_card_of_forall_exists_ne_zero {K ι : Type*} [Field K]
    {S : Submodule K (ι → K)} {s : Finset ι} (hS : ∀ F ∈ S, F ≠ 0 → ∃ β ∈ s, F β ≠ 0) :
    finrank K S ≤ #s := by
  rw [← Fintype.card_coe, ← finrank_fintype_fun_eq_card K]
  let res : S →ₗ[K] s → K := (LinearMap.funLeft K K ((↑) : s → ι)).domRestrict S
  refine res.finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero res).2 fun F hF ↦ Subtype.ext ?_)
  by_contra h_ne
  obtain ⟨β, hβ, h_value⟩ := hS F F.property h_ne
  exact h_value (by simpa [res] using congrFun hF ⟨β, hβ⟩)

variable {N k : ℕ} [NeZero N] {W K : Type} [CommRing W] [IsLocalRing W] [Field K]

/-- The variable `x = (b, s)` is deep if `s` is even and `r ≤ b`, or `s` is odd and `b < r`. Give a
deep variable the cost `1 / P ^ (2 r)` if `2 r ≤ b` and `1 / P` otherwise, and the other variables
the cost `0`. For `0 < 2 r ≤ k` the costs add up to at most `N (k / P ^ (2 r) + r ^ 2 / P)`. -/
lemma New.FrobeniusCycle.sum_deepIndicator_div_le (T : FrobeniusCycle N W K) {r : ℕ} (hr : 0 < r)
    (hk : 2 * r ≤ k) :
    ∑ x : Fin k × ZMod N, (T.deepIndicator r x / T.P ^ (if 2 * r ≤ x.1 then 2 * r else 1) : ℝ) ≤
      N * (k / T.P ^ (2 * r) + r ^ 2 / T.P) := by
  -- Each index `b` is deep in `N / 2` letters; at most `k` indices have `2 r ≤ b`, and `2 r`
  -- indices have `b < 2 r`.
  have h_row (b : Fin k) :
      ∑ s : ZMod N, (T.deepIndicator r (b, s) / T.P ^ (if 2 * r ≤ b.val then 2 * r else 1) : ℝ) =
        (N / 2 : ℕ) / T.P ^ (if 2 * r ≤ b.val then 2 * r else 1) := by
    rw [← T.sum_deepIndicator r b, cast_sum, Finset.sum_div]
  have hr_sq : (r : ℝ) ≤ r ^ 2 := mod_cast Nat.le_self_pow two_ne_zero r
  calc _ = #{b : Fin k | 2 * r ≤ b.val} * ((N / 2 : ℕ) / (T.P : ℝ) ^ (2 * r)) +
          2 * r * ((N / 2 : ℕ) / T.P) := by
        simp only [Fintype.sum_prod_type, h_row]
        simp [apply_ite, sum_ite, Fin.card_filter_val_lt, hk]
    _ ≤ k * (N / 2 / T.P ^ (2 * r)) + 2 * r * (N / 2 / T.P) := by
        grw [card_finset_fin_le, cast_div_le]
        norm_num
    _ = N * (k / T.P ^ (2 * r) / 2 + r / T.P) := by ring
    _ ≤ N * (k / T.P ^ (2 * r) + r ^ 2 / T.P) := by
        grw [← hr_sq, half_le_self (by positivity : (0 : ℝ) ≤ k / T.P ^ (2 * r))]

/-- Let `K` have characteristic `p` and `0 < 2 r ≤ k`. For every `M` the dimensions of the spaces
`T.deepForms k n r δ` for `1 ≤ δ ≤ M` add up to at most `T.divisorConstant k n r = N n (P ^ (-2
r) + r ^ 2 / (k P))` times the number of `N`-tuples of monomials of degree `n` in `k` variables. -/
lemma New.FrobeniusCycle.sum_finrank_deepForms_le (T : FrobeniusCycle N W K) [CharP K T.p] (n : ℕ)
    {r : ℕ} (hr : 0 < r) (hk : 2 * r ≤ k) (M : ℕ) :
    (∑ d ∈ range M, finrank K (T.deepForms k n r (d + 1)) : ℝ) ≤
      T.divisorConstant k n r * Fintype.card (Monomials (Fin k) n) ^ N := by
  -- Give a deep variable `x` (`T.deepIndicator r x = 1`) the cost `1 / P ^ (2 r)` or `1 / P`. A
  -- monomial of cost `t` is counted for at most `t` depths, and the mean cost is at most
  -- `T.divisorConstant k n r`.
  have hk_pos : (0 : ℝ) < k := cast_pos.2 (by lia)
  let c (x : Fin k × ZMod N) : ℝ :=
    T.deepIndicator r x / T.P ^ (if 2 * r ≤ x.1 then 2 * r else 1)
  let cost (β : Exponents N k n) : ℝ := (exponentOf β).weight c
  set total : ℝ := Fintype.card (Monomials (Fin k) n) ^ N
  have h_rank (d : ℕ) :
      finrank K (T.deepForms k n r (d + 1)) ≤ #{β : Exponents N k n | d < ⌊cost β⌋₊} := by
    refine finrank_le_card_of_forall_exists_ne_zero fun F hF hF_ne ↦ ?_
    obtain ⟨β, hβ, h_cost⟩ : ∃ β : Exponents N k n, F β ≠ 0 ∧ (d + 1 : ℕ) ≤ cost β :=
      T.exists_le_weight_of_mem_deepForms hk hF hF_ne
    exact ⟨β, mem_filter.2 ⟨mem_univ β, le_floor h_cost⟩, hβ⟩
  have h_count (β : Exponents N k n) : (#{d ∈ range M | d < ⌊cost β⌋₊} : ℝ) ≤ cost β := by
    have h_nonneg : 0 ≤ cost β := by
      simp only [cost, weight_eq_sum]
      positivity
    have h_subset : {d ∈ range M | d < ⌊cost β⌋₊} ⊆ range ⌊cost β⌋₊ := by grind
    exact (cast_le.2 ((card_le_card h_subset).trans_eq (card_range _))).trans (floor_le h_nonneg)
  have h_mean (x : Fin k × ZMod N) :
      ∑ β : Exponents N k n, (exponentOf β x : ℝ) = total * n / k := by
    rw [eq_div_iff hk_pos.ne', mul_comm, mul_sum_exponentOf]
  calc (∑ d ∈ range M, finrank K (T.deepForms k n r (d + 1)) : ℝ)
      ≤ ∑ d ∈ range M, (#{β : Exponents N k n | d < ⌊cost β⌋₊} : ℝ) :=
        sum_le_sum fun d _ ↦ cast_le.2 (h_rank d)
    _ = ∑ β : Exponents N k n, (#{d ∈ range M | d < ⌊cost β⌋₊} : ℝ) := by
        simp only [card_filter, cast_sum, Finset.sum_comm (s := range M)]
    _ ≤ ∑ β : Exponents N k n, cost β := sum_le_sum fun β _ ↦ h_count β
    _ = total * n / k * ∑ x : Fin k × ZMod N, c x := by
        simp only [cost, weight_eq_sum, nsmul_eq_mul, Finset.sum_comm (γ := Exponents N k n),
          ← Finset.sum_mul, h_mean, ← Finset.mul_sum]
    _ ≤ total * n / k * (N * (k / T.P ^ (2 * r) + r ^ 2 / T.P)) := by
        grw [T.sum_deepIndicator_div_le hr hk]
    _ = T.divisorConstant k n r * total := by
        rw [divisorConstant]
        field

end DepthCount

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.RootLemma
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.Finsupp _root_.SetLike _root_.GRHReadable.Nat _root_.Nat _root_.Ideal.Quotient _root_.GRHReadable.New.IsRealFiltration _root_.GRHReadable.AddSubgroup _root_.AddSubgroup

section Filtration

variable {σ : Type*} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {w : R} {t : ℝ}

/-- Substitution respects weights. Let `G` be a filtration of the `R`-algebra `A` such that the
algebra map sends `F t` into `G t`, and let `f` lie in the level `t` of the Gauss filtration for
`F` and the weights `c` of the variables. Let `χ`, `ψ` be substitutions with `χ X_i` in `G (c i)`
and `ψ X_i - χ X_i` in `G (c i + 1 / 20)`. Then `ψ f` lies in `G t` and `ψ f - χ f` in
`G (t + 1 / 20)`. -/
lemma algHom_sub_mem_of_mem_gaussFiltration (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + 20⁻¹) := by
  classical
  -- Induction on `f`: degrees in the filtration add in products, so a gain of `20⁻¹` on one
  -- factor is a gain of `20⁻¹` on the product.
  induction f using induction_on'' generalizing t with
  | C x => simpa using hF (hf 0)
  | monomial_add α x f hα _ ih_f ih_monomial =>
    -- both summands lie in `gaussFiltration F c t`, since `α` is not in the support of `f`
    have h_monomial : monomial α x ∈ gaussFiltration F c t :=
      monomial_mem_gaussFiltration (by simpa [f.notMem_support_iff.1 hα] using hf α)
    have h_rest : f ∈ gaussFiltration F c t := (add_mem_cancel_left h_monomial).1 hf
    simpa [add_sub_add_comm, add_mem (ih_monomial h_monomial).1 (ih_f h_rest).1] using
      add_mem (ih_monomial h_monomial).2 (ih_f h_rest).2
  | mul_X p i ih =>
    have hp : p ∈ gaussFiltration F c (t - c i) := fun α ↦ by
      have h_level : t - c i - weight c α = t - weight c (α + .single i 1) := by
        simp [weight_single, sub_add_eq_sub_sub_swap]
      rw [h_level, ← coeff_mul_X α i p]
      exact hf _
    obtain ⟨hψp, h_diff⟩ : ψ p ∈ G (t - c i) ∧ ψ p - χ p ∈ G (t - c i + 20⁻¹) := ih hp
    have hψX : ψ (X i) ∈ G (c i) := by simpa using add_mem (hχ i) (antitone (by simp) (hψ i))
    refine ⟨by simpa using mul_mem_graded hψp hψX, ?_⟩
    rw [show ψ (p * X i) - χ (p * X i) =
      (ψ p - χ p) * χ (X i) + ψ p * (ψ (X i) - χ (X i)) by simp [sub_mul, mul_sub]]
    exact add_mem (by simpa [add_right_comm] using mul_mem_graded h_diff (hχ i))
      (by simpa [← add_assoc] using mul_mem_graded hψp (hψ i))

end Filtration

/-! ### One root and one letter -/

section Root

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]
  (T : FrobeniusCycle N W R) {a a' : Fin k}

/-- The group `SL₂(W)` placed in the rows and columns `a`, `a'` of `GL_k(W)`: the matrices of
determinant `1` that agree with the identity matrix at `(i, j)` unless both `i` and `j` are among
`a`, `a'`. It is trivial for `a = a'`. -/
def rootSL (W : Type) [CommRing W] (a a' : Fin k) : Subgroup (GL (Fin k) W) :=
  agreeWithOneOn (fun i j : Fin k ↦ (i ≠ a ∧ i ≠ a') ∨ (j ≠ a ∧ j ≠ a')) W
    (fun _ _ _ hij ↦ hij.imp .inl .inr) ⊓ GeneralLinearGroup.det.ker

namespace FrobeniusCycle.RootAt

variable {T} (D : T.RootAt k) {s : ZMod N} {z : Fin k × ZMod N}

@[simp] lemma zeroOrder_varY :
    D.zeroOrder (D.varY s) = if s = D.letter then D.card else D.frobPower s := ite_eq_left rfl

@[simp] lemma crossSign_varX : D.crossSign (D.varX s) =
    if s = D.letter then 0 else (D.sign (D.varY s) : R) := by simp [crossSign]

@[simp] lemma crossSign_varY : D.crossSign (D.varY s) =
    if s = D.letter then 0 else (D.sign (D.varY s) : R) := by simp [crossSign]

namespace IsFixed

variable {D}

lemma ne_varX (hz : D.IsFixed z) (s : ZMod N) : z ≠ D.varX s := by grind [varX, rootVar, IsFixed]

lemma ne_varY (hz : D.IsFixed z) (s : ZMod N) : z ≠ D.varY s := by grind [varY, rootVar, IsFixed]

lemma swapVar_eq (hz : D.IsFixed z) : D.swapVar z = z := by grind [swapVar, IsFixed]

lemma merge_eq (hz : D.IsFixed z) : D.merge z = z := ite_eq_right (hz.ne_varY D.letter)

lemma sign_eq_zero (hz : D.IsFixed z) : D.sign z = 0 := ite_eq_right (hz.ne_varY z.2)

lemma poleOrder_eq_zero (hz : D.IsFixed z) : D.poleOrder z = 0 := ite_eq_right (hz.ne_varX z.2)

lemma zeroOrder_eq_zero (hz : D.IsFixed z) : D.zeroOrder z = 0 := ite_eq_right (hz.ne_varY z.2)

lemma crossSign_eq_zero (hz : D.IsFixed z) : D.crossSign z = 0 := by
  simp [crossSign, hz.swapVar_eq, hz.sign_eq_zero]

end IsFixed

end FrobeniusCycle.RootAt

end Root

namespace FrobeniusCycle.RootAt

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]

/-- Let `D` consist of two distinct indices `D.fst`, `D.snd` in `Fin k` and a letter. Let the
variable `z = (b, s)` lie off the root. Then the maps of variables `D.swapVar` and `D.merge` fix
`z`, and the signs `D.sign`, `D.crossSign` and the weights `D.poleOrder`, `D.zeroOrder` vanish at
`z`. -/
lemma IsFixed.swapVar_merge_eq_self_and_weights_eq_zero {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {z : Fin k × ZMod N} (hz : D.IsFixed z) :
    D.swapVar z = z ∧
    D.merge z = z ∧
    D.sign z = 0 ∧
    D.poleOrder z = 0 ∧
    D.zeroOrder z = 0 ∧
    D.crossSign z = 0 :=
  ⟨hz.swapVar_eq, hz.merge_eq, hz.sign_eq_zero, hz.poleOrder_eq_zero, hz.zeroOrder_eq_zero,
    hz.crossSign_eq_zero⟩

/-- The defect weight `T.defectWeight D.letter D.fst D.snd z` of a variable `z` equals
`(D.zeroOrder z - D.poleOrder z / q) / (q - 1)` with `q = D.card`. Summing, the defect of an
exponent is `(ν - ν') / (q - 1)`, where `ν` is its weight for `D.zeroOrder` and `q ν'` its weight
for `D.poleOrder`. -/
lemma defectWeight_eq [NeZero N] {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    T.defectWeight D.letter D.fst D.snd z =
      (D.zeroOrder z - D.poleOrder z / D.card) / (D.card - 1) := by
  change ((if z = D.varY z.2 then (T.P : ℝ) ^ (1 + (z.2 - 1 - D.letter).val) else 0) -
    if z = D.varX z.2 then (T.P : ℝ) ^ (z.2 - D.letter).val else 0) / (D.card - 1) = _
  rw [one_add_val_sub_one_sub, zeroOrder, poleOrder]
  congr 1
  split_ifs <;> simp [card, frobPower, T.prime.ne_zero]

/-- The matrix `!![0, 1; -1, x]` in the rows and columns `a`, `a'`, with `x = -r` if `i` is even and
`x = r` otherwise, written as a transposition times a transvection times the diagonal matrix with
`-1` at `a`. It relates the point at infinity of the projective line to the finite point with the
affine coordinate `ι_i(r)`. -/
def swapTransvection {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W) : GL (Fin k) W :=
  .swap W D.fst D.snd * transvectionGL D.ne (if T.isEven D.letter then -r else r) *
    diagGL (Function.update 1 D.fst (-1))

/-- The sign `-1` at the variables with index `a`, and `1` at the other variables. -/
def moveSign {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) : ℤ :=
  if z.1 = D.fst then -1 else 1

/-- Let `T : FrobeniusCycle N W R` give each letter `s ∈ ℤ/N` a parity `T.isEven s`, and let
`D : T.RootAt k` consist of two distinct indices `a = D.fst`, `a' = D.snd` below `k` and a letter
`i = D.letter`. The matrix `D.swapTransvection r`, which is `!![0, 1; -1, x]` in the rows and
columns `a`, `a'` with `x = -r` for even `i` and `x = r` for odd `i`, lies in `SL₂(W)` placed there
(`rootSL`): its three factors, the transposition of `a` and `a'`, the transvection by `x` and the
diagonal matrix with `-1` at `a`, agree with the identity elsewhere and have determinants
`-1`, `1`, `-1`. -/
lemma swapTransvection_mem_rootSL {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W) :
    D.swapTransvection r ∈ rootSL W D.fst D.snd := by
  refine ⟨mul_mem (mul_mem (fun i j hij ↦ ?_) fun i j hij ↦ ?_) fun i j hij ↦ ?_, Units.ext ?_⟩
  · have h_swap : Equiv.swap D.fst D.snd i = j ↔ i = j := by grind
    simp [swap, one_apply, h_swap]
  · have h_off : ¬(D.fst = i ∧ D.snd = j) := by grind
    simp [transvection, one_apply, Matrix.single, h_off]
  · obtain rfl | h_ne := eq_or_ne i j
    · simp [show i ≠ D.fst by tauto]
    · simp [h_ne]
  · change (D.swapTransvection r).val.det = 1
    have h_diag : (diagGL (Function.update 1 D.fst (-1)) : GL (Fin k) W).val.det = -1 := by
      simp [← Units.coe_prod, Finset.prod_update_of_mem]
    rw [swapTransvection, Units.val_mul, det_mul, h_diag]
    simp [swap, det_permutation, Equiv.Perm.sign_swap D.ne, transvectionGL,
      det_transvection_of_ne _ _ D.ne]

/-- The action of the matrix `D.swapTransvection r` on the variable `z = (b, s)` with index
`b : Fin k` and letter `s : ZMod N`. Let `a = D.fst` and `a' = D.snd`. The variable
`X_s = D.varX s` is `(a, s)` for even and `(a', s)` for odd `s`, and `Y_s = D.varY s` is the other
of the two; `D.swapVar` swaps them and fixes all other variables. Up to the sign `D.moveSign z`,
which is `-1` if `b = a` and `1` otherwise, the matrix sends `X_s` to `Y_s`, sends `Y_s` to
`X_s + ε_s ι_s(r) Y_s` and fixes the other variables. Here `ι_s = T.embedding s : W → R`, and
`ε_s = D.sign Y_s` is `-1` if `s` has the parity of the letter `D.letter` and `1` otherwise;
`D.sign` is `0` at the variables other than the `Y_s`. -/
lemma polyAction_swapTransvection_X [NeZero N] {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W)
    (z : Fin k × ZMod N) :
    T.polyAction (D.swapTransvection r) (X z) =
      D.moveSign z • (X (D.swapVar z) + C (D.sign z * T.embedding z.2 r) * X (D.varY z.2)) := by
  set x : W := if T.isEven D.letter then -r else r with hx
  -- The diagonal factor is its own inverse transpose, so it gives the same sign at all letters.
  let d : GL (Fin k) W := diagGL (Function.update 1 D.fst (-1))
  have h_diag : T.polyAction d (X z) = D.moveSign z • X z := by
    rw [polyAction_X, letterMatrix_apply, ← map_inv, ← Function.update_inv, inv_one, inv_neg_one]
    simp [d, moveSign, diagonal_apply, Function.update_apply, apply_ite Units.val,
      apply_ite (T.embedding _), apply_ite C]
  -- Read the column of `z` in the matrix of the letter, for both parities of `z.2` and of
  -- `D.letter`.
  let M : Matrix (Fin k) (Fin k) W :=
    if T.isEven z.2 then transvection D.fst D.snd x else (transvection D.fst D.snd (-x))ᵀ
  have h_column : T.polyAction (.swap W D.fst D.snd * transvectionGL D.ne x) (X z) =
      ∑ b : Fin k, C (T.embedding z.2 (M b z.1)) * X (Equiv.swap D.fst D.snd b, z.2) := by
    simp [M, polyAction_X, letterMatrix_apply, transvectionGL, swap,
      GeneralLinearGroup.swap, Equiv.swap_apply_eq_iff]
  -- Off the diagonal, the column of `z` has only the entry `D.sign z * r`, in the row of `X_s`.
  have h_entry (b : Fin k) : M b z.1 =
      (if b = z.1 then 1 else 0) + if (b, z.2) = D.varX z.2 then D.sign z * r else 0 := by
    cases h_letter : T.isEven D.letter <;> cases h_z : T.isEven z.2 <;>
      simp [M, hx, h_letter, h_z, sign, varX, varY, rootVar, transvection, one_apply,
        Matrix.single, Prod.ext_iff, ← ite_and, and_comm, eq_comm]
  rw [swapTransvection, map_mul, AlgHom.mul_apply, h_diag, map_zsmul, h_column, ← swapVar_varX,
    swapVar,
    swapVar]
  simp [h_entry, Prod.ext_iff, add_mul, apply_ite (T.embedding _), apply_ite C,
    Finset.sum_add_distrib]

/-- The weights `c` of the variables rise from `X_s` to `Y_s` by an amount in `[1 / 2, 1]`. -/
def HasBoundedIncrements {T : FrobeniusCycle N W R} (D : T.RootAt k) (c : Fin k × ZMod N → ℝ) :
    Prop :=
  ∀ s : ZMod N, c (D.varY s) - c (D.varX s) ∈ Set.Icc 2⁻¹ 1

/-- The slope `ρ = (c Y_i - c X_i) / q` of weights `c` of the variables, where `i = D.letter` and
`q = D.card`. The variable `t` of the auxiliary polynomial weighs `-ρ` in the expansion at infinity
and `ρ` in the expansion at a finite point, after the shift `t ↦ t + ι_i(r)`. -/
noncomputable def slope {T : FrobeniusCycle N W R} (D : T.RootAt k) (c : Fin k × ZMod N → ℝ) : ℝ :=
  (c (D.varY D.letter) - c (D.varX D.letter)) / D.card

lemma card_mul_slope [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} :
    D.card * D.slope c = c (D.varY D.letter) - c (D.varX D.letter) :=
  mul_div_cancel₀ _ D.cast_card_pos.ne'

lemma HasBoundedIncrements.slope_pos [NeZero N] {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) : 0 < D.slope c :=
  div_pos (by linarith [(hc D.letter).1]) D.cast_card_pos

/-- If the steps of `c` lie in `[1 / 2, 1]`, then `P_s` times the slope is at most `1 / 5`, because
`5 P_s ≤ q`. -/
lemma HasBoundedIncrements.frobPower_mul_slope_le [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (s : ZMod N) :
    D.frobPower s * D.slope c ≤ 1 / 5 := by
  have h_power : (5 * D.frobPower s : ℝ) ≤ D.card := mod_cast T.five_mul_P_pow_le_q (s - D.letter)
  have h_step : D.card * D.slope c ≤ 1 := card_mul_slope.trans_le (hc D.letter).2
  nlinarith [hc.slope_pos]

/-- If the steps of `c` lie in `[1 / 2, 1]` and `s ≠ D.letter`, then `q P_s` times the slope is at
least `2`, because `P_s ≥ 5`. -/
lemma HasBoundedIncrements.two_le_card_mul_frobPower_mul_slope [NeZero N] {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {s : ZMod N} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c)
    (hs : s ≠ D.letter) :
    2 ≤ D.card * D.frobPower s * D.slope c := by
  have h_power : (5 : ℝ) ≤ D.frobPower s :=
    mod_cast T.five_le_P.trans (le_self_pow (by simpa [sub_eq_zero]) _)
  have h_step : (2⁻¹ : ℝ) ≤ D.card * D.slope c := (hc D.letter).1.trans_eq card_mul_slope.symm
  nlinarith

/-! ### The auxiliary polynomial -/

/-- The main part of the substitution, with a new variable `t = X ()`: `Y_i ↦ X_i`,
`X_s ↦ t ^ (q P_s) X_s`, and the other variables are fixed. -/
noncomputable def mainSubst {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
  C (monomial (single () (D.poleOrder z)) 1) * X (D.merge z)

/-- The cross terms: for `s ≠ i`, `Y_s ↦ ε_s X_s` and `X_s ↦ ε_s t ^ P_s Y_s`, where `ε_s` is the
sign `D.sign` at `Y_s`; the other variables go to `0`. The substitution that defines the auxiliary
polynomial is `D.mainSubst - D.crossSubst`. For `ε_s = -1` it sends `(X_s, Y_s)` to
`Y_s (t ^ P_s, 1) + X_s (t ^ (q P_s), 1)`, and for `ε_s = 1` to the same with `-Y_s` for `Y_s` on
both sides. -/
noncomputable def crossSubst {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
  C (monomial (single () (D.zeroOrder (D.swapVar z))) (D.crossSign z)) * X (D.swapVar z)

/-- The Gauss filtration on polynomials over `R[t]` in which `w` weighs `1`, `t` weighs `ρ` and
each variable `z` weighs `c z - v z * ρ`. -/
noncomputable abbrev _root_.GRHReadable.New.FrobeniusCycle.iteratedGaussFiltration (T : FrobeniusCycle N W R)
    (c : Fin k × ZMod N → ℝ) (ρ : ℝ) (v : Fin k × ZMod N → ℕ) :
    ℝ → AddSubgroup (MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :=
  gaussFiltration (gaussFiltration (adicFiltration T.sqrtPrime) fun _ : Unit ↦ ρ)
    fun z : Fin k × ZMod N ↦ c z - v z * ρ

lemma algebraMap_mem_iteratedGaussFiltration {T : FrobeniusCycle N W R} {c : Fin k × ZMod N → ℝ}
    {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {r : R}
    (hr : r ∈ adicFiltration T.sqrtPrime b) :
    algebraMap R (MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) r ∈
      T.iteratedGaussFiltration c ρ v b :=
  C_mem_gaussFiltration (C_mem_gaussFiltration hr)

/-- The term `C (monomial (single () n) r) * X z`, that is `r t ^ n` times the variable `X z`, lies
in `T.iteratedGaussFiltration c ρ v b` if `r = 0` or `b ≤ c z - v z * ρ + n * ρ`. That bound is the
weight of `t ^ n * X z`. -/
lemma C_monomial_mul_X_mem_iteratedGaussFiltration {T : FrobeniusCycle N W R} {z : Fin k × ZMod N}
    {c : Fin k × ZMod N → ℝ} {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {n : ℕ} {r : R}
    (hb : r ≠ 0 → b ≤ c z - v z * ρ + n * ρ) :
    C (monomial (single () n) r) * X z ∈ T.iteratedGaussFiltration c ρ v b := by
  rw [C_mul_X_eq_monomial]
  refine monomial_mem_gaussFiltration (monomial_mem_gaussFiltration ?_)
  exact mem_adicFiltration_of_nonpos (by simpa [weight_single, add_comm] using hb)

/-- Expansion at infinity. Let `w = T.sqrtPrime`, a square root of the prime `T.p` in `R`, let
`i = D.letter` and let `q = D.card = P ^ N` with `P = T.P`. In each letter `s`, `X_s = D.varX s` and
`Y_s = D.varY s` are the variables with index `D.fst`, `D.snd` if `s` is even, in reverse order if
it is odd. Let the weights `c` rise from `X_s` to `Y_s` by amounts in `[1 / 2, 1]`, let each term of
`f` have `w`-adic order plus `c`-weight at least `b`, and put
`P_s = D.frobPower s = P ^ (s - i).val` and `ρ = D.slope c = (c Y_i - c X_i) / q`.

In the filtration on polynomials in the variables `z` over `R[t]`, `w` weighs `1`, `t` weighs `-ρ`,
`X_s` weighs `c X_s + q P_s ρ` and any other variable `z` weighs `c z`. The main part `D.mainSubst`
minus the cross terms `D.crossSubst` sends `f` to level `b`, and the cross terms change the image of
`f` only in level `b + 1 / 20`. -/
lemma HasBoundedIncrements.aeval_mem_and_sub_mem_iteratedGaussFiltration [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) {b : ℝ}
    {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c b) :
    aeval (D.mainSubst - D.crossSubst) f ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder b ∧
      aeval (D.mainSubst - D.crossSubst) f - aeval D.mainSubst f ∈
        T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (b + 20⁻¹) := by
  have h_main (z : Fin k × ZMod N) :
      D.mainSubst z ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (c z) := by
    refine C_monomial_mul_X_mem_iteratedGaussFiltration fun _ ↦ ?_
    by_cases hz : z = D.varY D.letter
    · simp [hz, card_mul_slope]
    · simp [merge, hz]
  have h_cross (z : Fin k × ZMod N) :
      D.crossSubst z ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (c z + 20⁻¹) := by
    refine C_monomial_mul_X_mem_iteratedGaussFiltration fun h_sign ↦ ?_
    rcases D.var_cases z with rfl | rfl | ⟨s, hs, rfl | rfl⟩ | hz
    · simp at h_sign
    · simp at h_sign
    · -- `X_s` weighs `c X_s + q P_s * D.slope c ≥ c X_s + 2 ≥ c Y_s + 1`
      suffices c (D.varY s) + 20⁻¹ ≤ c (D.varX s) + D.card * D.frobPower s * D.slope c by simpa
      linarith [(hc s).2, hc.two_le_card_mul_frobPower_mul_slope hs]
    · -- `t ^ P_s Y_s` weighs `c Y_s - P_s * D.slope c ≥ c X_s + 1 / 2 - 1 / 5`
      suffices c (D.varX s) + 20⁻¹ ≤ c (D.varY s) + -(D.frobPower s * D.slope c) by simpa [hs]
      linarith [(hc s).1, hc.frobPower_mul_slope_le s]
    · exact absurd hz.crossSign_eq_zero h_sign
  exact algHom_sub_mem_of_mem_gaussFiltration (aeval D.mainSubst) _ hf (by simpa using h_main) _
    (by simpa using h_cross) algebraMap_mem_iteratedGaussFiltration

/-- The error in the rule `(t + ι_i(r)) ^ P ^ n = t ^ P ^ n + ι_{i + n}(r)`. -/
noncomputable def _root_.GRHReadable.New.FrobeniusCycle.frobeniusError (T : FrobeniusCycle N W R) (i : ZMod N)
    (r : W) (n : ℕ) : MvPolynomial Unit R :=
  (X () + C (T.embedding i r)) ^ T.P ^ n - X () ^ T.P ^ n - C (T.embedding (i + n) r)

/-- For a letter `i`, `r` in `W` and natural `n`, take the polynomial in `t` `T.frobeniusError i r
n = (t + ι_i(r)) ^ P ^ n - t ^ P ^ n - ι_{i + n}(r)`. In `T.iteratedGaussFiltration c ρ v`, `w`
weighs `1`, `t` weighs `ρ` and a variable `z` weighs `c z - v z * ρ`. So for `ρ ≥ 0` the product of
this polynomial with `z` has level `2` more than the weight of `z`. -/
lemma frobeniusError_mul_X_mem {T : FrobeniusCycle N W R} {c : Fin k × ZMod N → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (v : Fin k × ZMod N → ℕ) (z : Fin k × ZMod N) (i : ZMod N) (r : W) (n : ℕ) :
    C (T.frobeniusError i r n) * X z ∈ T.iteratedGaussFiltration c ρ v (c z - v z * ρ + 2) := by
  have h_add : (T.p : MvPolynomial Unit R) ∣
      (X () + C (T.embedding i r)) ^ T.P ^ n - X () ^ T.P ^ n - C (T.embedding i r) ^ T.P ^ n := by
    simp [← pow_mul, add_pow_prime_pow_eq' T.prime, add_assoc]
  have h_shift : (T.p : MvPolynomial Unit R) ∣ C (T.embedding (i + n) r) - C (T.embedding i r) ^ T.P
    ^ n := by
    simpa using map_dvd C (T.frobenius_pow_congr n i r)
  have h_dvd : C (T.sqrtPrime ^ 2) ∣ T.frobeniusError i r n := by
    simpa [frobeniusError, sqrtPrime_sq] using dvd_sub h_add h_shift
  rw [C_mul_X_eq_monomial]
  refine monomial_mem_gaussFiltration fun β ↦
    (pow_dvd_pow T.sqrtPrime ?_).trans ((_root_.MvPolynomial.C_dvd_iff_dvd_coeff _ _).1 h_dvd β)
  -- The order asked for is `2` minus the weight `β () * ρ ≥ 0` of the monomial `β` in `t`.
  simpa [weight_single, β.weight_eq_sum _] using mul_nonneg (β ()).cast_nonneg hρ

/-- The shift of `t` undoes the transvection in `D.swapTransvection r` up to Frobenius errors. For
`a = D.fst`, `a' = D.snd` and a letter `s ∈ ℤ/N`, `X_s = D.varX s` is `(a, s)` for even and
`(a', s)` for odd `s`, and `Y_s = D.varY s` is the other of the two. Let `i = D.letter`,
`q = P ^ N`, `P_s = P ^ (s - i).val` with `P = T.P`, and `ι_s = T.embedding s : W → R`.

Act on the variable `z` by `D.swapTransvection r` through `T.polyAction`, the action of `GL_k(W)` on
polynomials in the variables `(b, s)`. Then substitute `D.mainSubst - D.crossSubst`, with values in
the polynomials over `R[t]`, and replace `t` by `t + ι_i(r)` (`shiftCoeff`). Here `ε_s = D.sign Y_s`
is `-1` if `s` has the parity of `i` and `1` otherwise.

Up to the sign `D.moveSign z`, which is `-1` if `z` has index `a` and `1` otherwise, the result is
the polynomial substituted for `D.swapVar z` plus errors `T.frobeniusError i r n = (t + ι_i(r)) ^ P
^ n - t ^ P ^ n - ι_{i + n}(r)`. They occur only for `z = Y_s`: with `d = (s - i).val`, the error
for `n = N + d` multiplies `X_s`, and `-ε_s` times the error for `n = d` multiplies `Y_s`. -/
lemma shiftCoeff_aeval_swapTransvection_X [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k} (r : W) (z : Fin k × ZMod N) :
    shiftCoeff (Fin k × ZMod N) (T.embedding D.letter r)
        (aeval (D.mainSubst - D.crossSubst) (T.polyAction (D.swapTransvection r) (X z))) -
      D.moveSign z • (D.mainSubst - D.crossSubst) (D.swapVar z) =
    D.moveSign z •
      (C (T.frobeniusError D.letter (|D.sign z| * r) (N + (z.2 - D.letter).val)) *
          X (D.swapVar z) -
        D.sign z • (C (T.frobeniusError D.letter r (z.2 - D.letter).val) * X z)) := by
  rw [polyAction_swapTransvection_X, map_zsmul, map_zsmul, ← smul_sub]
  unfold shiftCoeff mainSubst crossSubst frobeniusError
  congr 1
  rcases D.var_cases z with rfl | rfl | ⟨s, hs, rfl | rfl⟩ | hz
  · -- `z = Y_i`
    simp [monomial_eq, card, ZMod.natCast_self]
    ring
  · -- `z = X_i`
    simp [monomial_eq]
  · -- `z = Y_s` with `s ≠ i`, the same computation for both signs
    rcases D.sign_varY_eq_one_or_neg_one s with h_sign | h_sign
    all_goals
      simp [monomial_eq, card, frobPower, pow_add, ZMod.natCast_self, hs, h_sign]
      ring
  · -- `z = X_s` with `s ≠ i`
    simp [monomial_eq, hs]
  · -- `z` lies off the root
    simp [monomial_eq, hz.swapVar_eq, hz.sign_eq_zero, hz.poleOrder_eq_zero, hz.crossSign_eq_zero]

/-- In each letter `s`, `X_s = D.varX s` and `Y_s = D.varY s` are the variables with the two indices
of the root, and `D.swapVar` swaps them and fixes the others. Let the weights `c` rise from `X_s` to
`Y_s` by amounts in `[1 / 2, 1]`, and put `i = D.letter`, `q = D.card = P ^ N`,
`P_s = P ^ (s - i).val` with `P = T.P` and `ρ = D.slope c = (c Y_i - c X_i) / q`. Filter polynomials
over `R[t]` so that `w = T.sqrtPrime` weighs `1`, `t` weighs `ρ` and a variable `y` weighs
`c y - D.zeroOrder y * ρ`.

Then the substitution `D.mainSubst - D.crossSubst` (`Y_i ↦ X_i`,
`X_s ↦ t ^ (q P_s) X_s - ε_s t ^ P_s Y_s`, `Y_s ↦ Y_s - ε_s X_s` for `s ≠ i`, where
`ε_s = D.sign Y_s` is `± 1`) sends `D.swapVar z` to level `c z`. -/
lemma HasBoundedIncrements.subst_swapVar_mem_iteratedGaussFiltration [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (z : Fin k × ZMod N) :
    (D.mainSubst - D.crossSubst) (D.swapVar z) ∈
      T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (c z) := by
  refine sub_mem (C_monomial_mul_X_mem_iteratedGaussFiltration fun _ ↦ ?_)
    (C_monomial_mul_X_mem_iteratedGaussFiltration (by simp [swapVar]))
  rcases D.var_cases z with rfl | rfl | ⟨s, hs, rfl | rfl⟩ | hz
  · simp [card_mul_slope]
  · simp
  · suffices c (D.varY s) ≤ c (D.varX s) + D.card * D.frobPower s * D.slope c by simpa
    linarith [(hc s).2, hc.two_le_card_mul_frobPower_mul_slope hs]
  · suffices c (D.varX s) + D.frobPower s * D.slope c ≤ c (D.varY s) by
      simpa [hs, le_sub_iff_add_le]
    linarith [(hc s).1, hc.frobPower_mul_slope_le s]
  · simp [hz.swapVar_merge_eq_self_and_weights_eq_zero]

/-- Let `i = D.letter`, and let `X_s = D.varX s`, `Y_s = D.varY s` be the two variables of the root
in the letter `s`. At a finite point a variable `y` weighs `c y - D.zeroOrder y * D.slope c`. If `c`
rises from `X_s` to `Y_s` by amounts in `[1 / 2, 1]`, then `c z + 1 / 20` is at most `2` plus the
weight of `y`, both for `y = z` and for `y = D.swapVar z`, the image of `z` when `X_s` and `Y_s` are
exchanged. -/
lemma HasBoundedIncrements.add_le_sub_zeroOrder_mul_slope_add_two [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (z : Fin k × ZMod N) :
    c z + 20⁻¹ ≤ c (D.swapVar z) - D.zeroOrder (D.swapVar z) * D.slope c + 2 ∧
      c z + 20⁻¹ ≤ c z - D.zeroOrder z * D.slope c + 2 := by
  rcases D.var_cases z with rfl | rfl | ⟨s, hs, rfl | rfl⟩ | hz
  · suffices c (D.varY D.letter) + 20⁻¹ ≤ c (D.varX D.letter) + 2 by simpa [card_mul_slope]
    linarith [(hc D.letter).2]
  · norm_num [card_mul_slope]
  · suffices c (D.varY s) + 20⁻¹ ≤ c (D.varX s) + 2 ∧
        c (D.varY s) + 20⁻¹ ≤ c (D.varY s) - D.frobPower s * D.slope c + 2 by simpa [hs]
    constructor <;> linarith [(hc s).2, hc.frobPower_mul_slope_le s]
  · suffices c (D.varX s) + 20⁻¹ ≤ c (D.varY s) - D.frobPower s * D.slope c + 2 ∧
        (20⁻¹ : ℝ) ≤ 2 by simpa [hs]
    constructor <;> linarith [(hc s).1, hc.frobPower_mul_slope_le s]
  · norm_num [hz.swapVar_merge_eq_self_and_weights_eq_zero]

/-- Expansion at the finite point `ι_i(r)`, where `i = D.letter` and `ι_i = T.embedding i : W → R`.
In each letter `s`, `X_s = D.varX s` and `Y_s = D.varY s` are the variables with the indices
`a = D.fst`, `a' = D.snd` if `s` is even and in reverse order if it is odd. The matrix
`D.swapTransvection r` is `!![0, 1; -1, ± r]` in the rows and columns `a`, `a'` and acts on
polynomials by `T.polyAction`. Let the weights `c` rise from `X_s` to `Y_s` by amounts in
`[1 / 2, 1]`, and let each term of the translate of `f` by `(D.swapTransvection r)⁻¹` have order for
`w = T.sqrtPrime` plus `c`-weight at least `b`.

In `f`, substitute `D.mainSubst - D.crossSubst` (`Y_i ↦ X_i`,
`X_s ↦ t ^ (q P_s) X_s - ε_s t ^ P_s Y_s`, `Y_s ↦ Y_s - ε_s X_s` for `s ≠ i`, with `q = D.card`,
`P_s = D.frobPower s = T.P ^ (s - i).val` and `ε_s = D.sign Y_s`, which is `-1` if `s` has the
parity of `i` and `1` otherwise), then replace `t` by `t + ι_i(r)`. The result has level `b` when
`w` weighs `1`, `t` weighs `ρ = D.slope c = (c Y_i - c X_i) / q` and a variable `z` weighs
`c z - D.zeroOrder z * ρ`. -/
lemma HasBoundedIncrements.shiftCoeff_aeval_mem [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (r : W) {b : ℝ}
    {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : T.polyAction (D.swapTransvection r)⁻¹ f ∈
      gaussFiltration (adicFiltration T.sqrtPrime) c b) :
    shiftCoeff (Fin k × ZMod N) (T.embedding D.letter r) (aeval (D.mainSubst - D.crossSubst) f) ∈
      T.iteratedGaussFiltration c (D.slope c) D.zeroOrder b := by
  -- `ψ` (act, substitute, shift) is `θ` (signed swap, substitute) up to terms of more weight.
  let E := MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)
  let ψ : E := (shiftCoeff _ (T.embedding D.letter r)).comp
    (.comp (aeval (D.mainSubst - D.crossSubst)) (T.polyAction (D.swapTransvection r)))
  let θ : E := aeval fun z ↦ D.moveSign z • (D.mainSubst - D.crossSubst) (D.swapVar z)
  have h_main (z : Fin k × ZMod N) :
      θ (X z) ∈ T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (c z) := by
    rw [aeval_X]
    exact zsmul_mem (hc.subst_swapVar_mem_iteratedGaussFiltration z) _
  have h_error (z : Fin k × ZMod N) :
      ψ (X z) - θ (X z) ∈ T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (c z + 20⁻¹) := by
    obtain ⟨h_exchange, h_self⟩ :
        c z + 20⁻¹ ≤ c (D.swapVar z) - D.zeroOrder (D.swapVar z) * D.slope c + 2 ∧
          c z + 20⁻¹ ≤ c z - D.zeroOrder z * D.slope c + 2 :=
      hc.add_le_sub_zeroOrder_mul_slope_add_two z
    rw [aeval_X, AlgHom.comp_apply, AlgHom.comp_apply, shiftCoeff_aeval_swapTransvection_X]
    refine zsmul_mem (sub_mem (antitone h_exchange ?_) (zsmul_mem (antitone h_self ?_) _)) _
    all_goals apply frobeniusError_mul_X_mem hc.slope_pos.le
  have h_level : ψ (T.polyAction (D.swapTransvection r)⁻¹ f) ∈ T.iteratedGaussFiltration c
    (D.slope c) D.zeroOrder b :=
    (algHom_sub_mem_of_mem_gaussFiltration θ _ hf h_main ψ h_error
      algebraMap_mem_iteratedGaussFiltration).left
  have h_cancel : T.polyAction (D.swapTransvection r) (T.polyAction (D.swapTransvection r)⁻¹ f) =
    f := by
    simp [← AlgHom.mul_apply, ← map_mul]
  rwa [AlgHom.comp_apply, AlgHom.comp_apply, h_cancel] at h_level

/-- The coefficient, a polynomial in `t`, of the monomial obtained from `x ^ α` by writing `X_i`
for `Y_i`. -/
noncomputable def mergedCoeff {T : FrobeniusCycle N W R} (D : T.RootAt k)
    (α : Fin k × ZMod N →₀ ℕ) (p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    Polynomial R :=
  uniqueAlgEquiv R Unit (p.coeff (mapDomain D.merge α))

lemma mergedCoeff_add {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (p p' : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (p + p') = D.mergedCoeff α p + D.mergedCoeff α p' := by simp [mergedCoeff]

lemma mergedCoeff_sub {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (p p' : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (p - p') = D.mergedCoeff α p - D.mergedCoeff α p' := by simp [mergedCoeff]

/-- Shifting `t` by `x` in the coefficients of `p` shifts the polynomial `D.mergedCoeff α p` by
`x`. -/
lemma mergedCoeff_shiftCoeff {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (x : R) (p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (shiftCoeff (Fin k × ZMod N) x p) = (D.mergedCoeff α p).taylor x := by
  simpa [mergedCoeff, shiftCoeff, coeff_map] using
    (uniqueAlgEquiv R Unit).apply_symm_apply ((D.mergedCoeff α p).taylor x)

/-- In `T.iteratedGaussFiltration c ρ v`, `w = T.sqrtPrime` weighs `1`, `t` weighs `ρ` and a
variable `z` weighs `c z - v z * ρ`. Let the polynomial `p` over `R[t]` have level `b` there, and
let `X_i = D.varX i` and `Y_i = D.varY i` have the same weight, where `i = D.letter` is the letter
of the root `D`. The univariate polynomial `D.mergedCoeff α p` in `t` is the coefficient in `p` of
the monomial obtained from `x ^ α` by writing `X_i` for `Y_i`. Its coefficient of `t ^ j` is
divisible by `w ^ (l + 1)` once `b` less the weight of `t ^ j x ^ α` exceeds `l`. -/
lemma pow_dvd_coeff_mergedCoeff {T : FrobeniusCycle N W R} {D : T.RootAt k} {c : Fin k × ZMod N → ℝ}
    {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {α : Fin k × ZMod N →₀ ℕ}
    {p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)} {l : ℕ} (j : ℕ)
    (hp : p ∈ T.iteratedGaussFiltration c ρ v b)
    (h_merge_weight : c (D.varX D.letter) - v (D.varX D.letter) * ρ =
      c (D.varY D.letter) - v (D.varY D.letter) * ρ)
    (hj : l < b - (weight c α - weight v α * ρ) - j * ρ) :
    T.sqrtPrime ^ (l + 1) ∣ (D.mergedCoeff α p).coeff j := by
  have h_var (z : Fin k × ZMod N) : c (D.merge z) - v (D.merge z) * ρ = c z - v z * ρ := by
    grind [merge]
  have h_weight : weight (fun z ↦ c z - v z * ρ) (mapDomain D.merge α) =
      weight c α - weight v α * ρ := by
    rw [weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
    simp [h_var, weight_apply, mul_sub, Finsupp.sum_mul, mul_assoc]
  have h_coeff : T.sqrtPrime ^ ⌈b - (weight c α - weight v α * ρ) - j * ρ⌉₊ ∣
    (D.mergedCoeff α p).coeff j := by
    rw [mergedCoeff, coeff_uniqueAlgEquiv]
    simpa [h_weight, weight_single] using hp (mapDomain D.merge α) (single () j)
  exact (pow_dvd_pow T.sqrtPrime (lt_ceil.2 hj)).trans h_coeff

/-- Let `i = D.letter`. The map of variables `D.merge` sends `Y_i = D.varY i` to `X_i = D.varX i`
and fixes the others, and the weights `D.poleOrder` are `D.card * D.frobPower s` at `X_s` and `0`
at the other variables, in particular non-zero at `X_i` and `0` at `Y_i`. An exponent is determined
by its image under `D.merge` and its weight for `D.poleOrder`: the first forgets only how the degree
splits between `X_i` and `Y_i`, and the second recovers it. -/
lemma eq_of_mapDomain_merge_eq {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {α β : Fin k × ZMod N →₀ ℕ} (h_merge : mapDomain D.merge β = mapDomain D.merge α)
    (h_weight : weight D.poleOrder β = weight D.poleOrder α) : β = α := by
  have h_merge_add (γ : Fin k × ZMod N →₀ ℕ) :
      mapDomain D.merge γ + single (D.varY D.letter) (γ (D.varY D.letter)) =
        γ + single (D.varX D.letter) (γ (D.varY D.letter)) := by
    induction γ using induction_linear with
    | zero => simp
    | add γ γ' hγ hγ' => grind [mapDomain_add, Finsupp.add_apply, Finsupp.single_add]
    | single z n => by_cases hz : z = D.varY D.letter <;> simp [merge, hz, Ne.symm, add_comm]
  have h_pole_merge (γ : Fin k × ZMod N →₀ ℕ) : weight D.poleOrder (mapDomain D.merge γ) =
      weight D.poleOrder γ + γ (D.varY D.letter) * D.card := by
    simpa [weight_single] using congrArg (weight D.poleOrder) (h_merge_add γ)
  have h_sum : weight D.poleOrder α + β (D.varY D.letter) * D.card =
      weight D.poleOrder α + α (D.varY D.letter) * D.card := by
    rw [← h_pole_merge, ← h_merge, h_pole_merge, h_weight]
  have h_exponent : β (D.varY D.letter) = α (D.varY D.letter) := by
    simpa [card, T.prime.ne_zero] using h_sum
  refine add_right_cancel (b := single (D.varX D.letter) (α (D.varY D.letter))) ?_
  rw [← h_merge_add α, ← h_merge, ← h_exponent, h_merge_add β]

/-- Put `i = D.letter`. In each letter `s`, `X_s = D.varX s` and `Y_s = D.varY s` are the two
variables of the root. The weights `D.poleOrder` are `q P_s` at `X_s` and `0` at the other
variables, where `q = D.card = P ^ N` and `P_s = D.frobPower s = P ^ (s - i).val` for `P = T.P`. In
`f` substitute `D.mainSubst`, which sends `Y_i` to `X_i` and any other variable `z` to
`t ^ D.poleOrder z * z`. Take the coefficient, a polynomial in `t`, of the monomial obtained from
`x ^ α` by writing `X_i` for `Y_i` (`D.mergedCoeff α`). Its coefficient of `t ^ d`, with `d` the
weight of `α` for `D.poleOrder`, is the coefficient of `x ^ α` in `f`: no other monomial of `f`
contributes to it. -/
lemma coeff_mergedCoeff_aeval_mainSubst {T : FrobeniusCycle N W R} {D : T.RootAt k}
    (α : Fin k × ZMod N →₀ ℕ) (f : MvPolynomial (Fin k × ZMod N) R) :
    (D.mergedCoeff α (aeval D.mainSubst f)).coeff (weight D.poleOrder α) = f.coeff α := by
  induction f using MvPolynomial.induction_on' with
  | monomial β r =>
    have h_image : aeval D.mainSubst (monomial β r) =
        monomial (mapDomain D.merge β) (monomial (single () (weight D.poleOrder β)) r) := by
      simp [mainSubst, aeval_monomial, X, C_mul_monomial, monomial_pow, Finsupp.prod,
        ← monomial_sum_prod, mapDomain, weight_apply, Finsupp.sum, single_finsetSum]
    have h_iff : mapDomain D.merge β = mapDomain D.merge α ∧
        weight D.poleOrder β = weight D.poleOrder α ↔ β = α :=
      ⟨fun h ↦ eq_of_mapDomain_merge_eq h.left h.right, fun h ↦ by simp [h]⟩
    rw [h_image, mergedCoeff, coeff_uniqueAlgEquiv, coeff_monomial, coeff_monomial]
    split_ifs <;> simp_all [coeff_monomial]
  | add p p' hp hp' => simp [mergedCoeff_add, hp, hp']

/-- Zeros against degree. Let `w = T.sqrtPrime`, a square root of the prime `T.p` in `R`, let
`i = D.letter` and let `q = D.card = P ^ N` be the number of residue classes of `W`. In each letter
`s`, `X_s = D.varX s` and `Y_s = D.varY s` are the variables with the indices `a = D.fst`,
`a' = D.snd` if `s` is even and in reverse order if it is odd. Let the weights `c` rise from `X_s`
to `Y_s` by amounts in `[1 / 2, 1]`. Suppose that in all translates of `f` by `SL₂(W)`, placed in
the rows and columns `a`, `a'` (`rootSL`), each term has `w`-adic order plus `c`-weight at least
`l + c · α`, and that `w ^ (l + 1)` does not divide the coefficient of `x ^ α` in `f`.

Let `ν` be the weight of `α` for `D.zeroOrder`, which is `q` at `Y_i` and `P_s = P ^ (s - i).val` at
`Y_s` for `s ≠ i`, and `q ν'` its weight for `D.poleOrder`, which is `q P_s` at `X_s`; both weights
vanish at all other variables. Then `ν q ≤ q ν'`. -/
lemma HasBoundedIncrements.weight_zeroOrder_mul_card_le [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c)
    {f : MvPolynomial (Fin k × ZMod N) R} {α : Fin k × ZMod N →₀ ℕ} {l : ℕ}
    (h_least : ∀ g ∈ rootSL W D.fst D.snd,
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c (l + weight c α))
    (h_not_dvd : ¬T.sqrtPrime ^ (l + 1) ∣ f.coeff α) :
    weight D.zeroOrder α * D.card ≤ weight D.poleOrder α := by
  -- `Φ` is the auxiliary binary form of degree `ν + q ν'` in the affine coordinate `t`, modulo
  -- `w ^ (l + 1)`. It vanishes to order exactly `ν` at infinity, that is, it has the degree
  -- `q ν'`, and to order at least `ν` at the other `q` rational points.
  let p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
    aeval (D.mainSubst - D.crossSubst) f
  let Φ : Polynomial (R ⧸ Ideal.span {T.sqrtPrime ^ (l + 1)}) :=
    (D.mergedCoeff α p).map (Ideal.Quotient.mk _)
  have h_slope : 0 < D.slope c := hc.slope_pos
  obtain ⟨h_infinity, h_cross⟩ :
      p ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (l + weight c α) ∧ p - aeval
        D.mainSubst f ∈
        T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (l + weight c α + 20⁻¹) :=
    hc.aeval_mem_and_sub_mem_iteratedGaussFiltration (by simpa using h_least 1 (one_mem _))
  have h_merge_weight : c (D.varX D.letter) - D.poleOrder (D.varX D.letter) * -D.slope c =
      c (D.varY D.letter) - D.poleOrder (D.varY D.letter) * -D.slope c := by simp [card_mul_slope]
  -- Modulo `w ^ (l + 1)` the coefficient of `t ^ (q ν')` is the coefficient of `x ^ α` in `f`.
  have h_top : T.sqrtPrime ^ (l + 1) ∣ (D.mergedCoeff α p).coeff (weight D.poleOrder α) - f.coeff
    α := by
    rw [← coeff_mergedCoeff_aeval_mainSubst (D := D), ← Polynomial.coeff_sub, ← mergedCoeff_sub]
    exact pow_dvd_coeff_mergedCoeff _ h_cross h_merge_weight (by linarith)
  have Φ_ne : Φ ≠ 0 := by
    refine fun hΦ ↦ h_not_dvd ((dvd_sub_right ?_).1 h_top)
    simpa [Φ, eq_zero_iff_dvd] using Polynomial.ext_iff.1 hΦ (weight D.poleOrder α)
  have Φ_deg : Φ.natDegree ≤ weight D.poleOrder α := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_
    have h_gap : weight D.poleOrder α * D.slope c < j * D.slope c := by gcongr
    rw [Polynomial.coeff_map, eq_zero_iff_dvd]
    exact pow_dvd_coeff_mergedCoeff j h_infinity h_merge_weight (by linarith)
  have Φ_zero (r : W) : Polynomial.X ^ weight D.zeroOrder α ∣
      Φ.taylor (((Ideal.Quotient.mk _).comp (T.embedding D.letter)) r) := by
    refine Polynomial.X_pow_dvd_iff.2 fun j hj ↦ ?_
    have h_gap : j * D.slope c < weight D.zeroOrder α * D.slope c := by gcongr
    have h_shift : shiftCoeff _ (T.embedding D.letter r) p ∈
        T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (l + weight c α) :=
      hc.shiftCoeff_aeval_mem r (h_least _ (inv_mem (D.swapTransvection_mem_rootSL r)))
    rw [RingHom.comp_apply, ← Polynomial.map_taylor, ← mergedCoeff_shiftCoeff, Polynomial.coeff_map,
      eq_zero_iff_dvd]
    exact pow_dvd_coeff_mergedCoeff j h_shift (by simp [card_mul_slope]) (by linarith)
  calc weight D.zeroOrder α * D.card
      = weight D.zeroOrder α * Nat.card (IsLocalRing.ResidueField W) := by
        rw [T.card_residueField, card]
    _ ≤ Φ.natDegree := stepanov_count _ _ Φ_ne Φ_zero
    _ ≤ weight D.poleOrder α := Φ_deg

end FrobeniusCycle.RootAt

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [NeZero N] [CommRing W] [IsLocalRing W]

/-- The root lemma. Let `T` be a Frobenius cycle: ring maps `ι_s : W → R` for the letters `s ∈ ℤ/N`,
alternately even and odd, with `ι_{s+1} ≡ ι_s ^ P` modulo a prime `p`, where `P = T.P` is a power of
`p` and `W` has `q = P ^ N` residue classes, and a square root `w = T.sqrtPrime` of `p` in `R`.

Let `a ≠ a'`. In the letter `s` let `Y_s = T.rootVar a a' s` be the variable `(a', s)` for even and
`(a, s)` for odd `s`, and let `X_s = T.rootVar a' a s` be the other of the two. Let the weights `c`
of the variables rise from `X_s` to `Y_s` by amounts in `[1 / 2, 1]`. Suppose that in all translates
of `f` by `SL₂(W)` in the rows and columns `a`, `a'` each term has `w`-adic order plus weight at
least `l + c · α`, and that `w ^ (l + 1)` does not divide the coefficient of `x ^ α` in `f`. Then
the defect of `α` at the letter `i` is at most `0`.

These bounds along the roots are Pieri's inequalities for the exponent of a term that is least among
all translates. -/
theorem FrobeniusCycle.defect_nonpos_of_extreme_term (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (ha : a ≠ a') {c : Fin k × ZMod N → ℝ}
    (hc : ∀ s : ZMod N, c (T.rootVar a a' s) - c (T.rootVar a' a s) ∈ Set.Icc 2⁻¹ 1)
    {f : MvPolynomial (Fin k × ZMod N) R} {α : Fin k × ZMod N →₀ ℕ} {l : ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c (l + weight c α))
    (h_not_dvd : ¬T.sqrtPrime ^ (l + 1) ∣ f.coeff α) : weight (T.defectWeight i a a') α ≤ 0 := by
  let D : T.RootAt k := ⟨i, a, a', ha⟩
  -- Stepanov's count gives `ν q ≤ q ν'`, and the defect is `(ν - ν') / (q - 1)`.
  have h_count : weight D.zeroOrder α * D.card ≤ weight D.poleOrder α :=
    RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le (D := D) hc h_least h_not_dvd
  have h_card : (1 : ℝ) < D.card := by simpa [RootAt.card] using T.one_lt_q
  have h_defect : weight (T.defectWeight D.letter D.fst D.snd) α =
      (weight D.zeroOrder α - weight D.poleOrder α / D.card) / (D.card - 1) := by
    simp [weight_eq_sum, D.defectWeight_eq, mul_sub, mul_div, ← Finset.sum_div]
  refine h_defect.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by linarith))
  exact (le_div_iff₀ D.cast_card_pos).2 (mod_cast h_count)

/-! ### Consequences -/

/-- The translate of a polynomial `f` by `g` in `GL_k(W)` has total degree at most that of `f`. -/
lemma FrobeniusCycle.totalDegree_polyAction_le (T : FrobeniusCycle N W R) (g : GL (Fin k) W)
    (f : MvPolynomial (Fin k × ZMod N) R) : (T.polyAction g f).totalDegree ≤ f.totalDegree := by
  have h_linear (x : Fin k × ZMod N) : (T.polyAction g (X x)).IsHomogeneous 1 := by
    rw [polyAction_X]
    exact .sum _ _ 1 fun b _ ↦ isHomogeneous_C_mul_X _ (b, x.2)
  have h_term (α : Fin k × ZMod N →₀ ℕ) :
      (T.polyAction g (monomial α (f.coeff α))).IsHomogeneous (1 * α.degree) := by
    rw [aeval_unique (T.polyAction g)]
    exact (isHomogeneous_monomial _ rfl).aeval _ h_linear
  conv_lhs => rw [f.as_sum, map_sum]
  exact totalDegree_finsetSum_le fun α hα ↦
    (h_term α).totalDegree_le.trans ((one_mul _).trans_le (le_totalDegree hα))

/-- For the variable weights `fun x ↦ depth x - T.defectWeight i a a' x / 3`, the weight of `α` is
`weight depth α` minus a third of `weight (T.defectWeight i a a') α`. -/
lemma FrobeniusCycle.weight_sub_defectWeight_div_three (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (depth : Fin k × ZMod N → ℝ) (α : Fin k × ZMod N →₀ ℕ) :
    weight (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) α =
      weight depth α - weight (T.defectWeight i a a') α / 3 := by
  simp [weight_eq_sum, mul_sub, mul_div, ← Finset.sum_div]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.FrobeniusFactors
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.Finsupp _root_.SetLike _root_.GRHReadable.New.IsRealFiltration _root_.Ideal.Quotient _root_.Fintype _root_.Function _root_.List _root_.GRHReadable.Nat _root_.Nat _root_.List.Nat

variable {N k : ℕ} {W O R : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [CommRing R] (T : FrobeniusCycle N W O)

/-! ### The substitution and the weights -/

/-- The generic matrix of the copy `s - d`, whose entries are the variables `X (s - d, b, c)`, with
its entries raised to the power `P ^ d`. -/
abbrev frobGenericMatrix (s : ZMod N) (d : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (ZMod N × Fin k × Fin k) O) :=
  of fun b c : Fin k ↦ X (s - d, b, c) ^ T.P ^ d

/-- The matrix `M` if the letter `s` is even, and the transposed adjugate of `M` if `s` is odd. -/
def parityCofactor (s : ZMod N) (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin k) (Fin k) R :=
  if T.isEven s then M else M.adjugateᵀ

/-- The matrix of the letter `s` in `substitutionOperator`. Its row `b` is row `b` of
`T.parityCofactor s` of the product `ψ s (m - 1) * ⋯ * ψ s 0`, where `m = ℓ + 1` if the variable
`(b, s)` is deep (`T.deepIndicator r (b, s) = 1`) and `m = ℓ` if not. -/
def substitutionLetterMatrix (r ℓ : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R) (s : ZMod N) :
    Matrix (Fin k) (Fin k) R :=
  of fun b c : Fin k ↦
    T.parityCofactor s ((range (ℓ + T.deepIndicator r (b, s))).map (ψ s)).reverse.prod b c

/-- Conjugation `M ↦ ι(h) M ι(h)⁻¹` by the image of `h` under `ι = T.embedding s`. -/
def letterConj (h : GL (Fin k) W) (s : ZMod N) :
    Matrix (Fin k) (Fin k) O →* Matrix (Fin k) (Fin k) O where
  toFun M := h.val.map (T.embedding s) * M * h⁻¹.val.map (T.embedding s)
  map_one' := by simp
  map_mul' := by simp [mul_assoc, ← (h.val⁻¹.map _).mul_assoc]

/-! ### Levels of the entries in a filtration -/

/-! ### Degrees -/

end New.FrobeniusCycle

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.InvariantAverage
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Finsupp _root_.Module _root_.Matrix.Module _root_.LinearMap _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype

/-! ### Multinomial coefficients and adjoint substitutions -/

/-! ### Conjugation and averages -/

/-- Conjugation (`conjSubst`) by the diagonal matrix `diagGL u` with unit entries `u i` scales the
variable `X (i, j)` by `ι ((u i)⁻¹ * u j)`. -/
lemma conjSubst_diagGL_X {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (u : Fin k → Wˣ) (v : Fin k × Fin k) :
    conjSubst ι (diagGL u) (X v) =
      ι ((u v.1)⁻¹ * u v.2 : Wˣ) • (X v : MvPolynomial (Fin k × Fin k) O) := by
  rw [conjSubst, ← map_inv diagGL, coe_diagGL, coe_diagGL]
  simp [linSubst, sum_prod_type, diagonal_apply, apply_ite ι]

/-- Let `ι : W → O` be a map of commutative rings, `u` a unit of `W`, and `a` the diagonal matrix
with entries `u ^ ρ i`. The substitution `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` of the matrix of
variables multiplies the monomial `α` by `ι u ^ e`, where `e` is the column weight
`∑ α (i, j) • ρ j` less the row weight `∑ α (i, j) • ρ i`. -/
lemma conjSubst_diagGL_zpow_monomial {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (u : Wˣ) (ρ : Fin k → ℤ) (α : Fin k × Fin k →₀ ℕ) :
    conjSubst ι (diagGL fun i : Fin k ↦ u ^ ρ i) (monomial α 1) =
      (Units.map (ι : W →* O) u ^ (weight (fun v : Fin k × Fin k ↦ ρ v.2) α -
        weight (fun v : Fin k × Fin k ↦ ρ v.1) α) : Oˣ).val •
          (monomial α 1 : MvPolynomial (Fin k × Fin k) O) := by
  set u' : Oˣ := Units.map (ι : W →* O) u
  set e : ℤ := weight (fun v : Fin k × Fin k ↦ ρ v.2) α - weight (fun v : Fin k × Fin k ↦ ρ v.1) α
  have h_factor (i j : Fin k) : ι ((u ^ ρ i)⁻¹ * u ^ ρ j : Wˣ) = (u' ^ (ρ j - ρ i) : Oˣ) := by
    simp [u', _root_.zpow_sub, mul_comm, ← map_zpow]
  have h_prod : ∏ v : Fin k × Fin k, (u' ^ (ρ v.2 - ρ v.1)) ^ α v = u' ^ e := by
    simp [e, ← zpow_natCast, ← _root_.zpow_mul, prod_zpow_eq_zpow_sum, weight_eq_sum, sub_mul,
      mul_comm (α _ : ℤ)]
  simp only [monomial_eq, C_1, one_mul, prod_fintype _ _ fun _ ↦ pow_zero _, map_prod, map_pow,
    conjSubst_diagGL_X, h_factor, smul_pow, prod_smul, ← h_prod, Units.coe_prod,
    Units.val_pow_eq_pow_val]

/-- Let `ι : W → O` be a ring map from a local ring to a domain of characteristic `0` in which
`p > 0` is not a unit. Let `levi W τ` be the group of the `a ∈ GL_k(W)` with `a i j = 0` whenever
the labels `τ i` and `τ j` differ, and let the linear form `I` on polynomials in the entries of a
matrix `X` be invariant under the substitutions `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` for `a` in
this group. Then `I` vanishes on the monomials `α` whose row weight `∑ α (i, j) • ρ i` and column
weight `∑ α (i, j) • ρ j` differ. -/
lemma apply_monomial_eq_zero_of_weight_ne {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) [IsDomain O] [CharZero O] {p : ℕ} (hp_pos : 0 < p)
    (hp : ¬IsUnit (p : O)) (ρ : Fin k → ℤ) {I : Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ a ∈ levi W τ, ∀ ψ : MvPolynomial (Fin k × Fin k) O, I (conjSubst ι a ψ) = I ψ)
    {α : Fin k × Fin k →₀ ℕ}
    (hα : weight (fun v : Fin k × Fin k ↦ ρ v.1) α ≠ weight (fun v : Fin k × Fin k ↦ ρ v.2) α) :
    I (monomial α 1) = 0 := by
  -- Conjugation by `diag ((1 + p) ^ ρ i)` multiplies the monomial by `(1 + p) ^ e`, where `e` is
  -- the column weight less the row weight, and `1 + p` is not a root of unity.
  have h_unit : IsUnit (1 + p : W) := by
    simpa using (isUnit_or_isUnit_one_sub_self (-p : W)).resolve_left
      fun h ↦ hp (by simpa using h.map ι)
  let u : Oˣ := Units.map ι h_unit.unit
  have h_levi : diagGL (fun i : Fin k ↦ h_unit.unit ^ ρ i) ∈ levi W τ := fun i j hij ↦ by
    simp [ne_of_apply_ne τ hij]
  have h_order : ¬IsOfFinOrder u := fun h ↦ by
    obtain ⟨m, hm_pos, hm⟩ := h.exists_pow_eq_one
    have h_cast : (((1 + p) ^ m : ℕ) : O) = (1 : ℕ) := by simpa [u] using congrArg Units.val hm
    exact (Nat.one_lt_pow hm_pos.ne' (by lia)).ne' (Nat.cast_injective h_cast)
  let e : ℤ := weight (fun v : Fin k × Fin k ↦ ρ v.2) α - weight (fun v : Fin k × Fin k ↦ ρ v.1) α
  have h_ne : (u ^ e : Oˣ).val ≠ 1 := fun h ↦
    h_order (isOfFinOrder_iff_zpow_eq_one.2 ⟨e, sub_ne_zero.2 hα.symm, Units.ext h⟩)
  have h_inv : (u ^ e : Oˣ).val * I (monomial α 1) = I (monomial α 1) := by
    rw [← smul_eq_mul, ← map_smul, ← conjSubst_diagGL_zpow_monomial, hI _ h_levi]
  exact (mul_left_eq_self₀.1 h_inv).resolve_left h_ne

/-- The linear form `I` on polynomials over `O` in the entries of a `k × k` matrix `X` is an average
for the Levi subgroup `L(W) = levi W τ` of the `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`,
which acts by the substitutions `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)`. A monomial `α` is bad if
its row weight `∑ α (i, j) • ρ i` exceeds `t`; `c` scales the evaluation at the matrix `1`, and `D`
bounds the degree. If `W` is local and `O` is a domain of characteristic `0` in which some `p > 0`
is not a unit, then by invariance `I` also vanishes on the monomials whose row weight and column
weight differ (`apply_monomial_eq_zero_of_weight_ne`). -/
structure IsAverage {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O)
    (ρ : Fin k → ℤ) (t : ℤ) (c : O) (D : ℕ)
    (I : Dual O (MvPolynomial (Fin k × Fin k) O)) : Prop where
  /-- `I` is invariant under conjugation by `L(W)`. -/
  map_conjSubst : ∀ a ∈ levi W τ, ∀ ψ : MvPolynomial (Fin k × Fin k) O, I (conjSubst ι a ψ) = I ψ
  /-- `I` vanishes on bad monomials. -/
  map_monomial_eq_zero : ∀ α : Fin k × Fin k →₀ ℕ,
    t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → I (monomial α 1) = 0
  /-- If `ψ` has degree at most `D` and the bad monomials of all its conjugates have coefficients
  in the ideal `J`, then `I ψ ≡ c * ψ(1)` modulo `J`. -/
  sub_evalAtOne_mem : ∀ (J : Ideal O) (ψ : MvPolynomial (Fin k × Fin k) O), ψ.totalDegree ≤ D →
    (∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) →
    I ψ - evalAtOne c ψ ∈ J

section SchurAlgebra

/-- The values of the monomials of degree `d` at the point `a` of the Levi subgroup, mapped to `O`
by `ι`. The variable `X (j, i)` takes the value `a i j`, as in `Matrix.vec`. -/
noncomputable def leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) (d : ℕ) (a : levi W τ) : Monomials (Fin k × Fin k) d → O :=
  fun γ ↦ aeval (ι ∘ vec (a.val : Matrix (Fin k) (Fin k) W)) (monomial γ.val (1 : O))

/-- The generic block matrix evaluated at a point `a` of the Levi subgroup is `a`. -/
lemma leviGeneric_map_eval {k : ℕ} {W : Type} [CommRing W] (τ : Fin k → ℕ) (a : levi W τ) :
    (leviGeneric W τ).map (eval (vec (a.val : Matrix (Fin k) (Fin k) W))) = a.val := by
  ext i j
  by_cases hij : τ i = τ j
  · simp [leviGeneric, hij]
  · simp [leviGeneric, hij, a.prop i j hij]

/-- The image in the Schur algebra of a point `a` of the Levi subgroup (`leviMonomialValues` lists
the values of the monomials at `a`) is the `d`-th tensor power of `ι(a)`. -/
lemma schurMap_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {d : ℕ} (a : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d a) =
      kroneckerPi fun _ : Fin d ↦ (a.val : Matrix (Fin k) (Fin k) W).map ι := by
  rw [← leviGeneric_map_eval τ a]
  exact schurMap_aeval τ ι _

/-- For `a` in the Levi subgroup, the entries `a⁻¹ s j` and `a i t` vanish off the blocks, so on
their product the conditions `τ i = τ j` and `τ t = τ s` agree. -/
lemma ite_inv_mul_eq_of_mem_levi {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {a : GL (Fin k) W} (ha : a ∈ levi W τ) (i j s t : Fin k) :
    (if τ i = τ j then ι (a⁻¹.val s j) * ι (a.val i t) else 0) =
      if τ t = τ s then ι (a⁻¹.val s j) * ι (a.val i t) else 0 := by
  have h_inv : τ s ≠ τ j → a⁻¹.val s j = 0 := inv_mem ha s j
  have h_val : τ i ≠ τ t → a.val i t = 0 := ha i t
  grind

/-- Let `a ∈ GL_k(W)` lie in the Levi subgroup `levi W τ`. Let `G = leviGeneric O τ` be the matrix
with the variable `X (j, i)` at `(i, j)` if `τ i = τ j` and `0` otherwise. The linear substitution
of the variables (`linSubst`) by the transpose of the Kronecker product of `ι(a⁻¹)ᵀ` and `ι(a)`
takes `G` to `ι(a) * G * ι(a⁻¹)`. -/
lemma leviGeneric_map_linSubst_transpose {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {a : GL (Fin k) W} (ha : a ∈ levi W τ) :
    (leviGeneric O τ).map (linSubst (a⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val)ᵀ) =
      (a.val.map ι).map C * leviGeneric O τ * (a⁻¹.val.map ι).map C := by
  ext1 i j
  calc _ = ∑ s, ∑ t, (if τ i = τ j then ι (a⁻¹.val s j) * ι (a.val i t) else 0) • X (s, t) := by
        by_cases hij : τ i = τ j <;> simp [leviGeneric, linSubst, sum_prod_type, hij]
    _ = ∑ s, ∑ t, (if τ t = τ s then ι (a⁻¹.val s j) * ι (a.val i t) else 0) • X (s, t) := by
        simp only [ite_inv_mul_eq_of_mem_levi τ ι ha i j]
    _ = _ := by
        simp [leviGeneric, Matrix.mul_apply, Finset.mul_sum, apply_ite, ← C_mul', mul_comm,
          mul_left_comm]

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `(O ^ k)^{⊗ d}` whose entry at the
multi-indices `(i, j)` is `η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if
`τ (i l) = τ (j l)` for all `l`, and `0` otherwise. Assume `IsAdjointWeight η`: the linear
substitutions by a matrix and by its transpose are adjoint for the diagonal form with
`⟨x ^ α, x ^ α⟩ = η α`. Let `a ∈ GL_k(W)` have `a i j = 0` whenever `τ i ≠ τ j`. Then the
substitution `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` in `ψ` conjugates `ψ♯` by
`schurMap O τ d (leviMonomialValues τ ι d a)`, which is the tensor power `ι(a)^{⊗ d}`. -/
lemma dualOperator_conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {d : ℕ} {η : (Fin k × Fin k →₀ ℕ) → O} (h_adj : IsAdjointWeight η)
    (a : levi W τ) (ψ : MvPolynomial (Fin k × Fin k) O) :
    dualOperator τ η d (conjSubst ι a.val ψ) =
      schurMap O τ d (leviMonomialValues τ ι d a) * dualOperator τ η d ψ *
        schurMap O τ d (leviMonomialValues τ ι d a⁻¹) := by
  let P : Matrix (Fin d → Fin k) (Fin d → Fin k) O := schurMap O τ d (leviMonomialValues τ ι d a)
  let P' : Matrix (Fin d → Fin k) (Fin d → Fin k) O := schurMap O τ d (leviMonomialValues τ ι d a⁻¹)
  -- Both sides are linear in `ψ`, so it is enough to treat a monomial.
  suffices h_lin : dualOperator τ η d ∘ₗ conjSubst ι a.val =
      mulLeftRight O (P, P') ∘ₗ dualOperator τ η d from LinearMap.congr_fun h_lin ψ
  refine linearMap_ext fun α ↦ ext_ring ?_
  let A : Matrix (Fin k × Fin k) (Fin k × Fin k) O :=
    a.val⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val.val
  have h_factor : (leviGeneric O τ).map (linSubst Aᵀ) =
      (a.val.val.map ι).map C * leviGeneric O τ * (a.val⁻¹.val.map ι).map C :=
    leviGeneric_map_linSubst_transpose τ ι a.prop
  have h_tensor : (leviTensor O τ d).map (linSubst Aᵀ) = P.map C * leviTensor O τ d * P'.map C :=
    calc _ = kroneckerPi fun _ : Fin d ↦ (leviGeneric O τ).map (linSubst Aᵀ) :=
          (kroneckerPi_map (fun _ : Fin d ↦ leviGeneric O τ) (linSubst Aᵀ).toRingHom).symm
      _ = _ := by
          simp only [h_factor, P, P', schurMap_leviMonomialValues, leviTensor, ← kroneckerPi_map,
            ← kroneckerPi_mul, InvMemClass.coe_inv]
  -- Adjointness moves the substitution, transposed, onto the entries of `leviTensor`.
  calc dualOperator τ η d (conjSubst ι a.val (monomial α 1))
      = (leviTensor O τ d).map ((η α • lcoeff O α) ∘ₗ (linSubst Aᵀ).toLinearMap) := by
        rw [← schurMap_apply_monomial, dualOperator_apply]
        congr 1
        ext γ
        rw [scaledCoeff_apply, conjSubst]
        exact h_adj A γ α
    _ = P * dualOperator τ η d (monomial α 1) * P' := by
        rw [dualOperator_monomial, ← map_C_mul_mul_C, ← h_tensor, Matrix.map_map,
          LinearMap.coe_comp, AlgHom.coe_toLinearMap]

/-- The product of two points of the Levi subgroup goes to the product of their images in the
Schur algebra of degree `d`, which are the tensor powers of their images under `ι`. -/
lemma schurMap_leviMonomialValues_mul {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (a a' : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d (a * a')) =
      schurMap O τ d (leviMonomialValues τ ι d a) *
        schurMap O τ d (leviMonomialValues τ ι d a') := by
  simp [schurMap_leviMonomialValues, ← kroneckerPi_mul]

/-- The images of `a⁻¹` and `a` in the Schur algebra of degree `d` are inverse matrices. -/
lemma schurMap_leviMonomialValues_inv_mul {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (a : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d a⁻¹) * schurMap O τ d (leviMonomialValues τ ι d a) =
      1 := by
  simp [← schurMap_leviMonomialValues_mul, schurMap_leviMonomialValues τ ι 1]

/-- The points of the Levi subgroup `levi W τ` span the Schur algebra of degree `d`, if the residue
field of `W` is finite with at least `d + k` elements. A submodule `V` is `⊤` as soon as it contains
every `c` with the same `schurMap O τ d` image as some `leviMonomialValues τ ι d a`. -/
lemma eq_top_of_schurMap_eq_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (V : Submodule O (Monomials (Fin k × Fin k) d → O))
    (hV : ∀ {c : Monomials (Fin k × Fin k) d → O} (a : levi W τ),
      schurMap O τ d c = schurMap O τ d (leviMonomialValues τ ι d a) → c ∈ V) :
    V = ⊤ := by
  -- The block part of a matrix lies in the Levi subgroup if its determinant is a unit.
  have h_unit_one :
      IsUnit (eval (vec (1 : Matrix (Fin k) (Fin k) W)) (leviGeneric W τ).det) := by
    simp [RingHom.map_det, show (leviGeneric W τ).map (eval (vec 1)) = 1 from
      leviGeneric_map_eval τ 1]
  refine eq_top_of_eval_monomial ι d (isHomogeneous_det_leviGeneric τ) hW h_unit_one
    fun b hb ↦ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hb
  let g : GL (Fin k) W := GeneralLinearGroup.mk'' ((leviGeneric W τ).map (eval b)) hb
  have hg_levi : g ∈ levi W τ := by
    intro i j hij
    simp [g, leviGeneric, hij]
  have h_point : schurMap O τ d (fun γ ↦ aeval (ι ∘ b) (monomial γ.val (1 : O))) =
      schurMap O τ d (leviMonomialValues τ ι d ⟨g, hg_levi⟩) :=
    (schurMap_aeval τ ι b).trans (schurMap_leviMonomialValues τ ι ⟨g, hg_levi⟩).symm
  simpa [eval_monomial, aeval_monomial] using hV ⟨g, hg_levi⟩ h_point

/-- Let `levi W τ` be the group of the `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`; the
matrix `schurMap O τ d (leviMonomialValues τ ι d a)` is the tensor power `ι(a)^{⊗ d}`. Let
`U₊ = largeWeightSubmodule O τ ρ t d ⊆ (O ^ k)^{⊗ d}` be generated, under the Schur algebra of this
group, by the basis tensors `j` with `∑ l, ρ (j l) > t`. If the residue field of `W` is finite with
at least `d + k` elements, the images of these tensors under the `ι(a)^{⊗ d}` already span `U₊`: it
lies in every submodule `N` that contains them. -/
lemma largeWeightSubmodule_le_of_forall_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W]
    [IsLocalRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ}
    (hW : d + k ≤ Nat.card (ResidueField W)) {ρ : Fin k → ℤ} {t : ℤ}
    {N : Submodule O ((Fin d → Fin k) → O)}
    (hN : ∀ (a : levi W τ) (j : Fin d → Fin k), t < ∑ l : Fin d, ρ (j l) →
      schurMap O τ d (leviMonomialValues τ ι d a) *ᵥ Pi.single j 1 ∈ N) :
    largeWeightSubmodule O τ ρ t d ≤ N := by
  refine iSup_le fun ⟨j, hj⟩ ↦ range_le_iff_comap.2 ?_
  refine eq_top_of_schurMap_eq_leviMonomialValues τ ι hW (N.comap (tensorOrbit O τ j))
    fun {c} a hc ↦ ?_
  simpa only [mem_comap, tensorOrbit_apply, hc] using hN a j hj

/-- The matrices `schurMap O τ d c`, for vectors `c` indexed by the monomials of degree `d` in the
entries of a `k × k` matrix, form the Schur algebra of the Levi subgroup whose blocks are the fibres
of `τ`. The submodule `largeWeightSubmodule O τ ρ t d` of `(O ^ k)^{⊗ d}` is spanned by the images
under these matrices of the basis tensors `j` with `∑ l, ρ (j l) > t`. If the residue field of `W`
is finite with at least `d + k` elements, each of these matrices keeps the submodule. -/
lemma schurMap_mem_largeWeightSubmodule {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (c : Monomials (Fin k × Fin k) d → O) :
    ∀ v ∈ largeWeightSubmodule O τ ρ t d,
      (schurMap O τ d c).toLin' v ∈ largeWeightSubmodule O τ ρ t d := by
  let U : Submodule O ((Fin d → Fin k) → O) := largeWeightSubmodule O τ ρ t d
  -- The vectors `c` whose image in the Schur algebra preserves `U` form a submodule.
  let S : Submodule O (Monomials (Fin k × Fin k) d → O) :=
    (U.compatibleMaps U).comap (toLin'.toLinearMap ∘ₗ schurMap O τ d)
  -- By density twice, it is enough to multiply two points of the Levi subgroup.
  have h_top : S = ⊤ := by
    refine eq_top_of_schurMap_eq_leviMonomialValues τ ι hW S fun {c'} a hc' ↦ ?_
    change U ≤ U.comap (schurMap O τ d c').toLin'
    rw [hc']
    refine largeWeightSubmodule_le_of_forall_leviMonomialValues τ ι hW fun a' j hj ↦ ?_
    rw [mem_comap, toLin'_apply, mulVec_mulVec, ← schurMap_leviMonomialValues_mul]
    exact schurMap_mulVec_single_mem_largeWeightSubmodule τ hj (leviMonomialValues τ ι d (a * a'))
  exact h_top.ge (mem_top (x := c))

/-- The action of the Schur algebra on `U₊ = largeWeightSubmodule O τ ρ t d`, the submodule of the
`d`-th tensor power of `O ^ k` that it generates from the basis tensors `j` of weight
`∑ l, ρ (j l) > t`. The vector `c` acts by the restriction of the matrix `schurMap O τ d c`; the
ring map `ι` and the bound `hW` serve only to show that this matrix keeps `U₊`. -/
noncomputable def largeWeightRep {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) :
    (Monomials (Fin k × Fin k) d → O) →ₗ[O] End O (largeWeightSubmodule O τ ρ t d) where
  toFun c := (schurMap O τ d c).toLin'.restrict (schurMap_mem_largeWeightSubmodule τ ι hW ρ t c)
  map_add' := by simp [LinearMap.ext_iff, restrict_apply]
  map_smul' := by simp [LinearMap.ext_iff, restrict_apply]

lemma coe_largeWeightRep_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (c : Monomials (Fin k × Fin k) d → O) (v : largeWeightSubmodule O τ ρ t d) :
    (largeWeightRep τ ι hW ρ t c v : (Fin d → Fin k) → O) = schurMap O τ d c *ᵥ v.val :=
  rfl

end SchurAlgebra

section Trace

/-- The trace on `U₊ = largeWeightSubmodule O τ ρ t d` of the operator `ψ♯ = dualOperator τ η d ψ`,
which keeps `U₊` because it lies in the Schur algebra (`schurMap_mem_largeWeightSubmodule`). -/
noncomputable def largeWeightTrace {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) : Dual O (MvPolynomial (Fin k × Fin k) O) :=
  trace O (largeWeightSubmodule O τ ρ t d) ∘ₗ largeWeightRep τ ι hW ρ t ∘ₗ scaledCoeff η d

/-- `largeWeightTrace` at `ψ` is the trace on `U₊ = largeWeightSubmodule O τ ρ t d` of the action
(`largeWeightRep`) of the vector `scaledCoeff η d ψ`, whose entries are the coefficients of degree
`d` of `ψ` times the weights `η`. -/
lemma largeWeightTrace_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    largeWeightTrace τ ι hW ρ t η ψ =
      trace O (largeWeightSubmodule O τ ρ t d) (largeWeightRep τ ι hW ρ t (scaledCoeff η d ψ)) :=
  rfl

/-- The part of degree `d` of the average: the trace of `ψ♯ = dualOperator τ η d ψ` on the whole
tensor power `(O ^ k)^{⊗ d}` minus its trace on `U₊ = largeWeightSubmodule O τ ρ t d`. -/
noncomputable def averagePart {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) : Dual O (MvPolynomial (Fin k × Fin k) O) :=
  traceLinearMap (Fin d → Fin k) O O ∘ₗ dualOperator τ η d - largeWeightTrace τ ι hW ρ t η

lemma averagePart_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    averagePart τ ι hW ρ t η ψ = (dualOperator τ η d ψ).trace - largeWeightTrace τ ι hW ρ t η ψ :=
  rfl

/-- Let the residue field of `W` be finite with at least `d + k` elements, and let the substitutions
by a matrix and by its transpose be adjoint for the diagonal form `⟨x ^ α, x ^ α⟩ = η α`
(`IsAdjointWeight`). Then `averagePart` does not change under the substitution
`conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)`, for `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`. -/
lemma averagePart_conjSubst {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (h_adj : IsAdjointWeight η) (a : levi W τ)
    (ψ : MvPolynomial (Fin k × Fin k) O) :
    averagePart τ ι hW ρ t η (conjSubst ι a.val ψ) = averagePart τ ι hW ρ t η ψ := by
  -- The point `a` acts by an automorphism on the tensor power and on `U₊`, and both traces are
  -- invariant under conjugation by it.
  let u : End O (largeWeightSubmodule O τ ρ t d) :=
    largeWeightRep τ ι hW ρ t (leviMonomialValues τ ι d a)
  let u' : End O (largeWeightSubmodule O τ ρ t d) :=
    largeWeightRep τ ι hW ρ t (leviMonomialValues τ ι d a⁻¹)
  have h_conj : largeWeightRep τ ι hW ρ t (scaledCoeff η d (conjSubst ι a.val ψ)) =
      u * largeWeightRep τ ι hW ρ t (scaledCoeff η d ψ) * u' := by
    ext1 v
    simp [Subtype.ext_iff, u, u', coe_largeWeightRep_apply, ← dualOperator_apply,
      dualOperator_conjSubst τ ι h_adj, mul_assoc]
  have h_inv : u' * u = 1 := by
    ext1 v
    simp [Subtype.ext_iff, u, u', coe_largeWeightRep_apply, schurMap_leviMonomialValues_inv_mul]
  have h_whole : (dualOperator τ η d (conjSubst ι a.val ψ)).trace =
      (dualOperator τ η d ψ).trace := by
    rw [dualOperator_conjSubst τ ι h_adj, Matrix.trace_mul_cycle,
      schurMap_leviMonomialValues_inv_mul, one_mul]
  rw [averagePart_apply, averagePart_apply, h_whole, largeWeightTrace_apply, largeWeightTrace_apply,
    h_conj, LinearMap.trace_mul_cycle, h_inv, one_mul]

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `U = (O ^ k)^{⊗ d}` whose entry at `(i, j)` is
`η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`,
and `0` otherwise. Let `U₊ = largeWeightSubmodule O τ ρ t d ⊆ U` be generated under the Schur
algebra by the basis tensors `j` with `∑ l, ρ (j l) > t`. Let the residue field of `W` be finite
with at least `d + k` elements, and let the substitutions by a matrix and by its transpose be
adjoint for the diagonal form `⟨x ^ α, x ^ α⟩ = η α` (`IsAdjointWeight`). Suppose that in all
conjugates `conjSubst ι a ψ = ψ(ι(a⁻¹) * X * ι(a))`, for `a ∈ GL_k(W)` with `a i j = 0` whenever
`τ i ≠ τ j`, the monomials `α` of row weight `∑ α (r, s) • ρ r > t` have their coefficients in the
ideal `J`. Then `ψ♯` maps `U₊` into `J U₊`. -/
lemma dualOperator_mulVec_mem_smul {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (h_adj : IsAdjointWeight η) {J : Ideal O}
    {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) :
    ∀ v ∈ largeWeightSubmodule O τ ρ t d,
      dualOperator τ η d ψ *ᵥ v ∈ J • largeWeightSubmodule O τ ρ t d := by
  let U : Submodule O ((Fin d → Fin k) → O) := largeWeightSubmodule O τ ρ t d
  -- By density it is enough to treat the image of a basis tensor `j` of large weight under a point
  -- `a` of the Levi subgroup.
  suffices h_le : U ≤ (J • U).comap (dualOperator τ η d ψ).toLin' from fun v hv ↦ h_le hv
  refine largeWeightSubmodule_le_of_forall_leviMonomialValues τ ι hW fun a j hj ↦ ?_
  let P : Matrix (Fin d → Fin k) (Fin d → Fin k) O := schurMap O τ d (leviMonomialValues τ ι d a)
  -- `dualOperator τ η d ψ * P = P * dualOperator τ η d φ` for the conjugate `φ` of `ψ` by `a⁻¹`,
  -- and `a` keeps `J U₊`.
  have h_move : dualOperator τ η d ψ * P = P * dualOperator τ η d (conjSubst ι (a⁻¹).val ψ) := by
    rw [dualOperator_conjSubst τ ι h_adj, inv_inv, ← mul_assoc, ← mul_assoc,
      mul_eq_one_comm.1 (schurMap_leviMonomialValues_inv_mul τ ι a), one_mul]
  have h_stable : (J • U).map P.toLin' ≤ J • U := by
    rw [map_smul'']
    exact smul_mono_right J (map_le_iff_le_comap.2 (schurMap_mem_largeWeightSubmodule τ ι hW ρ t _))
  rw [mem_comap, toLin'_apply, mulVec_mulVec, h_move, ← mulVec_mulVec]
  exact h_stable (mem_map_of_mem
    (dualOperator_mulVec_single_mem_smul τ ρ t η (hψ (a⁻¹).val (a⁻¹).prop) hj))

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `U = (O ^ k)^{⊗ d}` whose entry at `(i, j)` is
`η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`,
and `0` otherwise. Let `U₊ ⊆ U` be generated under the Schur algebra by the basis tensors `j` with
`∑ l, ρ (j l) > t`; `averagePart` sends `ψ` to the trace of `ψ♯` on `U` minus its trace on `U₊`.
Let `O` be a valuation domain and let the residue field of `W` be finite with at least `d + k`
elements. Then `averagePart` vanishes on a monomial `α` of row weight `∑ α (r, s) • ρ r > t`,
because `α♯` has its image in `U₊`. -/
lemma averagePart_monomial_eq_zero_of_lt {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) [IsDomain O] [ValuationRing O]
    {α : Fin k × Fin k →₀ ℕ} (hα : t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α) :
    averagePart τ ι hW ρ t η (monomial α 1) = 0 := by
  let U : Submodule O ((Fin d → Fin k) → O) := largeWeightSubmodule O τ ρ t d
  have : Free O U := free_largeWeightSubmodule τ ρ t
  have h_mem (v : (Fin d → Fin k) → O) : (dualOperator τ η d (monomial α 1)).toLin' v ∈ U :=
    range_dualOperator_monomial_le τ ρ t η hα (LinearMap.mem_range_self _ v)
  let f : ((Fin d → Fin k) → O) →ₗ[O] U :=
    (dualOperator τ η d (monomial α 1)).toLin'.codRestrict U h_mem
  have h_restrict : largeWeightRep τ ι hW ρ t (scaledCoeff η d (monomial α 1)) = f ∘ₗ U.subtype :=
    LinearMap.ext fun v ↦ Subtype.ext (coe_largeWeightRep_apply τ ι hW ρ t _ v)
  rw [averagePart_apply, sub_eq_zero, eq_comm]
  calc largeWeightTrace τ ι hW ρ t η (monomial α 1) = trace O U (f ∘ₗ U.subtype) := by
        rw [largeWeightTrace_apply, h_restrict]
    _ = trace O ((Fin d → Fin k) → O) (U.subtype ∘ₗ f) := trace_comp_comm' U.subtype f
    _ = (dualOperator τ η d (monomial α 1)).trace := by
        rw [subtype_comp_codRestrict, trace_toLin'_eq]

/-- Let `ψ♯` be the matrix on `U = (O ^ k)^{⊗ d}` whose entry at `(i, j)` is `η α` times the
coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`, and `0` otherwise.
Let `U₊ ⊆ U` be generated under the Schur algebra by the basis tensors `j` with `∑ l, ρ (j l) > t`.
Let the residue field of `W` be finite with at least `d + k` elements; then `ψ♯` keeps `U₊`, and
`largeWeightTrace` sends `ψ` to its trace there. Let `O` be a valuation domain, and let the
substitutions by a matrix and by its transpose be adjoint for the diagonal form
`⟨x ^ α, x ^ α⟩ = η α` (`IsAdjointWeight`). Suppose that in all conjugates
`conjSubst ι a ψ = ψ(ι(a⁻¹) * X * ι(a))`, for `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`,
the monomials `α` of row weight `∑ α (r, s) • ρ r > t` have their coefficients in the ideal `J`.
Then this trace lies in `J`. -/
lemma largeWeightTrace_mem {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) [IsDomain O] [ValuationRing O]
    (h_adj : IsAdjointWeight η) {J : Ideal O} {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) :
    largeWeightTrace τ ι hW ρ t η ψ ∈ J := by
  have : Free O (largeWeightSubmodule O τ ρ t d) := free_largeWeightSubmodule τ ρ t
  refine trace_mem_of_forall_mem_smul_top fun v ↦ (mem_smul_top_iff ..).2 ?_
  exact dualOperator_mulVec_mem_smul τ ι hW ρ t η h_adj hψ v.val v.prop

end Trace

end New.Average
end GRHReadable
end


