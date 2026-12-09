-- Prove2me | Definitions.hex_35.hex_dd.Def_GRHReadableT006
-- name    : GRHReadableT006
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:16:52.669095+00:00
-- url     : https://prove2.me/theorems/35ddd762-97f0-5ba1-b295-877530cd0e8b
-- title:
--   Definitions bundle GRHReadableT006 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 222 declarations of that development: 59 definitions, 7 inductive types or structures, 7 instances and 149 theorems. The definitions and types are `GRHReadable.New.DifferentiableAtU`, `GRHReadable.New.DiscreteSeries.IsAnalyticFamily`, `GRHReadable.New.Exchange.negCount`, `GRHReadable.New.Gf.supportedOn`, `GRHReadable.New.Gf.trivialOn`, `GRHReadable.New.HCParam`, `GRHReadable.New.HCParam.HasGap`, `GRHReadable.New.HCParam.lowestKType`, `GRHReadable.New.HasPrimitiveRoot5040`, `GRHReadable.New.Heisenberg`, `GRHReadable.New.Heisenberg.IsVacuum`, `GRHReadable.New.Heisenberg.IsVacuum.Model`, `GRHReadable.New.Heisenberg.IsVacuum.cocycleRadical`, `GRHReadable.New.Heisenberg.IsVacuum.heisenbergOp`, `GRHReadable.New.Heisenberg.IsVacuum.heisenbergRep`, `GRHReadable.New.Heisenberg.IsVacuum.kernelIntegral`, `GRHReadable.New.Heisenberg.IsVacuum.modelInner`, `GRHReadable.New.Heisenberg.IsVacuum.modelSubmodule`, `GRHReadable.New.Heisenberg.IsVacuum.toL1`, `GRHReadable.New.Heisenberg.IsVacuum.transport`, `GRHReadable.New.Heisenberg.IsVacuum.vacElem`, `GRHReadable.New.Heisenberg.IsVacuum.valueAt`, `GRHReadable.New.Heisenberg.IsVacuum.weilOp`, `GRHReadable.New.Heisenberg.IsVacuum.weilRep`, `GRHReadable.New.Heisenberg.MultiplierAction`, `GRHReadable.New.Heisenberg.OrthogonalSum`, `GRHReadable.New.Heisenberg.OrthogonalSum.tmul`, `GRHReadable.New.Heisenberg.Rep`, `GRHReadable.New.Heisenberg.Rep.integrated`, `GRHReadable.New.Heisenberg.Rep.left`, `GRHReadable.New.Heisenberg.Rep.moveBy`, `GRHReadable.New.Heisenberg.Rep.right`, `GRHReadable.New.Shape.k`, `GRHReadable.New.U.cutAt`, `GRHReadable.New.U.det`, `GRHReadable.New.blockDiagPart`, `GRHReadable.New.cayleyChart`, `GRHReadable.New.cayleyChartInv`, `GRHReadable.New.cayleyDenom`, `GRHReadable.New.cayleyDensity` and 26 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Unitary.Defs`, `Lib.CM.Sigma.Basic`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.DiscreteSeries.Haar.CayleyChart`, `Lib.DiscreteSeries.Haar.GramCoordinates`, `Lib.General.Analysis.HolomorphicIntegrals`, `Lib.General.Groups.BesselGroups`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.LinearAlgebra.HermitianMatrices`, `Lib.General.LinearAlgebra.IntegralLattices`, `Lib.General.Measure.HaarNormalisation`, `Lib.General.NumberTheory.EmbeddingsAndDifferent`, `Lib.General.NumberTheory.FrobeniusOrbits`, `Lib.Shimura.ComplexTheta.DimensionFormula`, `Lib.Weil.Construction.HeisenbergModel`, `Lib.Weil.Construction.WeilOperators`.
--
--   **Imports.** It imports the bundles `GRHReadableT000` and `GRHReadableT001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT013`, `GRHReadableT014`, `GRHReadableT015`, `GRHReadableT016`, `GRHReadableT017`, `GRHReadableT018`, `GRHReadableT019` and `GRHReadableT021`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000
import Definitions.hex_df.hex_e9.Def_GRHReadableT001

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.toAdele_half_add_half _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.New.volume_Ô _root_.GRHReadable.Subgroup.FixesLeft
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

lemma v_algebraMap_eq_one {w : FinPlace K} {x : 𝓞 K} (hx : x ∉ w.asIdeal) :
    v (algebraMap K (LocField w) x) = 1 :=
  (v_algebraMap_eq_intValuation x).trans (intValuation_eq_one_iff.2 hx)

/-! ### Functoriality in the number field -/

variable {u : FinPlace K} {w : FinPlace L}

/-! ### CM fields: complex conjugation and roots of unity -/

variable [IsCMField E]

variable {u w : FinPlace E} (h : star u = w)

variable (E) in
/-- The CM field `E` contains a primitive root of unity of order `7! = 5040`. Then the integers of
`E` contain an element `i` with `i² = -1` and `ī = -i`
(`New.HasPrimitiveRoot5040.exists_mul_self_eq_neg_one`), and an element `ω` with `ω + ω̄ = 1` and
`ω ω̄ = 2` (`New.HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two`).
So `y = i ω` has `y - ȳ = i`, a unit
(`New.HasPrimitiveRoot5040.exists_isUnit_sub_star`), and `E` is unramified at the finite places
over its maximal real subfield `E⁺`. In the comments such a field `E` is called stably unramified.
A place over `2` divides exactly one of `ω`, `ω̄`, so it is not fixed by conjugation. -/
class HasPrimitiveRoot5040 [IsCMField E] : Prop where
  /-- `E` contains a primitive root of unity of order `7! = 5040`. -/
  exists_primitive_root : ∃ ζ : E, IsPrimitiveRoot ζ 5040

/-- Complex conjugation `star` inverts the roots of unity in the ring of integers `𝓞 E` of a CM
number field `E`. -/
lemma star_mul_self_of_isPrimitiveRoot {n : ℕ} {y : 𝓞 E} (hn : n ≠ 0)
    (hy : IsPrimitiveRoot y n) : star y * y = 1 := by
  let u : (𝓞 E)ˣ := (hy.isUnit hn).unit
  have hu : IsOfFinOrder u := (hy.isUnit_unit hn).isOfFinOrder hn
  have h_conj : unitsComplexConj E u = u⁻¹ := unitsComplexConj_torsion E ⟨u, hu⟩
  calc star y * y = (unitsComplexConj E u * u : (𝓞 E)ˣ) := rfl
    _ = 1 := by rw [h_conj, inv_mul_cancel, Units.val_one]

attribute [local simp] _root_.GRHReadable.New.v_algebraMap_eq_valuation
/-- If the CM field `E` contains a primitive 5040-th root of unity, then its integers contain a
primitive `n`-th root of unity for each divisor `n` of `5040`. -/
lemma HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd [HasPrimitiveRoot5040 E] {n : ℕ}
    (hn : n ∣ 5040) : ∃ y : 𝓞 E, IsPrimitiveRoot y n := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : E, IsPrimitiveRoot ζ 5040 := exists_primitive_root
  obtain ⟨d, hd⟩ : ∃ d : ℕ, 5040 = d * n := exists_eq_mul_left_of_dvd hn
  exact ⟨hζ.toInteger ^ d, hζ.toInteger_isPrimitiveRoot.pow (by norm_num) hd⟩

/-- If the CM field `E` contains a primitive 5040-th root of unity, then its integers contain a
square root of `-1`, and conjugation negates it. -/
lemma HasPrimitiveRoot5040.exists_mul_self_eq_neg_one [HasPrimitiveRoot5040 E] :
    ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i := by
  obtain ⟨i, hi⟩ : ∃ i : 𝓞 E, IsPrimitiveRoot i 4 := exists_isPrimitiveRoot_of_dvd (by norm_num)
  have hi_sq : i ^ 2 = -1 := (hi.pow (by norm_num) rfl).eq_neg_one_of_two_right
  have h_inv : star i * i = 1 := star_mul_self_of_isPrimitiveRoot (by norm_num) hi
  exact ⟨i, by grind, by grind⟩

/-- If the CM field `E` contains a primitive 5040-th root of unity, then its integers contain an
element of trace `1` and norm `2` over the maximal real subfield, that is, one of the numbers
`(1 ± √-7) / 2`. -/
lemma HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two [HasPrimitiveRoot5040 E] :
    ∃ ω : 𝓞 E, ω + star ω = 1 ∧ ω * star ω = 2 := by
  -- `ω = -(η + η ^ 2 + η ^ 4)`, minus a Gaussian period of a primitive 7th root of unity `η`.
  obtain ⟨η, hη⟩ : ∃ η : 𝓞 E, IsPrimitiveRoot η 7 := exists_isPrimitiveRoot_of_dvd (by norm_num)
  have h_pow : η ^ 7 = 1 := hη.pow_eq_one
  have h_sum : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 + η ^ 5 + η ^ 6 = 0 := by
    simpa [Finset.sum_range_succ] using hη.geom_sum_eq_zero (by norm_num)
  have h_inv : star η * η = 1 := star_mul_self_of_isPrimitiveRoot (by norm_num) hη
  have h_star : star η = η ^ 6 := by linear_combination η ^ 6 * h_inv - star η * h_pow
  have h_conj : star (-(η + η ^ 2 + η ^ 4)) = -(η ^ 3 + η ^ 5 + η ^ 6) := by
    simp only [star_neg, star_add, star_pow, h_star]
    linear_combination (-η ^ 5 - η ^ 3 * (η ^ 14 + η ^ 7 + 1)) * h_pow
  refine ⟨-(η + η ^ 2 + η ^ 4), ?_, ?_⟩
  · linear_combination h_conj - h_sum
  · linear_combination -(η + η ^ 2 + η ^ 4) * h_conj + h_sum + (3 + η + η ^ 2 + η ^ 3) * h_pow

/-- If the CM field `E` contains a primitive 5040-th root of unity, then its ring of integers `𝓞 E`
contains a square root `i` of `-1`, negated by complex conjugation `star`, and an element `ω` of
trace `1` and norm `2` over the maximal real subfield of `E`. -/
lemma HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two [HasPrimitiveRoot5040 E] :
    ∃ i ω : 𝓞 E, i * i = -1 ∧ star i = -i ∧ ω + star ω = 1 ∧ ω * star ω = 2 := by
  obtain ⟨i, hi_sq, hi_star⟩ := exists_mul_self_eq_neg_one (E := E)
  obtain ⟨ω, hω_trace, hω_norm⟩ := exists_add_star_eq_one_mul_star_eq_two (E := E)
  exact ⟨i, ω, hi_sq, hi_star, hω_trace, hω_norm⟩

/-- If the CM field `E` contains a primitive 5040-th root of unity, then some algebraic integer `y`
of `E` differs from its complex conjugate `star y` by a unit. -/
lemma HasPrimitiveRoot5040.exists_isUnit_sub_star [HasPrimitiveRoot5040 E] :
    ∃ y : 𝓞 E, IsUnit (y - star y) := by
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i := exists_mul_self_eq_neg_one
  obtain ⟨ω, hω_trace : ω + star ω = 1, -⟩ := exists_add_star_eq_one_mul_star_eq_two (E := E)
  -- `i * ω - star (i * ω) = i * (ω + star ω) = i`, with inverse `-i`
  have h_sub : i * ω - star (i * ω) = i := by
    rw [star_mul', hi_star]
    linear_combination i * hω_trace
  exact ⟨i * ω, .of_mul_eq_one (-i) (by rw [h_sub, mul_neg, hi_sq, neg_neg])⟩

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

section AdeleIdempotent

open _root_.NumberField _root_.RestrictedProduct _root_.Valued _root_.StarSubsemiring _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

namespace New

variable {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x y : 𝔸f E) (w : FinPlace E)

/-! ### Components of finite adeles -/

/-! ### Idempotents, reduction and units -/

attribute [local simp] _root_.GRHReadable.New.idem_apply
lemma idem_mul_self : idem S * idem S = idem S := by aesop

lemma idem_compl : idem Sᶜ = 1 - idem S := by aesop

/-- For a finitely supported family of integers `d` on the finite places of `E` there is a finite
idele (a unit of the finite adeles `𝔸f E`) whose component at each place `w` is the chosen
uniformiser `uniformizer w` of the completion at `w` to the power `-d w`. -/
lemma exists_idele_eq_uniformizer_zpow (d : FinPlace E → ℤ) (hd : d.HasFiniteSupport) :
    ∃ x : (𝔸f E)ˣ, ∀ w : FinPlace E, x.val w = ↑((uniformizer w)⁻¹ ^ d w) := by
  let t (w : FinPlace E) : (LocField w)ˣ := (uniformizer w)⁻¹ ^ d w
  -- Outside the support of `d` the component `t w` is `1`, a unit of the local integers.
  have h_unit : ∀ᶠ w : FinPlace E in .cofinite, t w ∈ (Submonoid.ofClass (LocInt w)).units := by
    filter_upwards [hd.compl_mem_cofinite] with w hw
    simp only [t, Function.notMem_support.1 hw, zpow_zero, one_mem]
  exact ⟨mkUnit t h_unit, fun _ ↦ rfl⟩

variable {S x w}

/-- The product `idem S * x` is an integral finite adele if and only if `x` is integral at every
place in `S`. -/
lemma idem_mul_mem_Ô : idem S * x ∈ Ô E ↔ ∀ w ∈ S, v (x w) ≤ 1 := by
  refine mem_Ô.trans (forall_congr' fun w ↦ ?_)
  by_cases hw : w ∈ S <;> simp [hw]

variable [IsCMField E] (x : 𝔸f E) (w : FinPlace E)

/-! ### Complex conjugation -/

/-- Complex conjugation carries the idempotent of a set of places to that of its conjugate. -/
lemma star_idem (S : Set (FinPlace E)) : star (idem S : 𝔸f E) = idem (star ⁻¹' S) := by aesop

end New

end AdeleIdempotent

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
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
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

/-- For a subring O of R, the O-submodule of R spanned by a consists of the a y with y in O. -/
@[simp]
lemma mem_span_singleton_iff_exists_mul {a x : R} : x ∈ O ∙ a ↔ ∃ y ∈ O, x = a * y := by
  simp [Submodule.mem_span_singleton, O.smul_def, mul_comm, eq_comm]

end Matrices

/-! ### Unitary groups -/

section Unitary

variable {m n R S : Type*} [Fintype n] [CommRing R] [CommRing S] [StarRing R] [StarRing S]

variable [DecidableEq n]

variable {J : Matrix n n R}

namespace U

/-- An element g of U(J) preserves the sesquilinear form with matrix J. -/
lemma form_mulVec_mulVec (g : U J) (x y : n → R) :
    star (g *ᵥ x) ⬝ᵥ J *ᵥ g *ᵥ y = star x ⬝ᵥ J *ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mem_U.mp g.prop]

/-- Let `f : R → S` be an injective ring map that commutes with the involutions and carries the
invertible n × n matrix `J` over `R` to `J'`. An element `g` of the unitary group `U J'` whose
matrix is the image under `f` of a matrix `M` over `R` is the image of an element of `U J` with
matrix `M`. -/
lemma mem_range_map {f : R →+* S} (hf_star : ∀ x : R, f (star x) = star (f x))
    (hf_inj : Injective f) {J : Matrix n n R} (hJ : IsUnit J) {J' : Matrix n n S}
    (hJ_map : J.map f = J') {g : U J'} {M : Matrix n n R}
    (hM_map : M.map f = (g : Matrix n n S)) :
    ∃ k : U J, (k : Matrix n n R) = M ∧ map f hf_star hJ_map k = g := by
  -- `M` preserves `J` because its image under the injective map `f` preserves `J'`.
  have h_form : (Mᴴ * J * M).map f = J.map f := by
    rw [map_conjTranspose_mul_mul f hf_star, hM_map, hJ_map, mem_U.mp g.prop]
  exact ⟨of hJ M (map_injective hf_inj h_form), rfl, Subtype.ext (Units.ext hM_map)⟩

/-- For J with unit determinant, the determinant as a homomorphism from U(J) to the group of
elements u of R with uū = 1. -/
def det (hJ : IsUnit J.det) : U J →* unitary R :=
  MonoidHom.mk' (fun g ↦ ⟨(g : Matrix n n R).det, by
    -- Take determinants in `gᴴ * J * g = J` and cancel `det J`.
    have h_det : ((g : Matrix n n R)ᴴ * J * g).det = J.det := by rw [mem_U.mp g.prop]
    simpa [unitary, mul_comm, mul_assoc, hJ.mul_eq_left] using h_det⟩) (by simp)

/-- Let `f : R → S` be a continuous ring map that commutes with the involutions and carries `J` to
`J'`. The induced map `U J → U J'` of unitary groups is continuous. -/
lemma continuous_map {f : R →+* S} [TopologicalSpace R] [TopologicalSpace S]
    (hf_cont : Continuous f := by fun_prop) {hf_star : ∀ x : R, f (star x) = star (f x)}
    {J' : Matrix n n S} {hJ_map : J.map f = J'} :
    Continuous (map f hf_star hJ_map : U J → U J') :=
  (by fun_prop : Continuous fun g : U J ↦ GeneralLinearGroup.map f (g : GL n R)).subtype_mk _

end U

end Unitary

/-! ### Topology of unitary groups -/

section Topology

variable {m n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

variable {J : Matrix n n R} [T2Space R]

/-- An element of the complex unitary group U(1) of the identity matrix is a unitary matrix. -/
lemma U_one_mem_unitaryGroup (g : U (1 : Matrix n n ℂ)) :
    (g : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  simpa [mem_unitaryGroup_iff', star_eq_conjTranspose] using mem_U.mp g.prop

end Topology

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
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

/-- For a finite place w of E, the subgroup GL_n(O_w) of GL_n(E_w) of matrices that, with their
inverses, have entries in the local integers. -/
abbrev localIntGL : Subgroup (GL n (LocField w)) := intGL n (LocInt w).toSubring

variable (E) [IsCMField E]

instance instContinuousSMulGfForall𝔸f : ContinuousSMul (Gf E n) (n → 𝔸f E) := ⟨.matrix_mulVec (by fun_prop) continuous_snd⟩

end Groups

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} {w : FinPlace E} (hw : w.IsSplit)

/-! ### Conjugate places and split places -/

variable (n) (S : Set (FinPlace E))

/-! ### Supports, levels and reductions -/

/-- The subgroup of G_f of elements supported on S ∪ S̄, that is, with component 1 at every
place outside S ∪ S̄. -/
def Gf.supportedOn : Subgroup (Gf E n) :=
  ⨅ w : FinPlace E, ⨅ _ : w ∉ S ∧ star w ∉ S, (atPlace (n := n) w).ker

/-- The subgroup of G_f of elements with component 1 at every place in S (hence, being unitary,
also at the conjugate places). -/
def Gf.trivialOn : Subgroup (Gf E n) := ⨅ w ∈ S, (atPlace (n := n) w).ker

end SplitPlaces

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.EmbeddingsAndDifferent
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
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

open scoped _root_.Classical in
/-- The automorphisms of a CM field over its maximal real subfield are the identity and complex
conjugation. -/
lemma pair_complexConj_eq_univ :
    ({1, complexConj E} : Finset (E ≃ₐ[maximalRealSubfield E] E)) = univ :=
  eq_univ_of_card _ <| by rw [card_pair (complexConj_ne_one E).symm, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, IsQuadraticExtension.finrank_eq_two]

lemma complexConj_apply_eq_star (x : E) : complexConj E x = star x := rfl

/-- The trace from a CM field `E` to its maximal real subfield is `x + x̄`. -/
lemma trace_maximalRealSubfield_eq_add_star (x : E) :
    (trace (maximalRealSubfield E) E x : E) = x + star x := by
  classical
  refine (trace_eq_sum_automorphisms (K := maximalRealSubfield E) x).trans ?_
  rw [← pair_complexConj_eq_univ, sum_pair (complexConj_ne_one E).symm, AlgEquiv.one_apply,
    complexConj_apply_eq_star]

/-- If `x` lies in the trace dual of the integers of the CM field `E` over those of its maximal
real subfield, then `(y - ȳ) * x` is an algebraic integer for every integer `y` of `E`. -/
lemma isIntegral_sub_star_mul_of_mem_traceDual (y : 𝓞 E) {x : E}
    (hx : x ∈ traceDual (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
      (1 : Submodule (𝓞 E) E)) :
    IsIntegral ℤ ((y - star y : 𝓞 E) * x) := by
  have h_trace (u : 𝓞 E) : IsIntegral ℤ (trace (maximalRealSubfield E) E (x * u) : E) :=
    isIntegral_trans (A := 𝓞 (maximalRealSubfield E)) _
      (mem_traceDual_iff_isIntegral.1 hx u (mem_one.2 ⟨u, rfl⟩)).algebraMap
  have h_eq : (y - star y : 𝓞 E) * x = trace (maximalRealSubfield E) E (x * y) -
      (star y : 𝓞 E) * trace (maximalRealSubfield E) E (x * (1 : 𝓞 E)) := by
    have h_star : ((star y : 𝓞 E) : E) = star (y : E) := by simp
    simp only [trace_maximalRealSubfield_eq_add_star, star_mul', h_star, map_sub, map_one, mul_one]
    ring
  rw [h_eq]
  exact (h_trace y).sub ((star y).isIntegral_coe.mul (h_trace 1))

/-- Let the integers of the CM field `E` contain `i` with `i² = -1`, `ī = -i` and `β` with
`β + β̄ = 1`. Then `E` has trivial different over its maximal real subfield, so it is unramified at
all finite places. -/
lemma differentIdeal_eq_top_of_add_star_eq_one {i β : 𝓞 E} (hi_sq : i * i = -1)
    (hi_star : star i = -i) (hβ : β + star β = 1) :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by
  -- For `y = i β` the number `y - ȳ = i` is a unit. It lies in the different, the inverse of the
  -- trace dual, because it multiplies the trace dual into the integers.
  have h_sub : i * β - star (i * β) = i := by
    rw [star_mul', hi_star]
    linear_combination i * hβ
  have hi_mem : (i : E) ∈
      IsLocalization.coeSubmodule E (differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E)) := by
    rw [coeSubmodule_differentIdeal _ (maximalRealSubfield E), mem_div_iff_forall_mul_mem]
    intro x hx
    have h_int : IsIntegral ℤ (i * x) := by
      simpa only [h_sub] using isIntegral_sub_star_mul_of_mem_traceDual (i * β) hx
    exact mem_one.2 ⟨⟨i * x, h_int⟩, rfl⟩
  obtain ⟨j, hj_mem, hj_eq⟩ := (IsLocalization.mem_coeSubmodule E _).1 hi_mem
  obtain rfl : j = i := RingOfIntegers.coe_injective hj_eq
  exact Ideal.eq_top_of_isUnit_mem _ hj_mem (.of_mul_eq_one (-j) (by simp [hi_sq]))

/-- A CM field that contains a primitive root of unity of order `5040` has trivial different over
its maximal real subfield. -/
@[simp]
lemma differentIdeal_eq_top [HasPrimitiveRoot5040 E] :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by
  -- the field contains `i` with `i² = -1`, `ī = -i` and `ω` of trace `1` over the real subfield
  obtain ⟨i, ω, hi_sq, hi_star, hω, -⟩ :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  exact differentIdeal_eq_top_of_add_star_eq_one hi_sq hi_star hω

end New

end RealSubfield

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.HaarNormalisation
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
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

section HaarUnique

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

/-- Let `μ` and `ν` be additive Haar measures on a locally compact, second countable group. If some
real function has integral 1 for both, then `μ = ν`. -/
lemma New.addHaar_eq_of_integral_eq_one {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {f : G → ℝ} (hν : ∫ x : G, f x ∂ν = 1) (hμ : ∫ x : G, f x ∂μ = 1) :
    μ = ν := by
  -- By uniqueness `μ = c • ν` for a constant `c`, and the two integrals give `c = 1`.
  obtain ⟨c, rfl⟩ : ∃ c : NNReal, μ = c • ν := ⟨_, μ.isAddLeftInvariant_eq_smul ν⟩
  obtain rfl : c = 1 := by simpa [integral_smul_nnreal_measure, hν, NNReal.smul_def] using hμ
  exact one_smul _ ν

end HaarUnique

/-!
## Integrals over subgroups

Integrals over a subgroup `M` of a topological abelian group `V`, for a translation-invariant Borel
measure `ν`.
-/

section SubgroupIntegral

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.Set

namespace New

variable {V X : Type*} [AddCommGroup V] [MeasurableSpace V] {ν : Measure V} [ν.IsAddLeftInvariant]
  {M L : AddSubgroup V} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [BorelSpace V]

/-- For a left-invariant measure `ν` and a subgroup `M`, the integral over `M` is unchanged by
translating the integrand by an element of `M`. -/
lemma setIntegral_add_left_eq_self_of_mem (F : V → X) {m : V} (hm : m ∈ M) :
    ∫ x : V in M, F (m + x) ∂ν = ∫ x : V in M, F x ∂ν := by
  -- Change variables by the translation `x ↦ m + x`, which preserves `ν` and maps `M` onto `M`.
  have h_preimage : (m + ·) ⁻¹' (M : Set V) = M := Set.ext fun x ↦ M.add_mem_cancel_left hm
  simpa [h_preimage] using (measurePreserving_add_left ν m).setIntegral_preimage_emb
    (measurableEmbedding_addLeft m) F M

open scoped _root_.Classical in
/-- Orthogonality: let `ν` be a left-invariant measure on `V` and `χ : V → ℂ` satisfy
`χ (x + y) = χ x * χ y`. The integral of `χ` over an open subgroup `M` is the measure of `M` (read
as `0` if infinite) when `χ = 1` on `M`, and `0` otherwise. -/
lemma setIntegral_char (hM : _root_.IsOpen (M : Set V)) {χ : V → ℂ}
    (h_add : ∀ x y : V, χ (x + y) = χ x * χ y) :
    ∫ x : V in M, χ x ∂ν = if ∀ x ∈ M, χ x = 1 then (ν.real M : ℂ) else 0 := by
  split_ifs with h_triv
  · simp [setIntegral_congr_fun hM.measurableSet h_triv]
  · -- Translating by `m ∈ M` multiplies the integral by `χ m` and leaves it unchanged,
    -- and some `χ m` is not `1`.
    obtain ⟨m, hm, hm_ne⟩ : ∃ m ∈ M, χ m ≠ 1 := by simpa using h_triv
    have h_mul : χ m * ∫ x : V in M, χ x ∂ν = ∫ x : V in M, χ x ∂ν := by
      simp only [← integral_const_mul, ← h_add, setIntegral_add_left_eq_self_of_mem χ hm]
    exact eq_zero_of_mul_eq_self_left hm_ne h_mul

/-- Let `M` be a compact and `L` an open subgroup of `V`, and `ν` a left-invariant measure that is
finite on compact sets. If `F` is constant on the cosets of `L ∩ M` in `M`, its integral over `M` is
`ν (L ∩ M)` times the sum of its values on these cosets; `q.out` is a chosen representative of the
coset `q`. -/
lemma setIntegral_eq_finsum [IsFiniteMeasureOnCompacts ν] [CompleteSpace X] [T2Space V]
    (hM : IsCompact (M : Set V)) (hL : _root_.IsOpen (L : Set V)) {F : V → X}
    (hF : ∀ x y : M, -(x : V) + y ∈ L → F y = F x) :
    ∫ x : V in M, F x ∂ν = ν.real (L ∩ M) • ∑ᶠ q : M ⧸ L.addSubgroupOf M, F q.out := by
  classical
  -- `M` is compact and `L` is open, so there are finitely many cosets.
  have : Fintype (M ⧸ L.addSubgroupOf M) := fintypeOfIndexNeZero (hM.relIndex_ne_zero_add hL)
  -- On `M`, `F` is the sum over the cosets `q` of the constant `F q.out` on `q.out + L`.
  let G (q : M ⧸ L.addSubgroupOf M) (x : V) : X := indicator L (fun _ ↦ F q.out) (-q.out + x)
  have h_sum : EqOn F (fun x : V ↦ ∑ q : M ⧸ L.addSubgroupOf M, G q x) M := by
    intro x hx
    let q₀ : M ⧸ L.addSubgroupOf M := QuotientAddGroup.mk ⟨x, hx⟩
    have h_coset (q : M ⧸ L.addSubgroupOf M) : -(q.out : V) + x ∈ L ↔ q = q₀ := by
      rw [← q.out_eq', QuotientAddGroup.eq]
      simp [mem_addSubgroupOf]
    simp [G, indicator, h_coset, hF q₀.out ⟨x, hx⟩ ((h_coset q₀).2 rfl)]
  have h_int (q : M ⧸ L.addSubgroupOf M) : IntegrableOn (G q) M ν :=
    (integrableOn_const hM.measure_ne_top).indicator (measurable_const_add _ hL.measurableSet)
  -- Translating by `-q.out ∈ M` moves the coset to `L` and keeps the integral over `M`.
  have h_integral (q : M ⧸ L.addSubgroupOf M) :
      ∫ x : V in M, G q x ∂ν = ν.real (L ∩ M) • F q.out := by
    rw [setIntegral_add_left_eq_self_of_mem (indicator L fun _ ↦ F q.out)
      (M.neg_mem (SetLike.coe_mem q.out))]
    simp [hL.measurableSet]
  rw [setIntegral_congr_fun hM.measurableSet h_sum, integral_finsetSum _ fun q _ ↦ h_int q]
  simp [h_integral, finsum_eq_sum_of_fintype, Finset.smul_sum]

end New

end SubgroupIntegral

/-!
## Volumes normalised by a Gaussian integral

A way to fix the normalisation of a volume without choosing a basis. For σ-finite volumes it passes
to binary products and finite powers, with the sum of the functions and the sum of the exponents.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.HolomorphicIntegrals
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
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

section OperatorIntegral

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Function

variable {Y X Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  (μ : Measure Y) (F : Y → X →L[ℂ] Z)

/-- The strong integral of a family `F` of bounded operators. If some bounded operator agrees
with the map `x ↦ ∫ y, F y x ∂μ`, this is that operator (`New.strongIntegral_apply_of_exists`;
`invFun (⇑)` picks a preimage under the coercion from operators to functions); otherwise it is an
unspecified operator. The first case holds when every `y ↦ F y x` is integrable and the spaces are
complete (`New.exists_continuousLinearMap_apply_eq_integral`, `New.strongIntegral_apply`). -/
noncomputable def New.strongIntegral : X →L[ℂ] Z := invFun (⇑) fun x ↦ ∫ y : Y, F y x ∂μ

open _root_.HasDerivAt in
/-- A complex-linear bounded operator `L` may be applied to the derivative of a curve
`f : ℝ → X`: if `f` has derivative `f'` at `t`, then `L ∘ f` has derivative `L f'` at `t`. -/
lemma HasDerivAt.map_clm {f : ℝ → X} {f' : X} {t : ℝ} (hf : HasDerivAt f f' t) (L : X →L[ℂ] Z) :
    HasDerivAt (fun s : ℝ ↦ L (f s)) (L f') t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

/-- If some bounded operator agrees at every point with the map `x ↦ ∫ y, F y x ∂μ`, then so does
the strong integral of `F`. -/
lemma New.strongIntegral_apply_of_exists
    (h_exists : ∃ A : X →L[ℂ] Z, ∀ x : X, A x = ∫ y : Y, F y x ∂μ) (x : X) :
    strongIntegral μ F x = ∫ y : Y, F y x ∂μ := by
  obtain ⟨A, hA⟩ := h_exists
  exact congrFun (invFun_eq ⟨A, funext hA⟩) x

/-- For Banach spaces `X`, `Z` and a family `F` of bounded operators such that `y ↦ F y x` is
integrable for every `x`, the map `x ↦ ∫ y, F y x ∂μ` is a bounded operator. No bound on the
norms of the `F y` is assumed: the closed graph theorem gives the boundedness. -/
lemma New.exists_continuousLinearMap_apply_eq_integral [CompleteSpace X] [CompleteSpace Z]
    (h_int : ∀ x : X, Integrable (fun y : Y ↦ F y x) μ) :
    ∃ A : X →L[ℂ] Z, ∀ x : X, A x = ∫ y : Y, F y x ∂μ := by
  -- The linear map `T : X → L¹(μ, Z)`, `x ↦ fun y ↦ F y x`, has a closed graph, so it is bounded.
  let T : X →ₗ[ℂ] Lp Z 1 μ :=
    { toFun := fun x ↦ (h_int x).toL1
      map_add' := fun v w ↦ by
        simpa only [map_add, Pi.add_def] using Integrable.toL1_add _ _ (h_int v) (h_int w)
      map_smul' := fun c v ↦ by
        simpa only [map_smul, RingHom.id_apply] using Integrable.toL1_smul _ (h_int v) c }
  have h_closed (u : ℕ → X) (x : X) (g : Lp Z 1 μ) (hu : Filter.Tendsto u .atTop (nhds x))
      (hg : Filter.Tendsto (T ∘ u) .atTop (nhds g)) : g = T x := by
    -- Along a subsequence `F y (u n)` tends to `g y` for almost every `y`; it tends to `F y x`
    -- for every `y`.
    have h_measure : TendstoInMeasure μ (fun (n : ℕ) (y : Y) ↦ F y (u n)) .atTop g :=
      (tendstoInMeasure_of_tendsto_Lp hg).congr_left fun n ↦ (h_int (u n)).coeFn_toL1
    obtain ⟨φ, hφ, h_ae⟩ := h_measure.exists_seq_tendsto_ae'
    have h_limit : (fun y : Y ↦ F y x) =ᵐ[μ] g :=
      h_ae.mono fun y hy ↦ tendsto_nhds_unique ((F y).cont.seqContinuous (hu.comp hφ)) hy
    exact Lp.ext ((h_int x).coeFn_toL1.trans h_limit).symm
  -- Compose with the integral on `L¹`.
  refine ⟨L1.integralCLM' ℂ ∘L .ofSeqClosedGraph h_closed, fun v : X ↦ ?_⟩
  change L1.integralCLM' ℂ ((h_int v).toL1) = ∫ y : Y, F y v ∂μ
  rw [integral_eq _ (h_int v), L1.integral_eq' ℂ]

/-- For Banach spaces `X`, `Z` and a family `F` of bounded operators such that `y ↦ F y x` is
integrable for every `x`, the strong integral sends `x` to `∫ y, F y x ∂μ`. -/
lemma New.strongIntegral_apply [CompleteSpace X] [CompleteSpace Z]
    (h_int : ∀ x : X, Integrable (fun y : Y ↦ F y x) μ) (x : X) :
    strongIntegral μ F x = ∫ y : Y, F y x ∂μ :=
  strongIntegral_apply_of_exists μ F (exists_continuousLinearMap_apply_eq_integral μ F h_int) x

end OperatorIntegral

/-!
## Analytic maps into C(K, ℂ) and analyticity of differentiable maps

The idea is Cauchy's formula in one coordinate at a time, the circle being adjoined to K.
The strong integral `New.strongIntegral` serves here as the functional f ↦ ∫ f dμ on C(K, ℂ)
(`New.strongIntegral_eval`).
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.AbstractMeasure

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {p : E} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]
  {f : E → K → ℂ}

/-- Let μ be a finite Borel measure on a compact R₁ space K. The strong integral of the evaluation
functionals `evalCLM ℂ k : g ↦ g k` (see `New.strongIntegral`) sends a continuous f : K → ℂ to
∫ f dμ. -/
lemma strongIntegral_eval {mK : MeasurableSpace K} [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] [R1Space K] (f : C(K, ℂ)) :
    strongIntegral μ (evalCLM ℂ) f = ∫ k : K, f k ∂μ :=
  strongIntegral_apply μ (evalCLM ℂ) (fun g ↦ (g.memLp μ ℂ).integrable le_rfl) f

/-- f : E → K → ℂ agrees near a with a map from E to the Banach space C(K, ℂ) that is analytic
at a. -/
def DiscreteSeries.IsAnalyticFamily (f : E → K → ℂ) (a : E) : Prop :=
  ∃ g : E → C(K, ℂ), AnalyticAt ℂ g a ∧ ∀ᶠ x : E in nhds a, g x = f x

omit [FiniteDimensional ℂ E] in
/-- Let E be a complex normed space, K a compact R₁ space and μ a finite Borel
measure on K. If x ↦ f(x, ·) is analytic at p ∈ E as a map to C(K, ℂ) (`IsAnalyticFamily f p`), then
its integral against μ is an analytic function of x at p. -/
lemma DiscreteSeries.IsAnalyticFamily.analyticAt_integral {mK : MeasurableSpace K} [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [R1Space K] (hf : IsAnalyticFamily f p) :
    AnalyticAt ℂ (fun x : E ↦ ∫ k : K, f x k ∂μ) p := by
  obtain ⟨g, hg, h_eq⟩ := hf
  -- The integral is the continuous functional `strongIntegral μ (evalCLM ℂ)` applied to `g`.
  refine (((strongIntegral μ (evalCLM ℂ)).analyticAt (g p)).comp hg).congr
    (h_eq.mono fun x hx ↦ ?_)
  simp [strongIntegral_eval, hx]

/-- Cauchy's integral formula with the circle parametrised by the angle: for g differentiable on
the closed disc of radius r about c and |w - c| < r, the average over θ ∈ [0, 2π] of
(ζ - w)⁻¹ (ζ - c) g(ζ), where ζ = c + r exp(iθ), is g(w). -/
lemma integral_cauchyKernel_circleMap {g : ℂ → ℂ} {c w : ℂ} {r : ℝ} (hw : w ∈ ball c r)
    (hg : DifferentiableOn ℂ g (closedBall c r)) :
    ∫ θ : ℝ in Set.Icc 0 (2 * π),
      (circleMap c r θ - w)⁻¹ * ((circleMap c r θ - c) * g (circleMap c r θ) / π / 2) = g w := by
  have h_cauchy : (∮ ζ in C(c, r), (ζ - w)⁻¹ • g ζ) = (2 * π * Complex.I) • g w :=
    hg.circleIntegral_sub_inv_smul hw
  -- `dζ = I (ζ - c) dθ`, so the integrand of the circle integral is `2 π I` times ours.
  have h_integrand (θ : ℝ) :
      deriv (circleMap c r) θ • (circleMap c r θ - w)⁻¹ • g (circleMap c r θ) = 2 * π * Complex.I *
        ((circleMap c r θ - w)⁻¹ * ((circleMap c r θ - c) * g (circleMap c r θ) / π / 2)) := by
    simp only [deriv_circleMap, circleMap_sub_center, smul_eq_mul]
    field
  simp_rw [circleIntegral_def_Icc, h_integrand, integral_const_mul] at h_cauchy
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero h_cauchy

/-- The inverse of a unit of the ring of continuous complex functions is its pointwise inverse. -/
lemma ringInverse_apply_of_isUnit {X : Type*} [TopologicalSpace X] {g : C(X, ℂ)} (hg : IsUnit g)
    (x : X) : Ring.inverse g x = (g x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ContinuousMap.mul_apply, Ring.inverse_mul_cancel g hg, ContinuousMap.one_apply]

/-- Let E be a finite-dimensional complex normed space and K a compact R₁ space. If, for all x near
p ∈ E and all k ∈ K, f : E → K → ℂ is jointly continuous at (x, k) and f(·, k) is complex
differentiable at x, then x ↦ f(x, ·) is analytic at p as a map to the Banach space C(K, ℂ), that
is, `IsAnalyticFamily f p`. -/
lemma isAnalyticFamily_of_continuousAt_of_differentiableAt [R1Space K] {f : E → K → ℂ} {p : E}
    (hf_cont : ∀ᶠ x : E in nhds p, ∀ k : K, ContinuousAt f.uncurry (x, k))
    (hf_diff : ∀ᶠ x : E in nhds p, ∀ k : K, DifferentiableAt ℂ (fun z : E ↦ f z k) x) :
    DiscreteSeries.IsAnalyticFamily f p := by
  -- Induction on the dimension, for all compact `K` at once. One coordinate `w` is split off and
  -- written by Cauchy's formula as an integral over a circle; the integrand, a function on
  -- `K × circle`, is the kernel `(ζ - w)⁻¹` times a function of the remaining coordinates only.
  induction hdim : finrank ℂ E generalizing E K with
  | zero =>
    -- `E` is the point `p`, and the constant map `f p` serves.
    have : Subsingleton E := finrank_zero_iff.1 hdim
    have h_cont : Continuous (f p) := continuous_iff_continuousAt.2 fun k ↦
      (hf_cont.self_of_nhds k).comp (f := fun k : K ↦ (p, k)) (by fun_prop)
    refine ⟨fun _ ↦ ⟨f p, h_cont⟩, analyticAt_const, .of_forall fun x ↦ ?_⟩
    rw [Subsingleton.elim x p, coe_mk]
  | succ n ih =>
    have e : E ≃L[ℂ] ℂ × (ULift (Fin n) → ℂ) := .ofFinrankEq (by simp [hdim, add_comm])
    -- Both hypotheses hold on a closed polydisc of radius `r` round `e p`.
    rw [← e.symm_map_nhds_eq] at hf_cont hf_diff
    obtain ⟨r, hr, h_ball⟩ : ∃ r > 0, ∀ y ∈ closedBall (e p) r,
        (∀ k : K, ContinuousAt f.uncurry (e.symm y, k)) ∧
          ∀ k : K, DifferentiableAt ℂ (fun z : E ↦ f z k) (e.symm y) :=
      nhds_basis_closedBall.mem_iff.1 (hf_cont.and hf_diff)
    choose h_cont_at h_diff_at using h_ball
    -- `u w` is the function `(k, ζ) ↦ ζ - w` on `K × circle`, a unit for `w` inside the circle.
    let u (w : ℂ) : C(K × sphere (e p).1 r, ℂ) := .mk (fun q ↦ (q.2 : ℂ)) - w • 1
    have h_unit (w : ℂ) (hw : dist w (e p).1 < r) : IsUnit (u w) :=
      (isUnit_iff_forall_ne_zero (u w)).2 fun q ↦ by
        simpa [u, sub_eq_zero] using ne_of_mem_of_not_mem q.2.prop hw.ne
    -- Induction hypothesis over `K × circle`, for `(ζ - (e p).1) f(e.symm (ζ, x), k) / (2π)`: the
    -- first factor is, up to `I`, the derivative of the parametrisation of the circle.
    let G (x : ULift (Fin n) → ℂ) (q : K × sphere (e p).1 r) : ℂ :=
      u (e p).1 q * f (e.symm (q.2, x)) q.1 / π / 2
    have hG : ∀ᶠ x : ULift (Fin n) → ℂ in nhds (e p).2, ∀ q : K × sphere (e p).1 r,
        ContinuousAt G.uncurry (x, q) ∧ DifferentiableAt ℂ (fun z ↦ G z q) x := by
      filter_upwards [closedBall_mem_nhds (e p).2 hr] with x hx q
      have hy : ((q.2 : ℂ), x) ∈ closedBall (e p) r := max_le q.2.prop.le hx
      have h_cont : ContinuousAt f.uncurry (e.symm (q.2, x), q.1) := h_cont_at _ hy q.1
      have h_diff : DifferentiableAt ℂ (fun z : E ↦ f z q.1) _ := h_diff_at _ hy q.1
      exact ⟨by fun_prop, by fun_prop⟩
    obtain ⟨H, hH_an, hH_eq⟩ : DiscreteSeries.IsAnalyticFamily G (e p).2 :=
      ih (hG.mono fun _ hx q ↦ (hx q).1) (hG.mono fun _ hx q ↦ (hx q).2) (by simp)
    -- The Cauchy integrand `(u w)⁻¹ * H x` is analytic in `(w, x)`, because inversion is
    -- analytic at units.
    have h_inv : AnalyticAt ℂ (fun w : ℂ ↦ Ring.inverse (u w)) (e p).1 :=
      (analyticOnNhd_inverse (u (e p).1) (h_unit (e p).1 (by simpa))).comp (by fun_prop)
    have h_integrand : AnalyticAt ℂ (fun y : E ↦ Ring.inverse (u (e y).1) * H (e y).2) p :=
      ((h_inv.comp analyticAt_fst).mul (hH_an.comp analyticAt_snd)).comp (e.analyticAt p)
    -- Integration over the circle, by the angle, is a bounded operator `C(K × circle) → C(K)`.
    let param (θ : ℝ) : sphere (e p).1 r :=
      ⟨circleMap (e p).1 r θ, circleMap_mem_sphere (e p).1 hr.le θ⟩
    let ν : Measure (sphere (e p).1 r) := (volume.restrict (.Icc 0 (2 * π))).map param
    let avg : C(K × sphere (e p).1 r, ℂ) →L[ℂ] C(K, ℂ) :=
      contractSndCLM (strongIntegral ν (evalCLM ℂ))
    refine ⟨fun y : E ↦ avg (Ring.inverse (u (e y).1) * H (e y).2),
      (avg.analyticAt _).comp h_integrand, ?_⟩
    filter_upwards [e.continuousAt
      (prod_mem_nhds (ball_mem_nhds (e p).1 hr) (hH_eq.and (closedBall_mem_nhds (e p).2 hr)))] with
      y ⟨hw, hH, hx⟩
    ext k
    change strongIntegral ν (evalCLM ℂ) ((Ring.inverse (u (e y).1) * H (e y).2).curry k) = f y k
    rw [strongIntegral_eval, integral_map (by fun_prop) (by fun_prop)]
    -- What remains is Cauchy's integral formula for `z ↦ f (e.symm (z, (e y).2)) k` at `(e y).1`.
    have h_diff : DifferentiableOn ℂ (fun z : ℂ ↦ f (e.symm (z, (e y).2)) k)
        (closedBall (e p).1 r) :=
      fun z hz ↦ (h_diff_at (z, (e y).2) (max_le hz hx) k).comp_differentiableWithinAt z
        (f := fun z ↦ e.symm (z, (e y).2)) (by fun_prop)
    simpa [hH, G, ringInverse_apply_of_isUnit (h_unit (e y).1 hw), u, param] using
      integral_cauchyKernel_circleMap hw h_diff

/-- Let E and F be finite-dimensional complex normed spaces. A map f : E → F that is complex
differentiable at every point near p is analytic at p. -/
lemma analyticAt_of_eventually_differentiableAt [FiniteDimensional ℂ F] {f : E → F}
    (hf : ∀ᶠ z : E in nhds p, DifferentiableAt ℂ f z) :
    AnalyticAt ℂ f p := by
  -- In a basis of `F` each coordinate of `f` is a scalar function, to which
  -- `isAnalyticFamily_of_continuousAt_of_differentiableAt` applies with `K` a point; integration
  -- against the Dirac measure evaluates at that point.
  let e : F ≃L[ℂ] (Fin (finrank ℂ F) → ℂ) := (finBasis ℂ F).equivFunL
  have h_coord (i : Fin (finrank ℂ F)) : AnalyticAt ℂ (fun y : E ↦ e (f y) i) p := by
    have h_family : DiscreteSeries.IsAnalyticFamily (fun (y : E) (_ : Unit) ↦ e (f y) i) p := by
      refine isAnalyticFamily_of_continuousAt_of_differentiableAt (hf.mono fun z hz _ ↦ ?_)
        (hf.mono fun z hz _ ↦ by fun_prop)
      have h_cont : ContinuousAt f z := hz.continuousAt
      fun_prop
    simpa using h_family.analyticAt_integral (.dirac ())
  simpa [Function.comp_def] using (e.symm.analyticAt _).comp (AnalyticAt.pi h_coord)

/-- A complex polynomial P in finitely many variables is differentiable at every x, with
derivative v ↦ ∑ᵢ (∂P/∂Xᵢ)(x)·vᵢ, given by the formal partial derivatives. -/
@[fun_prop]
lemma hasFDerivAt_mvPolynomial_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) (x : ι → ℂ) :
    HasFDerivAt (𝕜 := ℂ) (P.eval ·) (∑ i : ι, (P.pderiv i).eval x • .proj i) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add P Q hP hQ => simpa [add_smul, sum_add_distrib] using hP.fun_add hQ
  | mul_X P i hP =>
    simpa [add_smul, sum_add_distrib, Pi.single_apply, mul_smul, ← smul_sum, apply_ite] using
      hP.fun_mul (hasFDerivAt_apply i x)

end New

/-! ## The Schwarz lemma, holomorphic parameter integrals, Mellin integrals -/

section HolomorphicIntegral

open _root_.Complex _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.Module _root_.Set

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- Schwarz lemma, at the centre of a ball: if a map f between complex normed spaces is complex
differentiable and of norm at most B on the open ball of radius r about c, then
‖f(z) − f(c)‖ ≤ (2B/r)·‖z − c‖ for z in that ball. -/
lemma New.norm_sub_le_of_holomorphic_bdd {f : E → F} {c : E} {r B : ℝ}
    (hf_diff : DifferentiableOn ℂ f (ball c r)) (hf_bound : ∀ w ∈ ball c r, ‖f w‖ ≤ B) {z : E}
    (hz : z ∈ ball c r) :
    ‖f z - f c‖ ≤ 2 * B / r * ‖z - c‖ := by
  have hc : c ∈ ball c r := mem_ball_self (pos_of_mem_ball hz)
  have h_maps : MapsTo f (ball c r) (closedBall (f c) (2 * B)) := fun w hw ↦
    mem_closedBall_iff_norm.2
      ((norm_sub_le_of_le (hf_bound w hw) (hf_bound c hc)).trans_eq (two_mul B).symm)
  simpa [dist_eq_norm] using dist_le_div_mul_dist_of_mapsTo_ball hf_diff h_maps hz

/-- A family `A` of bounded operators on a finite-dimensional space `E` is a.e. strongly measurable
if `x ↦ A x y` is so for every vector `y`. -/
lemma New.aestronglyMeasurable_clm_of_apply [FiniteDimensional ℂ E] {A : X → E →L[ℂ] F}
    (hA : ∀ y : E, AEStronglyMeasurable (fun x : X ↦ A x y) μ) :
    AEStronglyMeasurable A μ := by
  -- With a basis `b` of `E`, the operator `A x` is the sum of the rank-one operators
  -- `y ↦ (i-th coordinate of y) • A x (b i)`.
  let b : Basis (Fin (finrank ℂ E)) ℂ E := finBasis ℂ E
  let rankOne (i : Fin (finrank ℂ E)) : F →L[ℂ] E →L[ℂ] F :=
    ContinuousLinearMap.smulRightL ℂ E F (b.coord i).toContinuousLinearMap
  have h_sum (x : X) : ∑ i, rankOne i (A x (b i)) = A x :=
    ContinuousLinearMap.coe_injective (b.ext fun i ↦ by simp [rankOne, Finsupp.single_apply])
  exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (rankOne i).continuous.comp_aestronglyMeasurable (hA (b i))).congr (.of_forall h_sum)

/-- Holomorphy of a parameter integral, the parameter `w` lying in a finite-dimensional space `E`.
Let each `f w : X → F` be a.e. strongly measurable for the measure `μ`, and for all `w` near `z`
and all `x` let `f · x` be complex differentiable at `w` with `‖f w x‖ ≤ g x`, `g` integrable.
Then `w ↦ ∫ f w x dμ` is differentiable at all `w` near `z`. -/
lemma New.eventually_differentiableAt_integral {f : E → X → F} {z : E} {g : X → ℝ}
    [FiniteDimensional ℂ E] (hg : Integrable g μ) (hf : ∀ w : E, AEStronglyMeasurable (f w) μ)
    (h_dom : ∀ᶠ w : E in nhds z, ∀ x : X, DifferentiableAt ℂ (f · x) w ∧ ‖f w x‖ ≤ g x) :
    ∀ᶠ w : E in nhds z, DifferentiableAt ℂ (fun u : E ↦ ∫ x : X, f u x ∂μ) w := by
  -- Differentiate under the integral sign at each point `w` near which the hypothesis holds;
  -- the Schwarz lemma turns the bound `g` on a ball of radius `r` about `w` into the bound
  -- `2 g / r * ‖u - w‖` for `‖f u - f w‖`.
  filter_upwards [h_dom.eventually_nhds] with w hw
  obtain ⟨r, hr, h_ball⟩ :
      ∃ r > 0, ∀ u ∈ ball w r, ∀ x : X, DifferentiableAt ℂ (f · x) u ∧ ‖f u x‖ ≤ g x :=
    eventually_nhds_iff_ball.1 hw
  choose h_diff h_le using h_ball
  have hw_mem : w ∈ ball w r := mem_ball_self hr
  have h_deriv : ∀ᵐ x ∂μ, HasFDerivAt (f · x) (fderiv ℂ (f · x) w) w :=
    ae_of_all μ fun x ↦ (h_diff w hw_mem x).hasFDerivAt
  -- Each directional derivative is a limit of difference quotients, so it is measurable in `x`.
  have h_dir (y : E) : AEStronglyMeasurable (fun x ↦ fderiv ℂ (f · x) w y) μ :=
    aestronglyMeasurable_of_tendsto_ae _ (by fun_prop)
      (h_deriv.mono fun _ hx ↦ (hx.hasLineDerivAt y).tendsto_slope_zero)
  have h_int : Integrable (f w) μ := hg.mono' (hf w) (ae_of_all μ (h_le w hw_mem))
  have h_lip : ∀ᵐ x ∂μ, ∀ u ∈ ball w r, ‖f u x - f w x‖ ≤ 2 * g x / r * ‖u - w‖ :=
    .of_forall fun x u hu ↦ norm_sub_le_of_holomorphic_bdd (f := fun v : E ↦ f v x)
      (fun v hv ↦ (h_diff v hv x).differentiableWithinAt) (fun v hv ↦ h_le v hv x) hu
  have h_hasFDerivAt :
      HasFDerivAt (fun u : E ↦ ∫ x, f u x ∂μ) (∫ x, fderiv ℂ (f · x) w ∂μ) w :=
    (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds w hr) (fun u _ ↦ hf u) h_int
      (aestronglyMeasurable_clm_of_apply h_dir) h_lip (by fun_prop) h_deriv).2
  exact h_hasFDerivAt.differentiableAt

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
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.DimensionFormula
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta functions on complex tori: dimension formula, base points, multipliers

This file treats Appell–Humbert data `(B, χ)` with positive Riemann form `E` for a full lattice
`L` in a finite-dimensional complex space `V`. It proves the convergence of theta series and the
existence of a nonzero theta function. It proves that the square of the dimension of the space of
theta functions equals the index of `L` in its dual lattice, and that the twisted translations by
the dual lattice act irreducibly. It shows that multiples of a positive type have no base point.
It also defines the canonical multiplier and the normalised translations.

## Main definitions and results

* `New.IsAppellHumbert.finrank_sq_eq_relIndex`: for Appell–Humbert data with positive `E`,
  `(dim thetaSpace)² = [dual : L]`, the dimension is positive, and the twisted translations by the
  dual lattice span all endomorphisms of the space of theta functions; so the space is irreducible
  (`New.IsAppellHumbert.thetaSpace_le_of_thetaShift_mem`, `New.IsAppellHumbert.schur_lemma`).
* `New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero`: for Appell–Humbert data with
  positive `E` and `n ≥ 2` the theta functions of type `(n B, χ ^ n)` have no common zero.
* `New.ThetaTori.canonicalMultiplier`, `New.ThetaTori.normalizedShift`: a canonical multiplier
  `exp (πi E(b x, x))` for a linear map `b`, and the twisted translations divided by it, which, for
  Appell–Humbert data and `b` with `E (b u) w = E u w - E u (b w)`, obey a Heisenberg law
  (`New.IsAppellHumbert.normalizedShift_normalizedShift`).

Notions from other files:
* `New.RealComplexForm.thetaSpace`: the entire `f` with
  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`.
* `New.RealComplexForm.thetaShift`: translation by `a` twisted by `exp (-(B a z + B a a / 2))`.
* `New.RealComplexForm.dualLattice`: the `v` in `V` with `E(v, l)` an integer for all `l` in `L`.

## Relation to the literature

Frobenius' dimension formula and irreducibility of the theta group. Here the statement is
basis-free, with the square of the dimension equal to the index of the lattice in its dual. It is
proved together with irreducibility from a theta kernel on the torus without a symplectic basis, and
the orthogonality relation and the absence of base points follow. Source: G. Frobenius, Über die
Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
3473–3481.

See also `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

noncomputable section

namespace New

open _root_.FourierTransform _root_.Complex _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.QuotientAddGroup _root_.Fintype _root_.Quotient _root_.Module.Quotient _root_.QuotientAddGroup.Quotient _root_.LinearMap.BilinForm _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

include hB hf

omit hp

omit hf

/-! ### Convergence of theta series -/

/-- Normal convergence of theta series, for Appell–Humbert data (B, χ) (instance `hB`). Let `T c`,
for `c` in a finite-dimensional complex space `P`, be real-linear maps of `V`, analytic in `c`
near `b`, with `Re (B x (T b x)) > 0` for `x ≠ 0`. The series over `l ∈ L` with terms
`term q l = exp (exponent q l) / χ l`, where
`exponent q l = ξ (u + T c l) - B l z - B l (T c l) / 2` at `q = (c, ξ, u, z)`, converges at
`c = b` for every `p = (ξ, u, z)`, and its sum is analytic in `q` at `(b, p)`. -/
lemma IsAppellHumbert.summable_and_analyticAt_tsum {P : Type*} {b : P} [FinComplexSpace P]
    {T : P → V →L[ℝ] V} (hT : ∀ᶠ c : P in nhds b, ∀ x : V, AnalyticAt ℂ (fun c' : P ↦ T c' x) c)
    (hpos : ∀ x ≠ (0 : V), 0 < (B x (T b x)).re) (p : StrongDual ℂ V × V × V) :
    let exponent : P × StrongDual ℂ V × V × V → V → ℂ :=
      fun (c, ξ, u, z) (l : V) ↦ ξ (u + T c l) - B l z - B l (T c l) / 2
    let term (q : P × StrongDual ℂ V × V × V) (l : L) : ℂ := (exponent q l).exp / χ l
    Summable (term (b, p)) ∧ AnalyticAt ℂ (fun q : P × StrongDual ℂ V × V × V ↦ tsum (term q))
      (b, p) := by
  -- Near `(b, p)` the terms are bounded by a constant times `exp (-‖l‖)`, which is summable
  -- over the lattice; then differentiate under the sum.
  intro exponent term
  have T_cont : ContinuousAt T b :=
    continuousAt_clm_apply.2 fun x ↦ (hT.self_of_nhds x).continuousAt
  -- A homogenised bound on the unit sphere of `ℝ × V`, with a small extra parameter `ε`: here
  -- `r = (ε, c, ξ, u, z)`, so `r.2.1 = c` and `r.2.2 = (ξ, u, z)`, and `y = (s, x)`. At `ε = 0` it
  -- says `-Re (B x (T b x)) / 2 < s ^ 2`, true as `(s, x) ≠ 0`; it persists nearby.
  have on_sphere :
      ∀ᶠ r : ℝ × P × StrongDual ℂ V × V × V in nhds (0, b, p), ∀ y ∈ Metric.sphere (0 : ℝ × V) 1,
        (exponent (r.2.1, (y.1 * r.1) • r.2.2) y.2).re + y.1 * r.1 * ‖y.2‖ < y.1 ^ 2 := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun (s, x) hx ↦
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    -- At `r = (0, b, p)` the left side is `-Re (B x (T b x)) / 2`: negative if `x ≠ 0`, and zero
    -- if `x = 0`, when `s ≠ 0` as `(s, x)` lies on the sphere.
    have h_base : -((B x (T b x)).re / 2) < s ^ 2 := by
      rcases eq_or_ne x 0 with rfl | hx_ne
      · have hs_ne : s ≠ 0 := fun hs ↦ by simp [hs] at hx
        simpa using sq_pos_of_ne_zero hs_ne
      · linarith [hpos x hx_ne, sq_nonneg s]
    simpa [exponent] using h_base
  obtain ⟨scale, h_scale_pos, near⟩ :
      ∃ scale > (0 : ℝ), ∀ᶠ q : P × StrongDual ℂ V × V × V in nhds (b, p),
      ∀ y ∈ Metric.sphere (0 : ℝ × V) 1,
        (exponent (q.1, (y.1 * scale) • q.2) y.2).re + y.1 * scale * ‖y.2‖ < y.1 ^ 2 :=
    on_sphere.curry_nhds.exists_gt
  -- `exp (-‖l‖)` decays faster than the power `‖l‖ ^ (-rank L - 1)`, which is summable over `L`.
  have norm_tendsto : Filter.Tendsto (fun l : L ↦ ‖(l : V)‖) Filter.cofinite Filter.atTop :=
    tendsto_norm_cocompact_atTop.comp
      (L.toAddSubgroup.tendsto_coe_cofinite_of_isDiscrete
        ⟨inferInstanceAs (DiscreteTopology L)⟩)
  have h_isBigO : (fun l : L ↦ Real.exp (-1 * ‖(l : V)‖)) =O[Filter.cofinite]
      fun l : L ↦ ‖(l : V)‖ ^ (-(Module.finrank ℤ L : ℝ) - 1) :=
    (isLittleO_exp_neg_mul_rpow_atTop one_pos _).isBigO.comp_tendsto norm_tendsto
  let g (l : L) : ℝ := Real.exp (scale⁻¹ ^ 2) * Real.exp (-1 * ‖(l : V)‖)
  have g_summable : Summable g :=
    (summable_of_isBigO (ZLattice.summable_norm_rpow L _ (sub_one_lt _)) h_isBigO).mul_left _
  -- At the point of the sphere in the direction `(scale⁻¹, l)` all terms are homogeneous of degree
  -- two, and the bound reads `Re (exponent q l) + ‖l‖ < scale⁻¹ ^ 2`.
  have bound : ∀ᶠ q in nhds (b, p), ∀ l, ‖term q l‖ ≤ g l := by
    filter_upwards [near] with q hq l
    have h_unit : NormedSpace.normalize (scale⁻¹, (l : V)) ∈ Metric.sphere (0 : ℝ × V) 1 := by
      simp [h_scale_pos.ne']
    -- Multiply the bound at this unit vector by the square of the norm of `(scale⁻¹, l)`.
    have h_re : (exponent q l).re + ‖(l : V)‖ ≤ scale⁻¹ ^ 2 := by
      simpa [exponent, -Prod.norm_mk, h_scale_pos.ne', NormedSpace.normalize, norm_smul, fieldLe]
        using (hq _ h_unit).le
    calc ‖term q l‖
      _ = Real.exp (exponent q l).re := by simp [term, norm_exp, hB.norm_eq_one _ l.prop]
      _ ≤ Real.exp (scale⁻¹ ^ 2 - ‖(l : V)‖) := Real.exp_le_exp.mpr (by linarith)
      _ = g l := by simp [g, sub_eq_add_neg, Real.exp_add]
  refine ⟨g_summable.of_norm_bounded bound.self_of_nhds, ?_⟩
  -- The sum is an integral against counting measure.
  borelize V
  have dominated : ∀ᶠ q in nhds (b, p), ∀ l,
      DifferentiableAt ℂ (fun q ↦ term q l) q ∧ ‖term q l‖ ≤ g l := by
    filter_upwards [bound, hT.prod_inl_nhds p] with q hq T_an l
    exact ⟨by fun_prop, hq l⟩
  have h_analytic_integral :
      AnalyticAt ℂ (fun q ↦ ∫ l, term q l ∂Measure.count) (b, p) :=
    analyticAt_of_eventually_differentiableAt
      (eventually_differentiableAt_integral (integrable_count_iff.2 g_summable.abs) (by fun_prop)
        dominated)
  simpa [integral_count_eq_tsum] using h_analytic_integral

/-- Let `L` be a full-rank lattice in a finite-dimensional complex space `V`, and let (B, χ) be
Appell–Humbert data (instance `hB`) with `Re B(x, x) > 0` for `x ≠ 0`. The Poincaré series
`K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l, y) − B(l, l)/2)/χ(l)` has these properties: (a) it
converges for all `x, y`; (b) it is jointly continuous in `(x, y)`; (c) for each `x` it is a theta
function of type (B, χ) in `y`; (d) the diagonal `x ↦ K(x, x)` has mean `(χ 0)⁻¹` over `V ⧸ L`; and
(e) it does not vanish at some point `(w, w)`. -/
lemma IsAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean
    (h_pos : ∀ x ≠ (0 : V), 0 < (B x x).re) :
    -- (a)
    (∀ x y : V, Summable (hB.poincareTerm x y)) ∧
    -- (b)
    Continuous ↿hB.poincareSeries ∧
    -- (c)
    (∀ x : V, hB.poincareSeries x ∈ B.thetaSpace χ) ∧
    -- (d)
    quotMean L.toAddSubgroup (fun x : V ↦ hB.poincareSeries x x) = (χ 0)⁻¹ ∧
    -- (e)
    ∃ w : V, hB.poincareSeries w w ≠ 0 := by
  -- The series is the case `T = 1` of `summable_and_analyticAt_tsum`, at the parameters
  -- `(B x, y - x, y)`; as `T` is constant, any base point `b` serves.
  let t : StrongDual ℂ V × V × V → L → ℂ :=
    fun (ξ, u, z) (l : L) ↦ (ξ (u + l) - B l z - B l l / 2).exp / χ l
  have h_T_an : ∀ᶠ c : ℂ in nhds I, ∀ x : V,
      AnalyticAt ℂ (fun c' : ℂ ↦ (1 : ℂ → V →L[ℝ] V) c' x) c := by simp [analyticAt_const]
  have series (p : StrongDual ℂ V × V × V) :
      Summable (t p) ∧ AnalyticAt ℂ (fun q ↦ tsum (t q)) p :=
    (hB.summable_and_analyticAt_tsum (b := I) (T := 1) h_T_an h_pos p).imp_right
      fun h ↦ h.comp (f := fun q ↦ (I, q)) (by fun_prop)
  have mean : (quotMean L.toAddSubgroup fun x ↦ hB.poincareSeries x x) = (χ 0)⁻¹ := by
    -- On the diagonal the series is `∑ l, 𝐞 (B.riemannForm x l) * t 0 l`, a Fourier series on
    -- `V ⧸ L`; its mean is the coefficient at `l = 0`.
    have h_term (x : V) (l : L) : hB.poincareTerm x x l = 𝐞 (B.riemannForm x l) * t 0 l := by
      simp [t, poincareTerm, exp_sub, ← hB.sub_eq_riemannForm, field]
    have coef : ∑' l : ({0} : Set L), t 0 l =
        quotMean L.toAddSubgroup fun x ↦ ∑' l : L, 𝐞 (B.riemannForm x l) * t 0 l :=
      (isPosRiemann_of_re_pos h_pos).isDualFamily.tsum_coeff_eq_quotMean
        (fun l : L ↦ ⟨l, hB.le_dualLattice l.prop⟩) (S := {0}) (by simp) (series 0).1
    have h_series (x : V) : hB.poincareSeries x x = ∑' l : L, 𝐞 (B.riemannForm x l) * t 0 l := by
      simp only [poincareSeries]
      exact tsum_congr (h_term x)
    simp only [h_series, ← coef]
    simp [t]
  refine ⟨fun x y ↦ (series (B x, y - x, y)).1, ?_, fun x ↦ ⟨fun y ↦ ?_, fun m hm z ↦ ?_⟩, mean, ?_⟩
  · exact (AnalyticOnNhd.continuous fun p _ ↦ (series p).2).comp
      (f := fun p : V × V ↦ (B p.1, p.2 - p.1, p.2)) (by fun_prop)
  · exact (series _).2.differentiableAt.comp (f := fun y ↦ (B x, y - x, y)) y (by fun_prop)
  · -- Translating `z` by `m` shifts the summation index by `m`, up to the factor of automorphy:
    -- use the cocycle rule for `χ (m + l)` and `B m l - B l m = 2 π I * B.riemannForm m l`.
    have shift (l : L) : hB.poincareTerm x (z + m) l =
        χ m * (B m z + B m m / 2).exp * hB.poincareTerm x z (Equiv.addLeft ⟨m, hm⟩ l) := by
      have hχ_m : χ m ≠ 0 := hB.ne_zero hm
      have hχ_l : χ l ≠ 0 := hB.ne_zero l.prop
      simp [poincareTerm, hB.semicharacter, hm, field, ← exp_add]
      -- The exponents differ by `(B m l - B l m) / 2 + π I E(l, m)`, which is zero.
      congr 1
      linear_combination (-1 / 2 : ℂ) * hB.sub_eq_riemannForm (l : V) m
    rw [poincareSeries, tsum_congr shift, tsum_mul_left, Equiv.tsum_eq, poincareSeries]
  · -- A function with nonzero mean is not identically zero.
    contrapose! mean
    simp [mean, hB.ne_zero, eq_comm]

omit [IsFullRankLattice L] in
/-- The form `B (I • u) v + I * B u v`, which is `2 I` times the part of `B` that is complex-linear
in the first variable, is symmetric. -/
lemma IsAppellHumbert.linearPart_symm (u v : V) :
    B (I • u) v + I * B u v = B (I • v) u + I * B v u := by
  simpa [Complex.ext_iff, hB.re_symm, add_comm] using hB.re_symm (I • u) (I • v)

include hp

/-- For Appell–Humbert data (B, χ) (instance `hB`) whose Riemann form is positive (instance `hp`)
there is a nonzero theta function of type (B, χ). -/
lemma IsAppellHumbert.exists_mem_thetaSpace_ne_zero : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := by
  -- `T` is minus the part of `B` that is complex-linear in the first variable, so that `B + T` is
  -- hermitian, with the same Riemann form. Its Poincaré series is not zero at some point `(w, w)`.
  let T : RealComplexForm V := (I / 2) • (B ∘L .lsmul ℝ ℂ I + I • B)
  have T_symm {u v : V} : T u v = T v u :=
    congrArg (fun w : ℂ ↦ I / 2 * w) (hB.linearPart_symm u v)
  -- As `T` is symmetric, its Riemann form vanishes, and `(B + T, χ)` are Appell–Humbert data.
  have h_riem : (B + T).riemannForm = B.riemannForm := by
    ext u v
    simp [riemannForm_def, T_symm]
  have hB' : IsAppellHumbert (B + T) χ :=
    { re_symm := fun u v ↦ by simp [hB.re_symm u v, T_symm]
      norm_eq_one := hB.norm_eq_one
      semicharacter := by simpa [h_riem] using hB.semicharacter }
  -- The real part of `(B + T) x x` is `π E(x, i x)`, positive for `x ≠ 0`.
  have h_re (x : V) : ((B + T) x x).re = Real.pi * B.riemannForm x (I • x) := by
    simp [T, riemannForm_def, field]
    ring
  have pos : ∀ x ≠ 0, 0 < ((B + T) x x).re := fun x hx ↦ by
    rw [h_re x]
    exact mul_pos Real.pi_pos (hp.riemannForm_pos x hx)
  obtain ⟨-, -, series_mem, -, w, hw⟩ := hB'.poincareSeries_mem_thetaSpace_and_quotMean pos
  -- A factor without zeros carries theta functions for `B + T` to theta functions for `B`.
  have mem : (fun z ↦ ((B z z - (B + T) z z) / 2).exp * hB'.poincareSeries w z) ∈
      B.thetaSpace χ :=
    hB'.exp_mul_mem_thetaSpace hB h_riem (fun _ _ ↦ rfl) (series_mem w)
  exact ⟨_, mem, fun h_zero ↦ mul_ne_zero (exp_ne_zero _) hw (congrFun h_zero w)⟩

/-- The form `T u v = (i / 2) (C (i u) v + i C u v)`, which is minus the part of `C` that is
complex-linear in the first variable. -/
def linearPartForm (C : RealComplexForm V) : RealComplexForm V :=
  (I / 2) • (C ∘L .lsmul ℝ ℂ I + I • C)

omit [IsFullRankLattice L] hB hp in
/-- The twisted translates of a theta function `f`, `(u, z) ↦ thetaShift B u f z`, form a continuous
function of two variables. -/
lemma continuous_uncurry_thetaShift (f : B.thetaSpace χ) :
    Continuous ↿(fun u : V ↦ B.thetaShift u f) :=
  .mul (by fun_prop) ((differentiable_of_mem_thetaSpace f.prop).continuous.comp (by fun_prop))

/-- For tuples `s`, `t` of theta functions, the function
`x ↦ exp (T b b / 2) * ∑ i, conj ((thetaShift x (s i)) 0) * (thetaShift x (t i)) b` on `V`, with `T`
the form `linearPartForm B`. Its mean over `V ⧸ L` pairs `s` with `t`. -/
def pairingIntegrand {n : ℕ} (s t : Fin n → B.thetaSpace χ) (b : V) : V → ℂ :=
  fun x : V ↦
    (linearPartForm B b b / 2).exp *
      ∑ i : Fin n, conj (B.thetaShift x (s i) 0) * B.thetaShift x (t i) b

end New

/-!
## Multiples of a positive type have no base point

Throughout, `L` is a full lattice in a finite-dimensional complex space `V`, and `(B, χ)` are
Appell–Humbert data for `L` (`New.IsAppellHumbert`) whose Riemann form is positive
(`New.IsPosRiemann`).
-/

section BasePointFree

open _root_.GRHReadable.New _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.thetaSpace _root_.Complex

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L]
  {B : LatticeForm L} {χ : V → ℂ}

/-- Let f and g be entire functions on a finite-dimensional complex space with f·g = 0. If f is not
identically zero, then g is identically zero. -/
lemma New.ThetaTori.eq_zero_of_differentiable_of_mul_eq_zero {f g : V → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : f * g = 0) (hf_ne : f ≠ 0) :
    g = 0 := by
  -- `g` vanishes near a point where `f` does not, hence everywhere by the identity theorem.
  obtain ⟨z, hz⟩ : ∃ z : V, f z ≠ 0 := Function.ne_iff.mp hf_ne
  have h_near : g =ᶠ[nhds z] 0 := by
    filter_upwards [(hf z).continuousAt.eventually_ne hz] with w hw
    exact (mul_eq_zero.mp (congrFun h w)).resolve_left hw
  exact AnalyticOnNhd.eq_of_eventuallyEq
    (fun w _ ↦ analyticAt_of_eventually_differentiableAt (.of_forall hg)) analyticOnNhd_const h_near

end BasePointFree

/-!
## The canonical multiplier and normalised translations

* `New.ThetaTori.canonicalMultiplier`: for a linear map `b`, the multiplier `exp (π i E(b x, x))`,
  defined on all of `V`. By `New.ThetaTori.isAppellHumbert_canonicalMultiplier` it satisfies the
  Appell–Humbert conditions `New.IsAppellHumbert` if b + b* = 1 (adjoint for `E`), the real part of
  `B` is symmetric and `E(b L, L)` is integral.
* `New.ThetaTori.normalizedShift`: the twisted translation `New.RealComplexForm.thetaShift B x`
  divided by this multiplier. The theta functions are the entire functions fixed by it along `L`
  (`New.ThetaTori.mem_thetaSpace_iff_normalizedShift`). If b + b* = 1 and `B` admits some
  Appell–Humbert multiplier, it obeys the Heisenberg law
  `New.IsAppellHumbert.normalizedShift_normalizedShift`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Sigma.Basic
attribute [-instance] _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication

Let `L` be a period pair with lattice Λ, Weierstrass function ℘ and invariants g₂, g₃. The sigma
function `PeriodPair.σ` is built as an odd theta function for the form H(l, z) = (π/A)·l̄·z, where A
is the area of Λ; it differs from the classical sigma function by a factor exp(cz²). Its addition
formula and the description of the theta functions for twice the form give the duplication formula
of σ and the classical facts on ℘.

## Main definitions and results

* `New.IsAppellHumbert.theta_eq_zero_iff_mem_lattice`, `New.IsAppellHumbert.deriv_theta_ne_zero`,
  `New.IsAppellHumbert.thetaSpace_two_eq_span_pair`: a theta function f ≠ 0 for (H, χ) with
  f(0) = 0 has simple zeros exactly on Λ, and ℘f² and f² span the theta functions for (2H, χ²);
  `New.IsAppellHumbert.thetaSpace_two_eq_span` collects the three.
* `PeriodPair.σ`, `New.sigma_add_mul_sigma_sub`: for u and v outside Λ,
  σ(u + v)σ(u − v) = (℘(v) − ℘(u))σ(u)²σ(v)².
* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: the duplication formula `σ(2z) = -℘'(z) σ(z)⁴`.
* `New.CMLattice d`: a lattice `Λ` with a point `t` of order two such that `℘''(t) = 2` and a
  square root `a₁` of `12 ℘(t)`. For `d ≠ 0` the lattice is also stable under multiplication by
  `New.quadInt d`, and neither `ω t` nor `ω̄ t` lies in it, where `ω = New.quadGen d`.
* `New.exists_lattice_eq_mul_tau`: every lattice is a(ℤτ + ℤ) with τ in the upper half plane.
* `New.g₂_eq_eisenstein`, `New.g₃_eq_eisenstein`, `New.g₂_pow_three_sub_g₃_sq_eq_discriminant`: g₂,
  g₃ and g₂³ − 27 g₃² of that lattice in terms of E₄(τ), E₆(τ) and Δ(τ).
* `New.exists_lattice_of_g₂_g₃`: conversely, every pair (a, b) with a³ − 27 b² ≠ 0 is (g₂, g₃) of a
  lattice (uniformization). The proof finds τ as a zero of a form of weight 12 that tends to 1 at
  the cusp: without a zero, its inverse would be a nonzero modular form of negative weight.

Notions from other files:
* `New.RealComplexForm.thetaSpace` Λ B χ: the entire f with f(z + l) = χ(l)·exp(B(l, z) + B(l,
  l)/2)·f(z) for l ∈ Λ. A `New.ThetaTori.LatticeForm Λ` is a form B that carries Λ in its type.
* `New.RealComplexForm.riemannForm`: the Riemann form of B, E(u, v) = Im(B(u, v) − B(v, u))/(2π).
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on Λ one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)).

## Relation to the literature

Known result: Sigma and theta functions of a lattice, their addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
-/

noncomputable section

/-!
## The sigma function of a lattice and its addition formula

The sigma function is not defined by the Weierstrass product.
-/

section SigmaFunction

open _root_.Complex _root_.ComplexConjugate _root_.Module _root_.Basis _root_.Module.Basis _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Set _root_.GRHReadable.New.IsAppellHumbert

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

open _root_.PeriodPair in
/-- The area of the period parallelogram spanned by `ω₁` and `ω₂`. -/
def PeriodPair.area : ℝ := |(conj L.ω₁ * L.ω₂).im|

open _root_.PeriodPair in
/-- The hermitian form (l, z) ↦ (π/A)·l̄·z on ℂ, A the area of the lattice of L, as a map
real-linear in l and complex-linear in z. -/
def PeriodPair.hermitianForm : ThetaTori.LatticeForm L.lattice :=
  (Real.pi / L.area) • (ContinuousLinearMap.mul ℂ ℂ).restrictScalars ℝ ∘L conjCLE

open _root_.PeriodPair in
/-- Multiplication by a maps the lattice of L into that of M, and a·ā·area(L) = N·area(M). For a ≠ 0
this says that multiplication by a is an isogeny of degree N from L to M. -/
@[simp] def PeriodPair.IsIsogeny (M : PeriodPair) (a : ℂ) (N : ℕ) : Prop :=
  (∀ x ∈ L.lattice, a * x ∈ M.lattice) ∧ a * conj a * L.area = N * M.area

namespace New

@[simp]
lemma area_pos : 0 < L.area := by
  -- The area is the absolute value of the determinant of the basis `ω₁, ω₂` against `1, I`.
  simpa [area, det, toMatrix, Matrix.det_succ_column_zero] using basisOneI.isUnit_det L.basis

open scoped _root_.Classical in
/-- The multiplier of the sigma function: `1` on twice the lattice, `-1` elsewhere. -/
def sigmaSign (w : ℂ) : ℂ := if w / 2 ∈ L.lattice then 1 else -1

@[simp] lemma hermitianForm_apply (l z : ℂ) :
    L.hermitianForm l z = Real.pi / L.area * (z * conj l) := by
  simp [hermitianForm, field]

/-- The Riemann form of the hermitian form (π/A)·l̄z of a period lattice of area A takes (u, v)
to Im(ūv)/A. -/
lemma riemannForm_hermitianForm (u v : ℂ) :
    L.hermitianForm.riemannForm u v = (conj u * v).im / L.area := by
  have im_sub : (L.hermitianForm u v - L.hermitianForm v u).im =
      2 * Real.pi * ((conj u * v).im / L.area) := by simp; ring
  simp only [riemannForm, AddMonoidHom.mk'_apply, LinearMap.mk₂_apply, im_sub]
  field

end New

end SigmaFunction

/-!
## Points of the Weierstrass cubic and derivatives of ℘

* `New.deriv_derivWeierstrassP`: `℘'' = 6 ℘² - g₂/2` off the lattice.
-/

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants

* `New.weierstrass_disc_ne_zero`: g₂³ − 27 g₃² ≠ 0, because Δ has no zero.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermitianMatrices
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- For a hermitian involution `J`, the determinant of an element of `U J`, the group of `g` with
`gᴴ * J * g = J`, has absolute value `1`. -/
@[simp]
theorem U.norm_det : ‖g.val.val.det‖ = 1 :=
  -- `U.det` is the determinant as a homomorphism into the complex numbers of absolute value `1`
  norm_coe_unitary (U.det (det_ne_zero J).isUnit g)

end UnitaryNorm

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.CayleyChart
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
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

section SkewCoordinates

open _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap _root_.Algebra _root_.Fintype _root_.GRHReadable.New.IsHermitianInvolution _root_.Topology

variable {n : Type _} [Fintype n] [DecidableEq n] {J x : Matrix n n ℂ} [IsHermitianInvolution J]
  (y : Matrix n n ℝ)

/-- For complex square matrices P of size m and Q of size n, the real-linear map X ↦ PXQ on
complex m×n matrices has determinant |det P|^(2n)·|det Q|^(2m). -/
theorem det_mulLeft_mulRight_real {m : Type _} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ)
    (Q : Matrix n n ℂ) :
    (mulRightLinearMap m ℝ Q ∘ₗ mulLeftLinearMap n ℝ P).det =
      ‖det P‖ ^ (2 * card n) * ‖(det Q : ℂ)‖ ^ (2 * card m) := by
  -- Over `ℂ` the map has matrix `P ⊗ Qᵀ` in the standard basis; its real determinant is the
  -- norm `|·|²` of the complex one.
  set T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ :=
    mulRightLinearMap m ℂ Q ∘ₗ mulLeftLinearMap n ℂ P
  have h_matrix : toMatrix (stdBasis ℂ m n) (stdBasis ℂ m n) T = kronecker P Qᵀ := by
    simp [T, ← ext_iff, toMatrix_apply, stdBasis, mul_apply, Pi.single_apply, ite_apply]
  have h_det : T.det = P.det ^ card n * Q.det ^ card m := by
    rw [← det_toMatrix (stdBasis ℂ m n), h_matrix, kronecker, det_kronecker, det_transpose]
  exact T.det_restrictScalars.trans (by simp [h_det, norm_complex_eq, pow_mul, Complex.sq_norm])

section

omit [Fintype n]

/-- `skewCoords` reads the real coordinates y back from the skew-hermitian matrix `skewOfReal y`. -/
@[simp]
theorem skewCoords_skewOfReal : skewCoords (skewOfReal y) = y := by
  ext a b
  obtain rfl | hab := eq_or_ne a b
  · simp [skewCoords, skewOfReal]
  · suffices ((y a b - y b a) / √2 + (y a b + y b a) / √2) / √2 = y a b by
      simpa [skewCoords, skewOfReal, hab]
    rw [← add_div, div_div, Real.mul_self_sqrt zero_le_two]
    ring

/-- The matrix `skewOfReal y` with real coordinates y is skew-hermitian. -/
@[simp]
theorem conjTranspose_skewOfReal : (skewOfReal y)ᴴ = -skewOfReal y := by
  ext a b
  obtain rfl | hab := eq_or_ne a b
  · simp [skewOfReal]
    ring
  · simp [skewOfReal, hab, hab.symm]
    ring

/-- A skew-hermitian matrix x is recovered by `skewOfReal` from its real coordinates
`skewCoords x`. -/
@[simp]
lemma skewOfReal_skewCoords (hx : xᴴ = -x) : skewOfReal (skewCoords x) = x := by
  ext a b
  obtain ⟨h_re, h_im⟩ : (x b a).re = -(x a b).re ∧ (x b a).im = (x a b).im := by
    simpa [Complex.ext_iff] using (congr_fun₂ hx a b : star (x b a) = -x a b)
  obtain rfl | hab := eq_or_ne a b
  · simp [skewCoords, skewOfReal, Complex.ext_iff, show (x a a).re = 0 by linarith]
  · suffices (((x a b).re + (x a b).im) / √2 - ((x b a).re + (x b a).im) / √2) / √2 = (x a b).re ∧
        (((x a b).re + (x a b).im) / √2 + ((x b a).re + (x b a).im) / √2) / √2 = (x a b).im by
      simpa [skewCoords, skewOfReal, Complex.ext_iff, hab, hab.symm]
    rw [h_re, h_im, ← sub_div, ← add_div, div_div, div_div, Real.mul_self_sqrt zero_le_two]
    constructor <;> ring

end

end SkewCoordinates

/-! ## The logarithmic derivative, Jacobians of congruences, measure-preserving maps -/

section LogDerivative

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Module _root_.Matrix.Module _root_.Real _root_.Complex _root_.LinearMap _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.IsHermitianInvolution

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {V W : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (Φ : V → U J) (p : V)

/-! ### The logarithmic derivative -/

/-- The condition that a map Φ from a real normed space to U(J), viewed as matrix-valued, is
real differentiable at the point p. -/
abbrev DifferentiableAtU : Prop := DifferentiableAt ℝ (fun x : V ↦ (Φ x : Matrix n n ℂ)) p

/-- For Φ : V → U(J), the real linear map v ↦ Φ(p)ᴴ J dΦ_p(v), that is the form Jg⁻¹dg pulled back
by Φ at p. -/
noncomputable def logDerivU : V →ₗ[ℝ] Matrix n n ℂ :=
  mulLeft ℝ ((Φ p : Matrix n n ℂ)ᴴ * J) ∘ₗ
    (fderiv ℝ (fun x : V ↦ (Φ x : Matrix n n ℂ)) p).toLinearMap

variable {Φ p} [IsHermitianInvolution J] [FiniteDimensional ℝ W]

/-! ### Determinants -/

/-- Read real `n × n` matrices as skew-hermitian ones through `New.skewOfReal` and
`New.skewCoords`. Let `e` identify them with `V`, and let `L` be a linear map from `V` to them.
Following `L` by the congruence `S ↦ Cᴴ * S * C` multiplies `|det (e ∘ L)|` by `‖det C‖ ^ (2 n)`. -/
theorem abs_det_skew_congruence (e : Matrix n n ℝ ≃ₗ[ℝ] V) (C : Matrix n n ℂ)
    (L : V →ₗ[ℝ] Matrix n n ℝ) :
    |(e.toLinearMap ∘ₗ skewCoords ∘ₗ mulLeftRight ℝ (Cᴴ, C) ∘ₗ skewOfReal (n := n) ∘ₗ L).det| =
      ‖C.det‖ ^ (2 * card n) * |(e.toLinearMap ∘ₗ L).det| := by
  -- `T` is the congruence on skew-hermitian matrices. Every matrix is `s + I • s'` with `s`, `s'`
  -- skew-hermitian, so `X ↦ Cᴴ * X * C` is conjugate to `T × T` and its determinant is `det T ^ 2`.
  set T : End ℝ (Matrix n n ℝ) := skewCoords ∘ₗ mulLeftRight ℝ (Cᴴ, C) ∘ₗ skewOfReal
  have h_inj : Function.Injective ((skewOfReal (n := n)).coprod (I • skewOfReal)) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨s, s'⟩ hs ↦ ?_
    replace hs : skewOfReal s + I • skewOfReal s' = 0 := by simpa using hs
    have hs_star : -skewOfReal s + I • skewOfReal s' = 0 := by
      simpa using congrArg conjTranspose hs
    have hs_zero : skewOfReal s = 0 := by
      linear_combination (norm := module) (2⁻¹ : ℂ) • hs - (2⁻¹ : ℂ) • hs_star
    have hs'_zero : skewOfReal s' = 0 := by simpa [hs_zero] using hs
    exact Prod.ext (by simpa using congrArg skewCoords hs_zero)
      (by simpa using congrArg skewCoords hs'_zero)
  let φ : (Matrix n n ℝ × Matrix n n ℝ) ≃ₗ[ℝ] Matrix n n ℂ :=
    linearEquivOfInjective _ h_inj (by simp +arith [finrank_matrix])
  set M : End ℝ (Matrix n n ℂ) := mulRightLinearMap n ℝ C ∘ₗ mulLeftLinearMap n ℝ Cᴴ
  have h_conj : φ.toLinearMap ∘ₗ T.prodMap T ∘ₗ φ.symm.toLinearMap = M := by
    rw [← LinearMap.comp_assoc, LinearEquiv.comp_toLinearMap_symm_eq]
    simp [φ, T, M, skewOfReal_skewCoords, mul_add, conjTranspose_skewOfReal, mul_assoc, add_mul,
      DFunLike.ext_iff]
  -- `X ↦ Cᴴ * X * C` has real determinant `‖det Cᴴ‖ ^ (2 n) * ‖det C‖ ^ (2 n)`.
  have h_det_sq : T.det * T.det = (‖C.det‖ ^ (2 * card n)) ^ 2 := by
    rw [← det_prodMap, ← LinearMap.det_conj _ φ, h_conj, det_mulLeft_mulRight_real Cᴴ C]
    simp [pow_two]
  have h_factor : e.toLinearMap ∘ₗ skewCoords ∘ₗ mulLeftRight ℝ (Cᴴ, C) ∘ₗ skewOfReal ∘ₗ L =
      (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) * (e.toLinearMap ∘ₗ L) := by
    simp [T, DFunLike.ext_iff]
  rw [h_factor, map_mul, abs_mul, LinearMap.det_conj T e, ← sqrt_mul_self_eq_abs, h_det_sq,
    sqrt_sq (by positivity)]

variable [FiniteDimensional ℝ V]

variable [MeasureSpace V]
  [BorelSpace V]
  [(volume (α := V)).IsAddHaarMeasure]
  [MeasureSpace W]
  [BorelSpace W]
  [(volume (α := W)).IsAddHaarMeasure]
  {a b : ℝ}
  {q : V → ℝ}
  {q' : W → ℝ}

/-! ### The scalar circle, and volumes normalised by a Gaussian -/

/-- For real t, the scalar matrix e^{it}·1 as an element of U(J). -/
noncomputable def circleScalar (t : ℝ) : U J :=
  U.of isUnit (Complex.exp (t * I) • 1) (by simp [smul_smul, mul_conj'])

end LogDerivative

/-!
## The Cayley chart and the Haar measure on U(J)

* `New.Haar.lintegral_chart_rotate_le`: an injective parametrisation, rotated by a generic scalar,
  integrates to at most the full integral.

No chart is assumed to cover almost all of U(J). Instead, rotating by a generic scalar e^{it} moves
almost all points of any parametrisation into the Cayley chart.
-/

section CompactDualMeasure

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.GRHReadable.New.IsHermitianInvolution _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype

section

variable {n : Type} [Fintype n] [DecidableEq n] (J J' : Matrix n n ℂ) [IsHermitianInvolution J]
  (y : Matrix n n ℝ)

/-- The matrix 1 − ½J⁻¹Y, where Y is the skew-hermitian matrix `New.skewOfReal` y attached to the
real matrix y; the denominator in Cayley's chart. -/
def cayleyDenom : Matrix n n ℂ := 1 - (2⁻¹ : ℂ) • (J⁻¹ * skewOfReal y)

/-- The matrix 2 D⁻¹ - 1, D = `New.cayleyDenom` J y, preserves the form of the hermitian
involution J, also where D is singular. -/
theorem gram_two_smul_inv_cayleyDenom_sub_one :
    ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1)ᴴ * J * ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1) = J := by
  -- If `D` is singular then `D⁻¹ = 0` and the matrix is `-1`. Otherwise `M = D⁻¹` satisfies
  -- `Mᴴ J + J M = 2 Mᴴ J M`, because `J D + Dᴴ J = 2 J`.
  set D : Matrix n n ℂ := cayleyDenom J y with hD
  obtain ⟨-, h_inv⟩ | h_zero := D.nonsing_inv_cancel_or_zero
  · have h_JD : J * D = J - (2⁻¹ : ℂ) • skewOfReal y := by
      simp [hD, cayleyDenom, inv_eq_right_inv (IsHermitianInvolution.mul_self (J := J)),
        Matrix.mul_sub, ← Matrix.mul_assoc, IsHermitianInvolution.mul_self]
    have h_sum : J * D + Dᴴ * J = (2 : ℂ) • J := by
      rw [show Dᴴ * J = (J * D)ᴴ by simp [isHermitian.eq], h_JD]
      simp [isHermitian.eq]
      module
    have h_inv_sum : D⁻¹ᴴ * J + J * D⁻¹ = (2 : ℂ) • (D⁻¹ᴴ * J * D⁻¹) :=
      calc
        _ = D⁻¹ᴴ * J * (D * D⁻¹) + (D * D⁻¹)ᴴ * J * D⁻¹ := by simp [h_inv]
        _ = D⁻¹ᴴ * (J * D + Dᴴ * J) * D⁻¹ := by simp [Matrix.mul_add, Matrix.add_mul, mul_assoc]
        _ = _ := by simp [h_sum]
    calc
      _ = (2 : ℂ) • ((2 : ℂ) • (D⁻¹ᴴ * J * D⁻¹) - (D⁻¹ᴴ * J + J * D⁻¹)) + J := by
        simp [Matrix.mul_sub, Matrix.sub_mul]
        module
      _ = J := by simp [h_inv_sum]
  · simp [h_zero]

attribute [local simp] cayleyDenom in
/-- The Cayley chart. Put X = J⁻¹ (`New.skewOfReal` y) / 2, so that `New.cayleyDenom` J y = 1 - X.
This is the element of U(J) with matrix 2 (1 - X)⁻¹ - 1, which equals the Cayley transform
(1 + X)(1 - X)⁻¹ when 1 - X is invertible. For a hermitian involution J this matrix always lies in
U(J). Where 1 - X is singular, Mathlib's inverse is 0 and the value is -1. -/
@[simps! -isSimp coe_val]
def cayleyChart : U J :=
  U.of IsHermitianInvolution.isUnit ((2 : ℂ) • (cayleyDenom J y)⁻¹ - 1)
    (by simpa using gram_two_smul_inv_cayleyDenom_sub_one J y)

/-- The real number (|det J| · |det(1 − ½J⁻¹S)|²)^(−N), where S = `New.skewOfReal` y is the
skew-hermitian matrix with coordinates y and N = card n. It is the Jacobian of the Cayley chart. -/
abbrev cayleyDensity : ℝ := ((‖J.det‖ * ‖(cayleyDenom J y).det‖ ^ 2) ^ card n)⁻¹

/-- The number 2π^k r^{k−1}/(k−1)!; for k ≥ 1 the sphere of radius ρ in ℂ^k has area ρ times its
value at r = ρ². -/
@[simp]
abbrev sphereDensity (k : ℕ) (r : ℝ) : ℝ := 2 * Real.pi ^ k / (k - 1).factorial * r ^ (k - 1)

/-- The number ∏_{i<j} 2π^(i+1)/i!, a product of areas of unit spheres: the volume of the compact
unitary group U(j) for the metric in which the chart has density `New.cayleyDensity`. -/
def volU (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, sphereDensity (i + 1) 1

/-- The measure on U(J) obtained from Lebesgue measure on the real matrices y with
det (`New.cayleyDenom` J y) ≠ 0, with density `New.cayleyDensity` J y divided by
`New.volU` (card n), by pushing forward along `New.cayleyChart` J. The set is taken as a subtype
because the chart is a measurable embedding there (`New.measurableEmbedding_cayleyChart`);
`New.lintegral_eq_cayleyChart` is the formula to use. For a hermitian involution J it is a Haar
measure. The constant `New.volU` (card n) is chosen so that the mass is 1 for J = 1
(`New.isProbabilityMeasure_haarU`). -/
def haarU : Measure (U J) :=
  Measure.map ({y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0}.domRestrict (cayleyChart J))
    ((volume.withDensity fun y ↦ ENNReal.ofReal (cayleyDensity J y / volU (card n))).comap (↑))

/-- The measure space structure on U(J) whose `volume` is `New.haarU` J. -/
instance measureSpaceU : MeasureSpace (U J) := ⟨haarU J⟩

@[simp]
lemma volU_pos (j : ℕ) : 0 < volU j := by
  unfold volU
  positivity

/-- For J = 1 the denominator 1 - (`New.skewOfReal` y) / 2 of the Cayley chart is invertible for
every y, because its hermitian part is the identity. -/
@[simp]
lemma det_cayleyDenom_one_ne_zero : (cayleyDenom 1 y).det ≠ 0 :=
  IsAccretive.det_ne_zero (by norm_num [IsAccretive, PosDef.ofNat, cayleyDenom])

section

variable {J J' y} [IsHermitianInvolution J']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[fun_prop]
theorem measurable_cayleyChart : Measurable (cayleyChart J) := by
  suffices h : Measurable fun y : Matrix n n ℝ ↦ (cayleyChart J y : Matrix n n ℂ) by
    simpa [measurable_comap_iff, Function.comp_def] using h
  simp only [val_cayleyChart_coe, Matrix.inv_def, Ring.inverse_eq_inv']
  fun_prop

omit [IsHermitianInvolution J] in
@[fun_prop]
theorem continuous_cayleyDenom : Continuous (cayleyDenom J) := by fun_prop [cayleyDenom]

omit [IsHermitianInvolution J] in
/-- The domain of the Cayley chart is measurable, being open. -/
theorem measurableSet_det_cayleyDenom_ne_zero :
    MeasurableSet {y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0} :=
  continuous_cayleyDenom.matrix_det.isOpen_support.measurableSet

/-- Let J be a hermitian involution and S(y) = `New.skewOfReal` y the skew-hermitian matrix with
coordinates y, so that `New.cayleyDenom` J y = 1−½J⁻¹S(y). Where its determinant is not 0, the
Cayley chart g is differentiable and its form Jg⁻¹dg (`New.logDerivU`) takes the value XᴴS(v)X on a
direction v, where X = (1−½J⁻¹S(y))⁻¹. -/
theorem logDerivU_cayleyChart (h_det : (cayleyDenom J y).det ≠ 0) :
    DifferentiableAtU (cayleyChart J) y ∧
    ∀ v : Matrix n n ℝ, logDerivU (cayleyChart J) y v =
      (cayleyDenom J y)⁻¹ᴴ * skewOfReal v * (cayleyDenom J y)⁻¹ := by
  -- With `M = (cayleyDenom J y)⁻¹` the chart is `g = 2 M - 1`, so `dg = M J⁻¹ (skewOfReal v) M` by
  -- the chain rule. Then `M = (g + 1) / 2` and `gᴴ J g = J` give `gᴴ J M = Mᴴ J`.
  have hD : HasFDerivAt (cayleyDenom J) _ y :=
    ((skewOfReal.toContinuousLinearMap.hasFDerivAt.const_mul J⁻¹).const_smul (2⁻¹ : ℂ)).const_sub 1
  have hunit : IsUnit (cayleyDenom J y) := by simpa [isUnit_iff_isUnit_det] using h_det
  have hd : HasFDerivAt (fun y ↦ (2 : ℂ) • Ring.inverse (cayleyDenom J y) - 1) _ y :=
    (((hasFDerivAt_ringInverse hunit.unit).comp y hD).const_smul (2 : ℂ)).sub_const 1
  have h_coe (y) : (cayleyChart J y : Matrix n n ℂ) = (2 : ℂ) • (cayleyDenom J y)⁻¹ - 1 := rfl
  simp only [← nonsing_inv_eq_ringInverse, ← h_coe] at hd
  refine ⟨hd.differentiableAt, fun v ↦ ?_⟩
  set M : Matrix n n ℂ := (cayleyDenom J y)⁻¹ with hM_def
  have h_fderiv : fderiv ℝ (fun y ↦ (cayleyChart J y : Matrix n n ℂ)) y v =
      M * (J⁻¹ * skewOfReal v) * M := by
    simp [hd.fderiv, hM_def, nonsing_inv_eq_ringInverse]
  have h_swap : (cayleyChart J y : Matrix n n ℂ)ᴴ * J * M = Mᴴ * J := by
    have hM : M = (2 : ℂ)⁻¹ • ((cayleyChart J y : Matrix n n ℂ) + 1) := by simp [h_coe, hM_def]
    simp [hM, Matrix.mul_add, Matrix.add_mul, mem_U.1, add_comm]
  calc logDerivU (cayleyChart J) y v
      = (cayleyChart J y : Matrix n n ℂ)ᴴ * J * M * (J⁻¹ * skewOfReal v) * M := by
        simp [logDerivU, h_fderiv, Matrix.mul_assoc]
    _ = Mᴴ * skewOfReal v * M := by simp [h_swap, Matrix.mul_assoc, det_ne_zero]

/-- The inverse of the Cayley chart: for g in U(J), the real n×n matrix of coordinates of the
complex matrix 2J(1−2(g+1)⁻¹). -/
def cayleyChartInv (g : U J) : Matrix n n ℝ :=
  skewCoords ((2 : ℂ) • (J * (1 - (2 : ℂ) • ((g : Matrix n n ℂ) + 1)⁻¹)))

/-- The Cayley chart is injective on its domain, the real matrices y with
det (`New.cayleyDenom` J y) ≠ 0. -/
theorem cayleyChart_injOn :
    {y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0}.InjOn (cayleyChart J) := by
  -- `cayleyChartInv` is a left inverse: for `g = 2 D⁻¹ - 1` one has `2 (g + 1)⁻¹ = D`.
  refine LeftInvOn.injOn (f₁' := cayleyChartInv) fun y (hy : (cayleyDenom J y).det ≠ 0) ↦ ?_
  have h_inv : (2 : ℂ) • ((cayleyChart J y : Matrix n n ℂ) + 1)⁻¹ = cayleyDenom J y := by
    rw [val_cayleyChart_coe, ← cayleyDenom]
    simp [inv_smul, hy]
  simp [cayleyChartInv, h_inv, cayleyDenom, smul_smul, det_ne_zero]

theorem differentiableAtU_cayleyChart (h_det : (cayleyDenom J y).det ≠ 0) :
    DifferentiableAtU (cayleyChart J) y :=
  (logDerivU_cayleyChart h_det).1

omit [IsHermitianInvolution J] in
/-- If Φ from a real normed space V into U(J) is differentiable at p and c Φ(p) + 1 is invertible,
then q ↦ `New.cayleyChartInv` (c Φ(q)), the chart coordinates of c Φ, is differentiable at p. -/
theorem differentiableAt_cayleyChartInv_mul {Φ : V → U J} {p : V} (hΦ : DifferentiableAtU Φ p)
    (c : U J) (h_unit : IsUnit ((c : Matrix n n ℂ) * (Φ p : Matrix n n ℂ) + 1)) :
    DifferentiableAt ℝ (fun q : V ↦ cayleyChartInv (c * Φ q)) p := by
  refine skewCoords.toContinuousLinearMap.differentiableAt.comp p ?_
  simp only [Subgroup.coe_mul, Units.val_mul, nonsing_inv_eq_ringInverse]
  -- `Ring.inverse` is differentiable at the unit `c * Φ p + 1`
  fun_prop (disch := assumption)

/-- For any complex matrix x, the matrix e^{it} x + 1 is invertible for almost every real t; here
the scalar e^{it} is taken as the element `New.circleScalar` t of U(J). -/
theorem ae_isUnit_circleScalar_mul_add_one (x : Matrix n n ℂ) :
    ∀ᵐ t : ℝ, IsUnit (((circleScalar t : U J) : Matrix n n ℂ) * x + 1) := by
  -- this fails only if `exp (-t i)` lies in the finite spectrum of `-x`
  have h_count : (circleMap 0 1 ⁻¹' (spectrum ℂ (-x))⁻¹).Countable :=
    (-x).finite_spectrum.inv.countable.preimage_circleMap 0 one_ne_zero
  filter_upwards [h_count.ae_notMem volume] with t ht
  have h_resolvent : IsUnit (algebraMap ℂ (Matrix n n ℂ) (circleMap 0 1 t)⁻¹ - -x) := of_not_not ht
  -- multiplied by `e^{it}` this is `e^{it} x + 1`
  simpa [Algebra.smul_def, circleScalar, circleMap, add_comm, ← map_mul, Matrix.mul_add] using
    (circleScalar t : U J).val.isUnit.mul h_resolvent

/-! ### Invariance -/

end

end

end CompactDualMeasure

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.Defs
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series

This file collects the definitions behind the discrete series of `G = New.USign ε`. A Harish-Chandra
parameter `λ` is stored as the integer vector `l = 2λ`, and the root `e_i - e_j` is positive when
`l j < l i`. The file proves elementary identities for `ρ`, `λ + ρ` and `Λ = λ + ρ - 2ρ_c`, and for
the gap condition. It then sets up Borel matrices, weights and holomorphic functions of weight `u`
for the holomorphic discrete series.

## Main definitions and results

* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: `λ` is regular, each `λ i` lies in
  `(n - 1) / 2 + ℤ`, and entries of `λ` with opposite signs `ε` are far apart, at least by the gap.
* `New.paramAddRho`, `New.HCParam.lowestKType`, `New.HCParam.casimirValue`, `New.weylDimensionPoly`:
  `λ + ρ`, `λ + ρ - 2ρ_c`, `|λ|² - |ρ|²` and the product of the positive roots at `λ` divided by
  `∏_{i < n} i!`.
* `New.weightMinors`, `New.HCParam.flenstedJensen`, `New.HCParam.dsCoeff`: a product of principal
  minors (`New.principalMinor`), Flensted-Jensen's integral of such products over `K`, and the
  function `c_λ` that it defines.
* `New.HCParam.formalDegree`, `New.HCParam.dsKernel`: `deg_λ = (∫ |c_λ|²)⁻¹` for the measure
  `New.haarU`, and `e_λ = deg_λ * conj c_λ`.
* `New.IsPosFirstOrder`, `New.IsKDominant`, `New.HasHolGap`: the indices of sign `1` come first; a
  weight does not increase within a block; a weight jumps up by at least `γ` from the first block to
  the second.
* `New.IsHolOfWeight`: a function on a product of copies of the group extends analytically to the
  products `h * b`, `b` invertible triangular, transforming under `b` by the character of weight
  `u`; an optional second sign vector restricts `h` and `b` to block diagonal matrices.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U(J)` of the diagonal matrix
  `J = New.signMatrix ε` with entries `ε i`.
* `New.principalMinor`: the determinant of the square submatrix on the indices with a given
  property.
* `New.haarU`: a measure on `U(J)` obtained from Lebesgue measure by a Cayley chart; a Haar measure
  for a hermitian involution `J`.

## Relation to the literature

The definitions are part of three known results, each treated in another file:
* Flensted-Jensen's function as the coefficient of the lowest K-type of a discrete series, in
  `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`;
* the lowest K-type and the Casimir value determine a discrete series coefficient, in
  `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`;
* the highest coefficient of a holomorphic discrete series and its reproducing property, in
  `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`.
-/

noncomputable section

/-!
## Harish-Chandra parameters, discrete series coefficients, formal degrees

* `New.maxCompactU`, `New.haarK`: the subgroup `K = G ∩ U(n)` and its Haar measure of mass one.
-/

section DiscreteSeriesDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.Int _root_.Finset.Int _root_.ComplexConjugate _root_.Matrix.Norms.Operator

namespace New

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (l : n → ℤ) (J g : Matrix n n ℂ)

/-! ### The Lie algebra and the exponential map -/

/-- The Lie algebra of `U(J)`: the real vector space of complex matrices `X` with
`Xᴴ * J + J * X = 0`. -/
def unitaryLie : Submodule ℝ (Matrix n n ℂ) where
  carrier := {X : Matrix n n ℂ | Xᴴ * J + J * X = 0}
  add_mem' := by grind [conjTranspose_add, add_mul, mul_add]
  zero_mem' := by simp
  smul_mem' := by simp_all [star_trivial, ← smul_add]

/-- For `X` with `Xᴴ * J + J * X = 0`, the matrix exponential of `X` as an element of the group
`U(J)`. -/
@[simps! coe_val]
def expU {J : Matrix n n ℂ} (X : unitaryLie J) : U J where
  val := X.1.isUnit_exp.unit
  property := by
    -- Exponentiate the relation `J * X = -Xᴴ * J`.
    have h_semiconj : SemiconjBy J X.1 (-X.1ᴴ) :=
      (eq_neg_of_add_eq_zero_right X.2).trans (neg_mul X.1ᴴ J).symm
    -- `using!`: the two sides differ in the topology instance under which `exp` is taken.
    simpa [U, ← exp_conjTranspose] using! h_semiconj.exp_neg_mul_mul_exp_eq_self

/-! ### Parameters and weights -/

/-- The product over all integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, each factor
with `t ≤ 0` divided by `det g`. For invertible `g` almost all factors are `1`. For a dominant
weight `l` it is the coefficient of a highest vector of weight `l`. -/
def weightMinors : ℂ := ∏ᶠ t : ℤ, principalMinor g (fun i ↦ t ≤ l i) / if t ≤ 0 then g.det else 1

/-- The vector with i-th entry #{j : r(i,j), l_j < l_i} − #{j : r(i,j), l_i < l_j}: the sum of
those roots e_i − e_j selected by r that are positive for l, when r is symmetric. -/
def twoRho (r : n → n → Prop) [DecidableRel r] (i : n) : ℤ :=
  (#{j : n | r i j ∧ l j < l i} - #{j : n | r i j ∧ l i < l j} : ℤ)

/-- The integer vector with entries (l_i + 2ρ_i)/2 rounded down, ρ the half sum of roots
positive for l; it is λ+ρ for a parameter l = 2λ. -/
def paramAddRho (i : n) : ℤ := (l i + twoRho l ⊤ i) / 2

/-! ### The compact subgroup -/

/-- The subgroup U(diag ε)∩U(n) of U(diag ε), consisting of the elements that are unitary
matrices. -/
def maxCompactU : Subgroup (U (signMatrix ε)) := (U 1).subgroupOf (U (signMatrix ε))

/-! ### Block diagonal parts, parameters and discrete series coefficients -/

/-- The continuous linear map that keeps the entries `(i, j)` of a matrix with `r i j` and puts `0`
elsewhere. -/
@[simp]
def entryMask (r : n → n → Prop) [DecidableRel r] : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun Z := Matrix.of fun i j ↦ if r i j then Z i j else 0
       map_add' := by aesop
       map_smul' := by aesop } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)

/-- For signs ε, the continuous linear map that keeps the entries (i, j) of a matrix with ε_i=ε_j
and puts zero elsewhere. -/
def blockDiagPart : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := entryMask fun i j ↦ ε i = ε j

/-- Integer vectors indexed by n, attached to the signs ε; they serve as doubled Harish-Chandra
parameters l = 2λ and as integral weights of U(diag ε). -/
abbrev HCParam {n : Type*} (_ : n → ℤˣ) : Type _ := n → ℤ

namespace HCParam

variable {ε : n → ℤˣ} (l : HCParam ε) (g z : Matrix n n ℂ)

/-- The vector `l = 2λ` is a parameter of gap `h`: its entries are distinct and congruent to
`card n - 1` mod 2, and `|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`. -/
class HasGap (h : outParam ℕ) where
  /-- The entries of `l = 2λ` are distinct. -/
  injective : Function.Injective l
  /-- Each entry of `l` has the parity of `card n - 1`, that is, `λ i ∈ (card n - 1) / 2 + ℤ`. -/
  parity (i : n) : Even (l i + Fintype.card n - 1)
  /-- Entries of `λ` with different signs `ε` are at least `h` apart. -/
  gap (i j : n) : ε i ≠ ε j → 2 * h ≤ |l i - l j|

/-- The integer vector `paramAddRho l - 2ρ_c`, where `2ρ_c` is the sum of the compact roots
(`ε i = ε j`) that are positive for `l`. For a parameter `l = 2λ` it is `Λ = λ + ρ - 2ρ_c`, the
highest weight of the lowest K-type. -/
def lowestKType : HCParam ε := fun i ↦ paramAddRho l i - twoRho l (fun i j ↦ ε i = ε j) i

end HCParam

export HCParam (HasGap lowestKType )

namespace Exchange

variable {α β : Type*} [Fintype α] [Fintype β] (a : α → ℤˣ) {b : β → ℤˣ}

/-! ### Counting negative signs -/

/-- The number of indices `i` with sign `a i = -1`. It is additive over `a ⊕ᵥ b`, the sign vector
`Sum.elim a b` on `α ⊕ β` (`New.Exchange.negCount_sumElim`). -/
@[local simp]
def negCount : ℕ := Fintype.card {x // a x = -1}

@[simp]
lemma negCount_sumElim : negCount (a ⊕ᵥ b) = negCount a + negCount b :=
  (card_congr subtypeSum).trans card_sum

lemma negCount_one : negCount (1 : α → ℤˣ) = 0 := by simp

lemma negCount_neg_one : negCount (-1 : α → ℤˣ) = Fintype.card α := by simp

@[simp]
lemma negCount_one_and_neg_one :
    negCount (1 : α → ℤˣ) = 0 ∧ negCount (-1 : α → ℤˣ) = Fintype.card α :=
  ⟨negCount_one, negCount_neg_one⟩

end Exchange

end New

end DiscreteSeriesDefs

/-!
## Arithmetic of ρ, λ + ρ, Λ and the gap condition

Elementary facts about `ρ`, and, for a Harish-Chandra parameter `l = 2λ` with signs `ε i = ±1`
(`New.HCParam.HasGap`: distinct entries `≡ n - 1` mod 2, and `|l i - l j| ≥ 2h` whenever
`ε i ≠ ε j`), about `λ + ρ` and `Λ = New.HCParam.lowestKType l`.
-/

section RhoArithmetic

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h h' : ℕ}

/-- The vector `New.twoRho l r`, whose `i`-th entry counts the `j` related to `i` by `r` with
`l j < l i` minus those with `l i < l j`, changes sign with `l`. -/
theorem twoRho_neg (r : n → n → Prop) [DecidableRel r] (i : n) (l : n → ℤ) :
    twoRho (-l) r i = -twoRho l r i := by
  simp [twoRho]

/-- For injective `l`, the number of indices `j` with `l j < l i`, plus the number of those with
`l i < l j`, plus one for `i` itself, is the number of all indices. -/
theorem card_lt_add_card_gt_add_one {l : n → ℤ} (hl : l.Injective) (i : n) :
    #{j : n | l j < l i} + #{j : n | l i < l j} + 1 = Fintype.card n := by
  classical
  set below : Finset n := {j | l j < l i}
  set above : Finset n := {j | l i < l j}
  have h_disj : Disjoint below above := disjoint_filter.mpr fun j _ h_lt h_gt ↦ lt_asymm h_lt h_gt
  have h_not : i ∉ below ∪ above := by simp [below, above]
  have h_univ : insert i (below ∪ above) = univ := by grind [hl.eq_iff]
  rw [← card_union_of_disjoint h_disj, ← card_insert_of_notMem h_not, h_univ, card_univ]

/-- `2(λ + ρ) = l + 2ρ`, where `2ρ = New.twoRho l ⊤` is the sum of the roots positive for `l`: for a
parameter `l = 2λ` of some gap (distinct entries congruent to `n - 1` mod 2) the division by 2 in
`New.paramAddRho l` is exact. -/
theorem two_mul_paramAddRho (hg : l.HasGap h) (i : n) :
    2 * paramAddRho l i = l i + twoRho l ⊤ i := by
  -- The counts below and above `i` add up to `n - 1`, which has the parity of `l i`.
  have h_even : Even (l i + twoRho l ⊤ i) := by
    simp only [twoRho, Pi.top_apply, Prop.top_eq_true, true_and]
    grind [card_lt_add_card_gt_add_one hg.injective i, hg.parity i]
  rw [paramAddRho, Int.mul_ediv_cancel' h_even.two_dvd]

end New

end RhoArithmetic

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.GramCoordinates
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

/-- The linear isomorphism that sends a pair of matrices to the matrix with the columns of both, in
the places given by `e`. -/
def joinCols (e : n₁ ⊕ n₂ ≃ n) : (Matrix ι n₁ ℂ × Matrix ι n₂ ℂ) ≃ₗ[ℝ] Matrix ι n ℂ where
  toFun p := (fromCols p.1 p.2).submatrix id e.symm
  invFun Y := (Y.submatrix id (e ∘ Sum.inl), Y.submatrix id (e ∘ Sum.inr))
  map_add' := by simp [← ext_iff, e.surjective.forall]
  map_smul' := by simp [← ext_iff, e.surjective.forall]
  left_inv := by simp [Function.LeftInverse, Prod.ext_iff, ← ext_iff]
  right_inv := by simp [Function.RightInverse, Function.LeftInverse, ← ext_iff, e.surjective.forall]

/-- Joining two groups of columns is continuous. -/
@[fun_prop]
theorem continuous_joinCols [Fintype ι] [Fintype n₁] [Fintype n₂] (e : n₁ ⊕ n₂ ≃ n) :
    Continuous (joinCols (ι := ι) e) := (joinCols e).continuous_of_finiteDimensional

/-- A vector as a matrix with one column. -/
def toCol (κ R : Type) [TopologicalSpace R] : (κ → R) ≃ₜ Matrix κ Unit R :=
  .piCongrRight fun _ ↦ (Homeomorph.funUnique Unit R).symm

@[simp]
theorem toCol_apply {κ R : Type} [TopologicalSpace R] (v : κ → R) (i : κ) (u : Unit) :
    toCol κ R v i u = v i := rfl

/-- The matrix whose columns are those of `p.1` and the vector `p.2`, in the places given by `e`. -/
def joinCol (e : n₁ ⊕ Unit ≃ n) (p : Matrix ι n₁ ℂ × (ι → ℂ)) : Matrix ι n ℂ :=
  joinCols e (p.1, toCol ι ℂ p.2)

@[simp]
theorem joinCol_inl (e : n₁ ⊕ Unit ≃ n) (p : Matrix ι n₁ ℂ × (ι → ℂ)) (i : ι) (a : n₁) :
    joinCol e p i (e (.inl a)) = p.1 i a := by simp [joinCol, joinCols]

@[simp]
theorem joinCol_inr (e : n₁ ⊕ Unit ≃ n) (p : Matrix ι n₁ ℂ × (ι → ℂ)) (i : ι) :
    joinCol e p i (e (.inr ())) = p.2 i := by simp [joinCol, joinCols]

@[fun_prop]
theorem continuous_joinCol [Fintype ι] [Fintype n₁] (e : n₁ ⊕ Unit ≃ n) :
    Continuous (joinCol (ι := ι) e) := (continuous_joinCols e).comp (by fun_prop)

section Hermitian

variable [Fintype ι] [DecidableEq n]

/-! ### Measurability and linear changes of variables -/

/-- The product of two measurable families of complex matrices is measurable. -/
@[fun_prop]
theorem _root_.GRHReadable.Measurable.matrix_mul [Fintype n] {X : Type} [MeasurableSpace X] [Fintype n₁]
    {A : X → Matrix ι n₁ ℂ} {B : X → Matrix n₁ n ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun x : X ↦ A x * B x :=
  (continuous_fst.matrix_mul continuous_snd).measurable.comp (hA.prodMk hB)

@[fun_prop]
theorem measurable_matrix_det [Fintype n] : Measurable fun Z : Matrix n n ℂ ↦ Z.det :=
  continuous_id.matrix_det.measurable

@[fun_prop]
theorem measurable_matrix_inv [Fintype n] : Measurable fun Z : Matrix n n ℂ ↦ Z⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  fun_prop

/-! ### Hermitian coordinates -/

/-- The hermitian matrix with real coordinates `t`: it is `-i` times the skew-hermitian matrix
`skewOfReal t`, so its diagonal entries are those of `t`. Lebesgue measure in `t` is the product
of the Lebesgue measures of the entries on and above the diagonal. -/
def hermOfReal (t : Matrix n n ℝ) : Matrix n n ℂ := -I • skewOfReal t

/-- The Gram map: the real coordinates, in the sense of `hermOfReal`, of the Gram matrix
`Yᴴ J Y` of the columns of `Y`, for a hermitian `J` (`hermOfReal_gramCoords`). -/
def gramCoords (J : Matrix ι ι ℂ) (Y : Matrix ι n ℂ) : Matrix n n ℝ :=
  skewCoords (I • (Yᴴ * J * Y))

@[simp]
theorem conjTranspose_hermOfReal (t : Matrix n n ℝ) : (hermOfReal t)ᴴ = hermOfReal t := by
  simp [hermOfReal, conjTranspose_smul]

@[simp]
theorem skewCoords_I_smul_hermOfReal (t : Matrix n n ℝ) : skewCoords (I • hermOfReal t) = t := by
  simp [hermOfReal, smul_smul]

@[fun_prop]
theorem continuous_gramCoords [Fintype n] (J : Matrix ι ι ℂ) :
    Continuous (gramCoords J : Matrix ι n ℂ → Matrix n n ℝ) :=
  skewCoords.continuous_of_finiteDimensional.comp (by fun_prop)

@[fun_prop]
theorem continuous_hermOfReal [Fintype n] : Continuous (hermOfReal : Matrix n n ℝ → Matrix n n ℂ) :=
  skewOfReal.continuous_of_finiteDimensional.const_smul (-I)

/-! ### Blocks -/

end Hermitian

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.BesselGroups
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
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

/-- The rank k of X₀: the number of elements of κ. -/
abbrev Shape.k : ℕ := Fintype.card 𝔰.κ

/-! ### Block triangular groups -/

/-! ### Minors, diagonal scalings, frame matrices and the unitary group -/

/-! ### The Bessel groups, Levi and parahoric subgroups -/

export Shape (besselFrame middleGram)

export Shape.Form (splitGram frameGram )

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {n : Type*} [Fintype n] [DecidableEq n] {e : A}

/-- For an idempotent e of the commutative ring A, the endomorphism g ↦ e·g + (1−e)·1 of GL_n(A). -/
def cutGL (he : IsIdempotentElem e) : GL n A →* GL n A :=
  Units.map
    { toFun g := e • g + (1 - e) • 1
      map_one' := by simp
      map_mul' := by simp [he.eq, mul_add, add_mul, smul_smul, mul_sub, sub_mul] }

/-- Cutting patches two invertible matrices `c` and `d` to the invertible matrix
`e • d + (1 - e) • c`. -/
lemma val_mul_cutGL_inv_mul (he : IsIdempotentElem e) (c d : GL n A) :
    (c * cutGL he (c⁻¹ * d)).val = e • d.val + (1 - e) • c.val := by
  have cut_val (g : GL n A) : (cutGL he g).val = e • g.val + (1 - e) • 1 := rfl
  rw [Units.val_mul, cut_val]
  simp [mul_add, -Matrix.coe_units_inv]

/-- For a self-adjoint idempotent e of A, the endomorphism g ↦ e·g + (1−e)·1 of the unitary group of
the identity form, the g in GL_n(A) with gᴴg = 1. -/
def U.cutAt (he : IsIdempotentElem e) [StarRing A] (hs : star e = e) :
    U (1 : Matrix n n A) →* U (1 : Matrix n n A) :=
  ((cutGL he).comp (U 1).subtype).codRestrict (U 1) <| by
    simp_all [mem_U, cutGL, he.eq, mul_add, add_mul, smul_smul, mul_sub]

end New

/-! ## Smith normal form over valuation pairs -/

section Smith

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.Matrix.GeneralLinearGroup

/-- One elimination step. Let every entry `M i j` be the multiple `w i j * M p p` of the pivot, with
`w i j` in the subring `R`. Subtract `w i p` times row `p` from each row `i`. If the block of the
result away from `p` is diagonalized by invertible matrices over `R`, then so is `M`. -/
lemma New.exists_eq_mul_diagonal_mul_of_pivot_dvd {A n : Type*} [CommRing A] {R : Subring A}
    [Fintype n] [DecidableEq n] {M : Matrix n n A} {p : n} {w : n → n → R}
    (hw : ∀ i j : n, w i j * M p p = M i j) {k l : GL {i : n // i ≠ p} R} {d : {i : n // i ≠ p} → A}
    (h_block : (M - of fun i : n ↦ w i p • M p).toBlock (· ≠ p) (· ≠ p) =
      (map R.subtype k).val * diagonal d * (map R.subtype l).val) :
    ∃ (lower upper : GL n R) (D : n → A),
      M = (map R.subtype lower).val * diagonal D * (map R.subtype upper).val := by
  let e : {i : n // i = p} ⊕ {i : n // i ≠ p} ≃ n := Equiv.sumCompl (· = p)
  let lower : GL n R := .mk'' (reindex e e (fromBlocks 1 0 (of fun i j ↦ w i j) k)) (by simp)
  let upper : GL n R := .mk'' (reindex e e (fromBlocks 1 (of fun i j ↦ w i j) 0 l)) (by simp)
  let D : n → A := Sum.elim (fun _ ↦ M p p) d ∘ e.symm
  have block_entry (i j : {i : n // i ≠ p}) :
      M i j - w i p * M p j = ∑ s : {i : n // i ≠ p}, k i s * d s * l s j := by
    simpa [↓mul_diagonal, mul_apply, R.smul_def] using congrFun₂ h_block i j
  have default_val : ((default : {i : n // i = p}) : n) = p := rfl
  refine ⟨lower, upper, D, (reindex e.symm e.symm).injective ?_⟩
  suffices M.submatrix e e =
      fromBlocks 1 0 ((of fun i j ↦ w i.val j.val).map R.subtype) (map R.subtype k).val *
        diagonal (Sum.elim (fun _ : {i : n // i = p} ↦ M p p) d) *
        fromBlocks 1 ((of fun i j ↦ w i.val j.val).map R.subtype) 0 (map R.subtype l).val by
    -- reindexing along `e` turns `lower`, `diagonal D` and `upper` into these three block matrices
    simp [this, lower, upper, D, ← submatrix_mul_equiv _ _ _ e, fromBlocks_map, submatrix_map,
      Function.comp_assoc]
  rw [← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply]
  -- Block by block: the pivot; its row and column by `hw`; the rest by `block_entry` and
  -- `w i p * M p j = w i p * M p p * w p j`.
  ext (i | i) (j | j)
  · simp [e, Unique.eq_default, default_val]
  · simp [e, mul_comm (M p p), Unique.eq_default i, default_val, hw]
  · simp [e, Unique.eq_default j, default_val, hw]
  · suffices M i j = w i p * M p p * w p j + ∑ s : {i : n // i ≠ p}, k i s * d s * l s j by
      -- `↓`: the product with a diagonal matrix is simplified before `mul_apply` expands it
      simpa [e, ↓mul_diagonal, mul_apply, default_val]
    rw [← block_entry, ← hw p j]
    ring

end Smith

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
-- module Solutions.GRHReadable.Lib.General.NumberTheory.FrobeniusOrbits
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.HasPrimitiveRoot5040 end GRHReadable.New.HasPrimitiveRoot5040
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

open _root_.Nat _root_.NumberField _root_.GRHReadable.New _root_.GRHReadable.New.HasPrimitiveRoot5040 _root_.FiniteField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.selfAdjoint

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : FinPlace E}

/-- Let the CM field `E` contain an integer `β` with `β + β̄ = 1` and `β β̄` even. Then the places
above `2` are split: a finite place `w` fixed by conjugation does not lie above `2`. -/
lemma New.two_notMem_of_star_eq {β : 𝓞 E} (hβ : β + star β = 1) (h_even : 2 ∣ β * star β)
    (hw : star w = w) : 2 ∉ w.asIdeal := by
  -- If `2` lies in `w`, so does `β β̄`, hence both `β` and `β̄`; but their sum is `1`.
  intro h_two
  have h_star (x : 𝓞 E) : star x ∈ w.asIdeal ↔ x ∈ w.asIdeal := by rw [← mem_star_place, hw]
  have h_mem : β ∈ w.asIdeal :=
    (w.isPrime.mem_or_mem (w.asIdeal.mem_of_dvd h_even h_two)).elim id (h_star β).1
  exact w.isPrime.one_notMem (by simpa [hβ] using add_mem h_mem ((h_star β).2 h_mem))

/-- Let the CM field `E` contain an integer `i` with `i² = -1` and `ī = -i`, and an integer `β`
with `β + β̄ = 1` and `β β̄` even. If the finite place `w` is fixed by conjugation, its norm `w.q`,
the number of elements of its residue field, is `r²` with `r ≡ 3` modulo `4`. -/
lemma New.exists_sq_eq_q_of_star_eq {i β : 𝓞 E} (hi_sq : i * i = -1) (hi_star : star i = -i)
    (hβ : β + star β = 1) (h_even : 2 ∣ β * star β) (hw : star w = w) :
    ∃ r : ℕ, r ^ 2 = w.q ∧ r % 4 = 3 := by
  -- Conjugation descends to an involution of the residue field. It moves the image of `i`, because
  -- `w` does not lie over `2`; so `New.card_selfAdjoint` applies.
  let : Field (𝓞 E ⧸ w.asIdeal) := Quotient.field w.asIdeal
  let π : 𝓞 E →+* 𝓞 E ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  let conj : 𝓞 E ⧸ w.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
    quotientMap w.asIdeal (starRingEnd (𝓞 E)) fun x hx ↦ mem_star_place.1 (by rwa [hw])
  let : StarRing (𝓞 E ⧸ w.asIdeal) := starRingOfInvolution conj <|
    Ideal.Quotient.mk_surjective.forall.2 fun x ↦ congrArg π (star_star x)
  have πi_sq : π i * π i = -1 := by simp [← map_mul, hi_sq]
  have two_ne : (2 : 𝓞 E ⧸ w.asIdeal) ≠ 0 := by
    simpa [← map_ofNat π 2, π, eq_zero_iff_mem] using two_notMem_of_star_eq hβ h_even hw
  have star_πi : star (π i) = -π i := (congrArg π hi_star).trans (map_neg π i)
  have star_πi_ne : star (π i) ≠ π i := by grind
  rw [FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]
  exact ⟨Nat.card (selfAdjoint (𝓞 E ⧸ w.asIdeal)), card_selfAdjoint πi_sq star_πi_ne⟩

end

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
  {w : FinPlace E}

/-- If the CM field `E` contains a primitive root of unity of order `5040`, the norm `w.q` of a
finite place `w` fixed by conjugation is `r²` with `r ≡ 3` modulo `4`. -/
lemma New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert (hw : star w = w) :
    ∃ r : ℕ, r ^ 2 = w.q ∧ r % 4 = 3 := by
  obtain ⟨i, ω, hi_sq, hi_star, h_trace, h_norm⟩ :=
    exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  exact exists_sq_eq_q_of_star_eq hi_sq hi_star h_trace h_norm.symm.dvd hw

end InertResidue

/-! ## Frobenius on the roots of polynomials over a finite field -/

/-! ## Sums over `ℤ/N` for `N` prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.HeisenbergModel
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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

section Heisenberg

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate

variable (W : Type*) [AddCommGroup W] [TopologicalSpace W]

/-- A continuous function β on W × W, W an abelian group with a topology, with values of modulus
one, multiplicative in each variable, and β(x,x) = 1. -/
structure New.Heisenberg where
  /-- The bicharacter `β x y`, a complex-valued function on `W × W`. -/
  β : W → W → ℂ
  /-- `β` is multiplicative in its first variable. -/
  add_left (x x' y : W) : β (x + x') y = β x y * β x' y
  /-- `β` is multiplicative in its second variable. -/
  add_right (x y y' : W) : β x (y + y') = β x y * β x y'
  /-- `β` is alternating: it is `1` on the diagonal. -/
  self_eq_one (x : W) : β x x = 1
  /-- The values of `β` have modulus one. -/
  norm_eq_one (x y : W) : ‖β x y‖ = 1
  /-- `β` is jointly continuous on `W × W`. -/
  cont : Continuous fun p : W × W ↦ β p.1 p.2

namespace New.Heisenberg

variable {W} [MeasurableSpace W]
  (H : Heisenberg W) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

/-- A representation of the Heisenberg datum `H`: linear isometries `ρ x`, `x : W`, of a complex
normed space `X`, with `ρ x ∘ ρ y = β x y • ρ (x + y)` and `(x, v) ↦ ρ x v` continuous. -/
structure Rep (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The operator `ρ x` on `X` attached to the vector `x` of `W`. -/
  ρ : W → X →L[ℂ] X
  /-- The Heisenberg relation `ρ x ∘ ρ y = β x y • ρ (x + y)`. -/
  mul (x y : W) (v : X) : ρ x (ρ y v) = β H x y • ρ (x + y) v
  /-- Each `ρ x` is an isometry. -/
  norm_map (x : W) (v : X) : ‖ρ x v‖ = ‖v‖
  /-- The map `(x, v) ↦ ρ x v` is jointly continuous on `W × X`. -/
  cont : Continuous fun p : W × X ↦ ρ p.1 p.2

/-- The function e: W → ℂ is a vacuum for β and μ: continuous, integrable, even, real-valued,
e(0) = 1, and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x). -/
class IsVacuum where
  /-- `e` is continuous. -/
  cont : Continuous e
  /-- `e` is normalized to take the value `1` at the origin. -/
  apply_zero : e 0 = 1
  /-- `e` is even. -/
  apply_neg (x : W) : e (-x) = e x
  /-- `e` is real-valued. -/
  conj_apply (x : W) : conj (e x) = e x
  /-- The key identity: the convolution of `e` with itself at `x - y`, twisted by
  `β z y * β (z + y) x`, is `e y * e x`. -/
  twisted_conv (y x : W) :
      ∫ z : W, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x
  /-- `e` is integrable for `μ`. -/
  integrable : Integrable e μ

/-- The action of G on W preserves β and μ, and a continuous multiplier Δ: G → ℂ has Δ(1) = 1,
Δ(g⁻¹) = conj Δ(g), Δ(g)Δ(h)Δ((gh)⁻¹) ∬ e(hx)e(ghy)β(x,y)e(x+y) = c(g,h). -/
structure MultiplierAction (G : Type*) [Group G] [TopologicalSpace G] [DistribMulAction G W]
    (c : G → G → ℂ := 1) where
  /-- The action of `G` on `W` preserves `β`. -/
  beta_smul (g : G) (x y : W) : β H (g • x) (g • y) = β H x y
  /-- The action of `G` on `W` preserves the measure `μ`. -/
  measurePreserving (g : G) : MeasurePreserving (g • ·) μ μ
  /-- The multiplier `Δ`, a complex-valued function on `G`. -/
  Δ : G → ℂ
  /-- The multiplier is continuous. -/
  continuous_delta : Continuous Δ
  /-- The multiplier is `1` at the identity. -/
  Δ_one : Δ 1 = 1
  /-- The multiplier takes inverses to complex conjugates. -/
  Δ_inv (g : G) : Δ g⁻¹ = conj (Δ g)
  /-- The double integral of `e (h • x) * e ((g * h) • y) * β x y * e (x + y)` times
  `Δ g * Δ h * Δ (g * h)⁻¹` is the prescribed value `c g h` (by default `1`). -/
  cocycle (g h : G) :
      Δ g * Δ h * Δ (g * h)⁻¹ *
        ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * β H x y * e (x + y) ∂μ ∂μ = c g h

end New.Heisenberg

end Heisenberg

/-!
## First properties of cocycles, representations and vacua

* `New.Heisenberg.IsVacuum.integral_norm_sq_eq_one`, `New.Heisenberg.IsVacuum.norm_le_one`: a vacuum
  has `L²` norm one and is bounded by one.
-/

section HeisenbergBasic

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (R : H.Rep X) (x y : W) (w : X) {mW : MeasurableSpace W} {μ : Measure W} {e : W → ℂ}

attribute [fun_prop] cont Rep.cont

@[simp]
lemma beta_ne_zero : H.β x y ≠ 0 := by simp [← norm_pos_iff, norm_eq_one]

@[simp]
lemma beta_zero_left : H.β 0 y = 1 := by simpa using H.add_left 0 0 y

@[simp]
lemma beta_mul_beta : H.β x y * H.β y x = 1 := by
  -- Expand `β (x + y) (x + y) = 1` in both variables.
  have h_diag : H.β (x + y) (x + y) = 1 := H.self_eq_one _
  simpa [H.add_left, H.add_right, H.self_eq_one] using h_diag

@[simp]
lemma beta_zero_right : H.β y 0 = 1 := by simpa using beta_mul_beta 0 y

@[simp]
lemma beta_neg_left : H.β (-x) y = H.β y x := by
  -- Both sides are inverse to `β x y`.
  have h_inv : H.β x y * H.β (-x) y = 1 := by
    rw [← H.add_left, add_neg_cancel, beta_zero_left]
  exact inv_unique h_inv (beta_mul_beta x y)

@[simp]
lemma beta_neg_right : H.β x (-y) = H.β y x := by rw [← beta_neg_left, neg_neg]

@[simp]
lemma conj_beta : starRingEnd ℂ (H.β x y) = H.β y x := by
  rw [← Complex.inv_eq_conj (H.norm_eq_one x y)]
  exact inv_eq_of_mul_eq_one_right (beta_mul_beta x y)

/-- In a Heisenberg representation, `ρ 0` is the identity. -/
@[simp]
lemma Rep.rho_zero_apply : R.ρ 0 w = w := by
  -- `ρ 0` is idempotent by the Heisenberg relation and an isometry, so it is the identity.
  have h_idem : R.ρ 0 (R.ρ 0 w) = R.ρ 0 w := by rw [R.mul, beta_zero_left, one_smul, add_zero]
  rw [← sub_eq_zero, ← norm_eq_zero, ← R.norm_map 0, map_sub, h_idem, sub_self, norm_zero]

/-- A vacuum has `L²` norm one. -/
lemma IsVacuum.integral_norm_sq_eq_one (he : H.IsVacuum μ e) : ∫ x : W, ‖e x‖ ^ 2 ∂μ = 1 := by
  -- Take the convolution identity at `x = y = 0`: `e` is even and real, with `e 0 = 1`.
  have h_conv : ∫ z : W, e z * e z ∂μ = 1 := by
    simpa [he.apply_zero, he.apply_neg] using he.twisted_conv 0 0
  have h_sq (z : W) : e z * e z = (‖e z‖ : ℂ) ^ 2 := by rw [← mul_conj', he.conj_apply]
  rw [← ofReal_inj, ← integral_complex_ofReal]
  simpa [← h_sq] using h_conv

/-- A vacuum is bounded by one in absolute value. -/
lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1 := by
  -- `e x * e x` is the integral of a function of norm `‖e z‖ ^ 2`, whose integral is one.
  have h_integrand (z : W) :
      ‖e z * (H.β z x * (H.β (z + x) x * e (x - (z + x))))‖ = ‖e z‖ ^ 2 := by
    simp [norm_eq_one, he.apply_neg, sq]
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  calc ‖e x‖ ^ 2 = ‖∫ z : W, e z * (H.β z x * (H.β (z + x) x * e (x - (z + x)))) ∂μ‖ := by
        rw [he.twisted_conv, norm_mul, sq]
    _ ≤ ∫ z : W, ‖e z * (H.β z x * (H.β (z + x) x * e (x - (z + x))))‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = 1 := by simpa only [h_integrand] using he.integral_norm_sq_eq_one

end New.Heisenberg

end HeisenbergBasic

/-!
## A Heisenberg representation twisted by a group element

A group `G` acting on `W` and preserving the bicharacter `β` (a part of
`New.Heisenberg.MultiplierAction`) twists any Heisenberg representation: `New.Heisenberg.Rep.moveBy`
is `x ↦ ρ (g • x)`.
-/

namespace New.Heisenberg.Rep

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W]
  {μ : MeasureTheory.Measure W} {e : W → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X)
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (A : H.MultiplierAction μ e G c) (g : G)

/-- The representation `x ↦ R.ρ (g • x)`; it is again a representation of `H` because `g` preserves
`β`. -/
@[simps]
def moveBy : H.Rep X where
  ρ := (R.ρ <| g • ·)
  mul := by simp [A.beta_smul, mul]
  norm_map := by simp [norm_map]
  cont := by fun_prop

@[simp]
lemma moveBy_one : R.moveBy A 1 = R := by simp [moveBy]

end New.Heisenberg.Rep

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

variable {H} in
omit [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] in
include he in
/-- The kernel β(y, x) e(x - y) of the reproducing identity of a vacuum e has norm at most one. -/
lemma IsVacuum.norm_beta_mul_le_one (x y : W) : ‖H.β y x * e (x - y)‖ ≤ 1 := by
  simpa [H.norm_eq_one] using he.norm_le_one (x - y)

variable {H} in
include he in
omit [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] in
/-- Multiplication by the kernel β(y, x) e(x - y) does not increase the absolute value. -/
lemma IsVacuum.norm_mul_beta_mul_le (x y : W) (a : ℂ) : ‖a * (H.β y x * e (x - y))‖ ≤ ‖a‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg a) (norm_beta_mul_le_one x y)

/-- For an integrable f, the function y ↦ f(y) β(y, x) e(x - y) (f times the kernel of the
reproducing identity) is integrable: the kernel is continuous and has norm at most one. -/
lemma IsVacuum.integrable_mul_kernel (x : W) {f : W → ℂ} (hf : Integrable f μ) :
    Integrable (fun y : W ↦ f y * (H.β y x * e (x - y))) μ := by
  -- The kernel `H.β y x * e (x - y)` is continuous and of norm at most one.
  have h_cont : Continuous e := he.cont
  exact hf.mono (by fun_prop) (.of_forall fun y ↦ norm_mul_beta_mul_le x y (f y))

variable [μ.IsAddHaarMeasure]

/-- The complex subspace of integrable functions v on W satisfying the reproducing identity v(x) = ∫
v(y) β(y,x) e(x−y) dμ(y) for every x. -/
def IsVacuum.modelSubmodule : Submodule ℂ (W → ℂ) where
  carrier := {v : W → ℂ | Integrable v μ ∧ ∀ x : W, ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x}
  add_mem' := by simp_all [add_mul, integrable_mul_kernel, integral_add]
  zero_mem' := by simp
  smul_mem' := by simp_all [mul_assoc, Integrable.smul, integral_const_mul]

/-- The space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y), as a type; it carries the
L¹ norm. -/
def IsVacuum.Model : Type _ := ↥he.modelSubmodule

deriving instance AddCommGroup, Module ℂ for (he.Model)

-- An element of the model is read as a function on `W`.
instance instCoeFunModelForallComplex : CoeFun he.Model fun _ ↦ W → ℂ := ⟨val⟩

/-- The complex-linear map sending a function in the reproducing space to its class in L¹(W, μ). -/
def IsVacuum.toL1 : he.Model →ₗ[ℂ] W →₁[μ] ℂ where
  toFun v := v.2.1.toL1
  map_add' := by tauto
  map_smul' := by tauto

instance instNormedAddCommGroupModel : NormedAddCommGroup he.Model :=
  .induced _ _ he.toL1 fun v w h ↦ Subtype.ext <| funext fun x ↦ by
    -- functions that agree almost everywhere have the same reproducing integrals
    rw [← v.prop.2 x, ← w.prop.2 x]
    exact integral_congr_ae (.mul_right (by simp_all [IsVacuum.toL1, coe]))

instance instNormedSpaceComplexModel : NormedSpace ℂ he.Model := .induced ..

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

section

omit [μ.IsAddHaarMeasure]

@[simp]
lemma add_apply : (v + w) x = v x + w x := rfl

@[simp]
lemma smul_apply (c : ℂ) : (c • v) x = c * v x := rfl

@[simp]
lemma zero_apply : (0 : Model H) x = 0 := rfl

@[ext]
lemma ext {v w : Model H} : (∀ x : W, v x = w x) → v = w := Subtype.ext ∘ funext

/-- For a vacuum `e` of `H` and `μ`, the model `Model H` is the space of integrable `v` with
v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). The norm of the model is the L¹ norm ∫ ‖v x‖ dμ. -/
lemma norm_eq_integral_norm : ‖v‖ = ∫ x : W, ‖v x‖ ∂μ :=
  L1.norm_of_fun_eq_integral_norm (And.left v.prop)

lemma Model.integrable : Integrable (⇑v) μ := And.left v.prop

/-- The reproducing identity of an element v of the model: ∫ v(y) β(y, x) e(x - y) dμ(y) = v(x). -/
lemma Model.integral_mul_beta_mul_eq : ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x :=
  And.right v.prop x

end

omit [μ.IsAddHaarMeasure] in
/-- An element of the model is bounded by its L¹ norm. -/
@[local simp]
lemma norm_apply_le : ‖v x‖ ≤ ‖v‖ := by
  -- `v x` is the integral of `v` against a kernel of norm at most one
  calc ‖v x‖ = ‖∫ y : W, v y * (H.β y x * e (x - y)) ∂μ‖ := by rw [v.integral_mul_beta_mul_eq x]
    _ ≤ ∫ y : W, ‖v y‖ ∂μ :=
      norm_integral_le_of_norm_le v.integrable.norm
        (.of_forall fun y ↦ norm_mul_beta_mul_le x y (v y))
    _ = ‖v‖ := (norm_eq_integral_norm v).symm

section

omit [μ.IsAddHaarMeasure]

/-- Let e be a vacuum for β and the measure μ. Every element of `Model H`, the space of
integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y), is a continuous function on `W`. -/
@[fun_prop]
lemma continuous : Continuous v := by
  -- Dominated convergence in the reproducing identity, whose kernel is continuous in `x`.
  have h_cont : Continuous e := he.cont
  have h_repr (x : W) : ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x :=
    v.integral_mul_beta_mul_eq x
  have h_bound (x : W) : ∀ᵐ y ∂μ, ‖v y * (H.β y x * e (x - y))‖ ≤ ‖v y‖ :=
    .of_forall fun y ↦ norm_mul_beta_mul_le x y (v y)
  have h_meas (x : W) : AEStronglyMeasurable (fun y : W ↦ v y * (H.β y x * e (x - y))) μ :=
    (integrable_mul_kernel H x v.integrable).aestronglyMeasurable
  have h_integral : Continuous fun x : W ↦ ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ :=
    continuous_of_dominated h_meas h_bound v.integrable.norm (.of_forall fun y ↦ by fun_prop)
  exact h_integral.congr h_repr

/-! ### The representation, the vacuum vector and the inner product -/

/-- The Heisenberg representation on the model: y acts by the L¹ isometry that sends v to
x ↦ β(y, x) v(x - y), see `New.Heisenberg.IsVacuum.heisenbergOp_apply`. -/
def heisenbergRep : H.Rep he.Model :=
  -- the twisted translation `x ↦ H.β y x * v (x - y)`, an isometry for the `L¹` norm
  let ρ (y : W) : he.Model →ₗᵢ[ℂ] he.Model :=
    { toFun v :=
        ⟨fun x ↦ H.β y x * v.1 (x - y),
          (v.2.1.comp_sub_right y).bdd_mul (c := 1) (by fun_prop) (by simp [norm_eq_one]),
          fun x ↦ by
            -- translate the variable of integration by `y` and use the equation of `v` at `x - y`
            rw [← integral_add_right_eq_self _ y]
            simp [↓← v.2.2 (x - _), ← integral_const_mul, sub_eq_add_neg, add_right, self_eq_one,
              add_left]
            ac_nf⟩
      map_add' v w := ext fun x ↦ mul_add (H.β y x) (v (x - y)) (w (x - y))
      map_smul' c v := ext fun x ↦ mul_left_comm (H.β y x) c (v (x - y))
      norm_map' v := by simp [↓norm_eq_integral_norm, coe, integral_sub_right_eq_self (‖v.1 ·‖),
        norm_eq_one] }
  { ρ y := (ρ y).toContinuousLinearMap
    mul := by
      simp [↓he.ext_iff, ↓smul_apply, ρ, coe, sub_eq_add_neg, add_right, add_left]
      grind
    norm_map y := (ρ y).norm_map
    cont := by
      -- each `ρ y` is an isometry, so continuity in `y` for each fixed `v` suffices
      refine continuous_prod_of_continuous_lipschitzWith' _ _ (fun y ↦ (ρ y).lipschitz) fun v ↦
        continuous_iff_continuousAt.2 fun a ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have h_int (w : he.Model) : Integrable (‖w ·‖) μ := w.2.1.norm
      -- Scheffé's trick: this integrand is dominated by `‖ρ a v x‖` and continuous in `t`; its
      -- integral is `‖v‖ - ‖ρ t v - ρ a v‖`, which is `‖v‖` at `t = a`
      have h_cont : Continuous fun t : W ↦ ∫ x : W, ‖ρ t v x‖ - ‖(ρ t v + -ρ a v) x‖ ∂μ := by
        refine continuous_of_dominated (fun t ↦ ((h_int _).sub (h_int _)).1) ?_ (h_int (-ρ a v))
          (.of_forall ?_)
        · simp [(abs_norm_sub_norm_le ..).trans]
        · simp [↓add_apply, ρ, coe]
          fun_prop
      simpa [norm_map, integral_sub, h_int, ← norm_eq_integral_norm, ← sub_eq_add_neg] using
        (h_cont.tendsto a).const_sub ‖v‖ }

/-- For `x` in `W`, the bounded operator on the reproducing space sending `v` to the function
`z ↦ β x z * v (z - x)`. -/
abbrev heisenbergOp : Model H →L[ℂ] Model H := heisenbergRep.ρ x

/-- The function e itself, viewed as an element of the reproducing space it defines. -/
def vacElem : Model H := ⟨e, he.integrable, by simpa [he.apply_zero] using he.twisted_conv 0⟩

/-- The continuous linear functional on `Model H` that evaluates an element at the point `x`. -/
def valueAt : Model H →L[ℂ] ℂ := mkContinuous (by use! (· x) <;> simp) 1 (by simp [coe])

/-- For σ an isometric ring endomorphism of ℂ and strongly continuous linear contractions K(y):
X → Y, the bounded σ-semilinear map v ↦ (x ↦ ∫ σ(v(y)) K(y)x dμ(y)) on the reproducing
space. -/
def kernelIntegral (σ : ℂ →+* ℂ) [RingHomIsometric σ] (K : W → X →L[ℂ] Y)
    (hK : ∀ x : X, Continuous (K · x)) (hC : ∀ (y : W) (x : X), ‖K y x‖ ≤ ‖x‖) :
    he.Model →SL[σ] X →L[ℂ] Y :=
  -- the integrand `σ (v y) • K y x` is dominated by `‖v y‖ * ‖x‖`
  have h_dom (v : he.Model) (x : X) : Integrable (fun y : W ↦ ‖v y‖ * ‖x‖) μ :=
    v.2.1.norm.mul_const ‖x‖
  have h_int (v : he.Model) (x : X) : Integrable (fun y : W ↦ σ (v y) • K y x) μ :=
    (h_dom v x).mono'
      ((σ.isometry.continuous.comp' (continuous v)).fun_smul (hK x)).aestronglyMeasurable
      (by simp [hC, norm_smul, mul_le_mul])
  mkContinuous₂
    (mk₂'ₛₗ σ (RingHom.id ℂ) (fun v x ↦ ∫ y : W, σ (v y) • K y x ∂μ)
      (by simp [add_smul, h_int, integral_add]) (by simp [← integral_smul, smul_smul])
      (by simp [h_int, integral_add]) (by simp [← integral_smul, mul_comm, smul_smul]))
    1 fun v x ↦ by
      simpa [norm_eq_integral_norm, integral_mul_const] using
        norm_integral_le_of_norm_le (h_dom v x) (by simp [hC, norm_smul, mul_le_mul])

/-- The bounded sesquilinear form on the reproducing space sending (v, w) to ∫ conj(v) w dμ,
conjugate-linear in the first argument. -/
def modelInner : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ :=
  kernelIntegral (starRingEnd ℂ) valueAt continuous norm_apply_le

@[simp]
lemma valueAt_apply : valueAt x v = v x := rfl

@[simp]
lemma vacElem_apply : he.vacElem x = e x := rfl

end

@[simp]
lemma heisenbergOp_apply (y : W) : heisenbergOp y v x = H.β y x * v (x - y) := rfl

attribute [irreducible] heisenbergRep

omit [μ.IsAddHaarMeasure] in
@[local simp]
lemma modelInner_apply : modelInner v w = ∫ x : W, conj (v x) * w x ∂μ := rfl

omit [μ.IsAddHaarMeasure] in
/-- The inner product is Hermitian: conj ⟨v, w⟩ = ⟨w, v⟩. -/
lemma conj_modelInner : conj (modelInner v w) = modelInner w v := by
  simp [← integral_conj, mul_comm]

/-- Reproducing property: for v in the reproducing space of a vacuum e and x in W, the inner
product ⟨ρ(x)vac, v⟩ equals v(x). -/
@[simp]
lemma modelInner_heisenbergOp_vacElem : modelInner (heisenbergOp x vacElem) v = v x := by
  -- The integrand is that of the reproducing identity of `v` at `x`, as `e` is real and even.
  have h_point (y : W) : conj (H.β x y * e (y - x)) * v y = v y * (H.β y x * e (x - y)) := by
    rw [map_mul, conj_beta, he.conj_apply, ← he.apply_neg (y - x), neg_sub]
    ring
  simp only [modelInner_apply, heisenbergOp_apply, vacElem_apply, h_point]
  exact v.integral_mul_beta_mul_eq x

end IsVacuum

/-- The model is complete, hence a Banach space. -/
instance instCompleteSpaceModel : CompleteSpace he.Model := by
  -- An absolutely summable series has a sum in `L¹`, which is represented by the pointwise sum;
  -- that function satisfies the reproducing identity, term by term.
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  have h_ae : ⇑(∑' n : ℕ, IsVacuum.toL1 H (u n)) =ᵐ[μ] fun x : W ↦ ∑' n : ℕ, u n x :=
    (Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hu)).trans
      ((ae_all_iff.mpr fun n ↦ (u n).integrable.coeFn_toL1).mono fun _ ↦ tsum_congr)
  have h_int : Integrable (fun x : W ↦ ∑' n : ℕ, u n x) μ := .congr (by fun_prop) h_ae
  have h_repr (x : W) :
      ∫ y : W, (∑' n : ℕ, u n y) * (H.β y x * e (x - y)) ∂μ = ∑' n : ℕ, u n x := by
    -- Exchange the sum and the integral, then use the reproducing identity of each `u n`.
    have h_int_n (n : ℕ) : Integrable (fun y : W ↦ u n y * (H.β y x * e (x - y))) μ :=
      IsVacuum.integrable_mul_kernel H x (u n).integrable
    have h_norm_le (n : ℕ) : ∫ y : W, ‖u n y * (H.β y x * e (x - y))‖ ∂μ ≤ ‖u n‖ := by
      rw [IsVacuum.norm_eq_integral_norm (u n)]
      exact integral_mono (h_int_n n).norm (u n).integrable.norm
        fun y ↦ IsVacuum.norm_mul_beta_mul_le x y (u n y)
    have h_summable : Summable fun n : ℕ ↦ ∫ y : W, ‖u n y * (H.β y x * e (x - y))‖ ∂μ :=
      Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun y ↦ norm_nonneg _) h_norm_le hu
    calc ∫ y : W, (∑' n : ℕ, u n y) * (H.β y x * e (x - y)) ∂μ
        = ∫ y : W, ∑' n : ℕ, u n y * (H.β y x * e (x - y)) ∂μ := by simp_rw [tsum_mul_right]
      _ = ∑' n : ℕ, ∫ y : W, u n y * (H.β y x * e (x - y)) ∂μ :=
        (integral_tsum_of_summable_integral_norm h_int_n h_summable).symm
      _ = ∑' n : ℕ, u n x := tsum_congr fun n ↦ (u n).integral_mul_beta_mul_eq x
  let v : he.Model := ⟨fun x : W ↦ ∑' n : ℕ, u n x, h_int, h_repr⟩
  have h_tsum_eq : ∑' n : ℕ, IsVacuum.toL1 H (u n) = IsVacuum.toL1 H v :=
    Lp.ext (h_ae.trans h_int.coeFn_toL1.symm)
  have h_sum : HasSum (fun n : ℕ ↦ IsVacuum.toL1 H (u n)) (IsVacuum.toL1 H v) := by
    rw [← h_tsum_eq]
    exact (Summable.of_norm (f := fun n ↦ IsVacuum.toL1 H (u n)) hu).hasSum
  -- The topology of the model is induced from `L¹`.
  exact ⟨v, ((Topology.IsInducing.hasSum_iff ⟨rfl⟩ u v).mp h_sum).tendsto_sum_nat⟩

variable {H} [CompleteSpace X]
  (R : H.Rep X) (T : X →L[ℂ] Y) (x : W) (v w : IsVacuum.Model H) (f : X) [CompleteSpace Y]

/-! ### The integrated action -/

/-- The integrated action of the model on a representation R in a complex Banach space X: the
bounded bilinear map (v, f) ↦ ∫ v(y) • R.ρ y f dμ(y), see `New.Heisenberg.Rep.integrated_apply`. -/
def Rep.integrated : he.Model →L[ℂ] X →L[ℂ] X :=
  he.kernelIntegral (RingHom.id ℂ) R.ρ (by fun_prop) (by simp [norm_map])

omit [μ.IsAddHaarMeasure] [CompleteSpace X] in
lemma Rep.integrated_apply : R.integrated v f = ∫ y : W, v y • R.ρ y f ∂μ := rfl

omit [μ.IsAddHaarMeasure] in
/-- A bounded operator T passes under the integral that defines the integrated action. -/
lemma Rep.map_integrated_eq_integral : T (R.integrated v f) = ∫ y : W, v y • T (R.ρ y f) ∂μ := by
  have h_int : Integrable (fun y : W ↦ v y • R.ρ y f) μ :=
    v.integrable.smul_bdd ‖f‖ (by fun_prop) (.of_forall fun y ↦ (R.norm_map y f).le)
  simp_rw [integrated_apply, ← T.integral_comp_comm h_int, map_smul]

/-- The integrated action turns the operator ρ(x) of the model into the operator R.ρ x. -/
@[simp]
lemma Rep.integrated_heisenbergOp :
    R.integrated (he.heisenbergOp x v) f = R.ρ x (R.integrated v f) := by
  -- After translating the variable of integration by `x`, the integrands agree.
  have h_point (y : W) :
      he.heisenbergOp x v (x + y) • R.ρ (x + y) f = v y • R.ρ x (R.ρ y f) := by
    simp [H.add_right, H.self_eq_one, R.mul, smul_smul, mul_comm (H.β x y)]
  rw [map_integrated_eq_integral, integrated_apply, ← integral_add_left_eq_self _ x]
  exact integral_congr_ae (.of_forall h_point)

omit [μ.IsAddHaarMeasure] in
/-- A bounded operator T from X to Y that intertwines the representations R and R' commutes with
their integrated actions. -/
lemma Rep.map_integrated {R' : H.Rep Y} (hT : ∀ (y : W) (f : X), T (R.ρ y f) = R'.ρ y (T f)) :
    T (R.integrated v f) = R'.integrated v (T f) := by
  simp_rw [map_integrated_eq_integral, hT, integrated_apply]

namespace IsVacuum

/-! ### Bounded maps and invariant forms on the model -/

omit [μ.IsAddHaarMeasure] in
/-- For a representation R on the model itself, the value at x of the integrated action of v on w
is ∫ v(y) (R.ρ y w)(x) dμ(y). -/
lemma integrated_apply_eq_integral (R : H.Rep (Model H)) :
    R.integrated v w x = ∫ y : W, v y * R.ρ y w x ∂μ :=
  R.map_integrated_eq_integral (valueAt x) v w

/-- Integrating the translates ρ(y) vac of the vacuum against v gives back v: the reproducing
identity in operator form. -/
lemma integrated_vacElem : he.heisenbergRep.integrated v vacElem = v := by
  ext x
  rw [integrated_apply_eq_integral]
  show ∫ y : W, v y * heisenbergOp y vacElem x ∂μ = v x
  simp only [heisenbergOp_apply, vacElem_apply]
  exact v.integral_mul_beta_mul_eq x

/-- Superposition: for a bounded linear map T from the reproducing space to a complex Banach space
and any v in the reproducing space, Tv = ∫ v(y) T(ρ(y)vac) dμ(y). -/
lemma map_eq_integral (T : Model H →L[ℂ] Y) :
    T v = ∫ y : W, v y • T (heisenbergOp y vacElem) ∂μ := by
  rw [← Rep.map_integrated_eq_integral, integrated_vacElem]

/-- Two bounded operators from the model to a Banach space that agree on the translates ρ(y) vac
of the vacuum are equal. -/
lemma hom_ext {L L' : Model H →L[ℂ] Y}
    (h : ∀ y : W, L (heisenbergOp y vacElem) = L' (heisenbergOp y vacElem)) : L = L' := by
  ext v
  simp_rw [map_eq_integral v, h]

/-- For v, w in the reproducing space of a vacuum e, with its Heisenberg representation ρ, one
has ∫ v(y) ρ(y)w dμ(y) = w(0)·v.

A special case of the Moyal identity (orthogonality relations for the Heisenberg representation), in
operator form with one vector the vacuum. -/
@[simp]
lemma integrated_eq_smul : he.heisenbergRep.integrated v w = w 0 • v := by
  -- Both sides are bounded linear in `v` and in `w`, so by `hom_ext` it is enough to treat
  -- translates of the vacuum, `v = heisenbergOp y vacElem` and `w = heisenbergOp z vacElem`.
  have h_integrated :
      he.heisenbergRep.integrated = ContinuousLinearMap.smulRightL ℂ (Model H) (Model H)
        (valueAt 0) := by
    refine hom_ext fun y ↦ hom_ext fun z ↦ ext fun x ↦ ?_
    -- The value at `x` is `H.β y x` times the integral in the vacuum identity at `z`, `x - y`.
    simp [integrated_apply_eq_integral, he.apply_neg, he.twisted_conv, field, Rep.mul]
  rw [h_integrated]
  simp

/-- Schur's lemma for the model: a bounded operator that commutes with the Heisenberg operators is a
scalar, namely the value at `0` of the image of the vacuum. -/
lemma eq_smul_one_of_commute (T : Model H →L[ℂ] Model H)
    (hT : ∀ y : W, Commute T (heisenbergOp y)) :
    T = T vacElem 0 • 1 := by
  ext1 v
  calc T v = T (he.heisenbergRep.integrated v vacElem) := by rw [integrated_vacElem]
    _ = he.heisenbergRep.integrated v (T vacElem) :=
      Rep.map_integrated _ T v vacElem fun y f ↦ DFunLike.congr_fun (hT y).eq f
    _ = T vacElem 0 • v := integrated_eq_smul v (T vacElem)

end IsVacuum

end New.Heisenberg

end Model

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.WeilOperators
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.MultiplierAction end GRHReadable.New.Heisenberg.MultiplierAction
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

/-- The Weil operator of `g` for the action `B`: the operator v ↦ Δ(g) ∫ v(y) ρ(g • y) vac dμ(y) on
the model space, where `Δ = B.Δ`, `ρ = heisenbergOp` and `vac = vacElem`. The integral is the
integrated action of `v` on `vac` for the representation `y ↦ ρ (g • y)`
(`New.Heisenberg.Rep.moveBy`). -/
def weilOp : Model H →L[ℂ] Model H := B.Δ g • (heisenbergRep.moveBy B g).integrated.flip vacElem

/-- Write P_g(w) for the operator ∫ w(y) ρ(g • y) dμ(y) on the model space, the integrated action
`(heisenbergRep.moveBy B g).integrated w` of `w`. For vectors `v`, `w`, `x` of the model space,
P_g(P_k(w) v) x = P_{gk}(w) (P_g(v) x). -/
lemma integrated_moveBy_integrated (x v w : Model H) :
    (heisenbergRep.moveBy B g).integrated ((heisenbergRep.moveBy B k).integrated w v) x =
      (heisenbergRep.moveBy B (g * k)).integrated w
        ((heisenbergRep.moveBy B g).integrated v x) := by
  -- `v ↦ (heisenbergRep.moveBy B g).integrated v x` intertwines the twists by `k` and `g * k`, so
  -- it commutes with the integral that defines `integrated w`.
  rw [← flip_apply, map_integrated]
  · rfl
  · simp [mul_smul]

/-- For a bounded functional `T` on the model space, `T` of the integrated action of `w` on `v` for
the representation `y ↦ ρ (g • y)` is ∫ w(g⁻¹ • y) T(ρ(y) v) dμ(y). -/
lemma map_integrated_moveBy (T : Model H →L[ℂ] ℂ) :
    T ((heisenbergRep.moveBy B g).integrated w v) =
      ∫ y : W, w (g⁻¹ • y) * T (heisenbergOp y v) ∂μ := by
  -- Substitute `y ↦ g • y`, which preserves `μ`.
  rw [← (B.measurePreserving g).integral_comp' (f := .smul g)]
  simp [map_integrated_eq_integral]

/-- Let `e` be a vacuum for the Heisenberg datum `H` and Haar measure `μ`, and let `Model H` be the
space of integrable `v` with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). Then the pairing ∫ conj(e) v dμ
(`modelInner`) of the vacuum `vacElem` (the function `e` itself) with any `v` in `Model H` equals
v(0). -/
@[simp]
lemma modelInner_vacElem : he.modelInner vacElem v = v 0 := by
  simp [← modelInner_heisenbergOp_vacElem]

/-- The cocycle relation: the product of the Weil operators of (gh)⁻¹, g and h, in this order, is
the scalar c(g, h). -/
lemma weilOp_inv_mul_weilOp_mul_weilOp : weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h = c g h •
  1 := by
  have h_move (k : G) (y : W) :
      weilOp B k * heisenbergOp y = heisenbergOp (k • y) * weilOp B k := by
    ext1 v
    simp [weilOp]
  -- The product moves `ρ(y)` to `ρ((g * h)⁻¹ • g • h • y) = ρ(y)`, so by Schur's lemma it is a
  -- scalar: the value at `0` of the image of the vacuum.
  have h_commute (y : W) :
      Commute (weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h) (heisenbergOp y) := by
    rw [commute_iff_eq, mul_assoc, h_move, ← mul_assoc, mul_assoc _ (weilOp B g), h_move,
      ← mul_assoc, h_move, ← mul_smul g h, inv_smul_smul]
    simp only [mul_assoc]
  -- Write `P k w` for the operator `∫ w y • ρ (k • y)`. By `integrated_moveBy_integrated` the three
  -- integrals rearrange into the double integral that defines the cocycle `c g h`.
  let P (k : G) : Model H →L[ℂ] Model H →L[ℂ] Model H := (heisenbergRep.moveBy B k).integrated
  have hP_apply (k : G) (w v : Model H) (x : W) :
      P k w v x = ∫ y : W, w (k⁻¹ • y) * heisenbergOp y v x ∂μ :=
    map_integrated_moveBy B k v w (valueAt x)
  have hP_comp (k l : G) (x v w : Model H) : P k (P l w v) x = P (k * l) w (P k v x) :=
    integrated_moveBy_integrated B k l x v w
  have hP_one (w v : Model H) : P 1 w v = v 0 • w := by
    simp only [P, moveBy_one, integrated_eq_smul]
  have h_inner (x : W) : P (g * h)⁻¹ vacElem vacElem (-x) =
      ∫ y : W, e ((g * h) • y) * (H.β x y * e (x + y)) ∂μ := by
    simp only [hP_apply, inv_inv, vacElem_apply, heisenbergOp_apply, beta_neg_right, ← neg_add',
      he.apply_neg]
  have h_value : P h⁻¹ vacElem (P (g * h)⁻¹ vacElem vacElem) 0 =
      ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * H.β x y * e (x + y) ∂μ ∂μ := by
    rw [hP_apply]
    simp only [inv_inv, vacElem_apply, heisenbergOp_apply, beta_zero_right, one_mul, zero_sub,
      h_inner,
      mul_assoc, integral_const_mul]
  have h_scalar : (weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h) vacElem 0 = c g h := by
    calc (weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h) vacElem 0
      _ = B.Δ g * B.Δ h * B.Δ (g * h)⁻¹ *
            P (g * h)⁻¹ (P g (P h vacElem vacElem) vacElem) vacElem 0 := by
        simp only [weilOp, P, mul_def, comp_apply, _root_.smul_apply, flip_apply,
          map_smul, smul_apply]
        ring
      _ = B.Δ g * B.Δ h * B.Δ (g * h)⁻¹ *
            P 1 vacElem (P h⁻¹ vacElem (P (g * h)⁻¹ vacElem vacElem)) 0 := by
        rw [hP_comp g h, hP_comp, hP_comp, inv_mul_cancel, mul_inv_rev, inv_mul_cancel_right]
      _ = c g h := by
        rw [hP_one, smul_apply, vacElem_apply, he.apply_zero, mul_one, h_value, B.cocycle]
  rw [eq_smul_one_of_commute _ h_commute, h_scalar]

omit [μ.IsAddHaarMeasure] in
/-- For a representation R on the model space and a vector v, the operator sending w in the model
space to ∫ w(y) R.ρ(y) v dμ(y) has norm at most ‖v‖. -/
lemma norm_integrated_flip_le (R : H.Rep (Model H)) : ‖R.integrated.flip v‖ ≤ ‖v‖ := by
  -- `integrated` is built by `LinearMap.mkContinuous₂` with the bound `1`; unfold it to use that.
  grw [le_opNorm, opNorm_flip, integrated, kernelIntegral, LinearMap.mkContinuous₂_norm_le]
  · rw [one_mul]
  · exact zero_le_one

lemma weilOp_one : weilOp B 1 = 1 := by
  refine hom_ext fun y ↦ ?_
  simp [weilOp, he.apply_zero, MultiplierAction.Δ_one]

/-- Cocycle relation for the Weil operators ω = `weilOp B` of an action with cocycle c: if
c(g, 1) = 1 for all g, then ω(g)ω(h) = c(g, h)·ω(gh). -/
lemma weilOp_mul (hc_one : ∀ g : G, c g 1 = 1) (h : G) :
    weilOp B g * weilOp B h = c g h • weilOp B (g * h) := by
  -- By `weilOp_inv_mul_weilOp_mul_weilOp` for `(g * h)⁻¹` and `1`, the operator of `g * h` is a
  -- left inverse of that of `(g * h)⁻¹`; multiply `weilOp_inv_mul_weilOp_mul_weilOp` for `g` and
  -- `h` by it.
  have h_inv : weilOp B (g * h) * weilOp B (g * h)⁻¹ = 1 := by
    simpa [weilOp_one, hc_one] using weilOp_inv_mul_weilOp_mul_weilOp B (g * h)⁻¹ 1
  rw [← mul_smul_one, ← weilOp_inv_mul_weilOp_mul_weilOp B g h, ← mul_assoc, ← mul_assoc, h_inv,
    one_mul]

/-- If c(g, 1) = 1, the Weil operator `weilOp B g` preserves the inner product
`New.Heisenberg.IsVacuum.modelInner` (v, w) ↦ ∫ conj(v) w dμ of the model space. -/
@[simp]
lemma modelInner_weilOp (hc_one : c g 1 = 1) :
    modelInner (weilOp B g v) (weilOp B g w) = modelInner v w := by
  -- The operator of `g⁻¹` is both a left inverse and an adjoint of the operator of `g`.
  have h_inv : weilOp B g⁻¹ (weilOp B g v) = v := by
    simpa [weilOp_one, hc_one] using DFunLike.congr_fun (weilOp_inv_mul_weilOp_mul_weilOp B g 1) v
  -- Both sides are `Δ g` times the integral of `w (g⁻¹ • y) * conj (u y)`, as `Δ g⁻¹ = conj (Δ g)`.
  have h_coeff (u : he.Model) (y : W) :
      modelInner u (heisenbergOp y vacElem) = starRingEnd ℂ (u y) := by
    rw [← conj_modelInner, modelInner_heisenbergOp_vacElem]
  have h_adjoint (u : he.Model) :
      modelInner u (weilOp B g w) = starRingEnd ℂ (modelInner w (weilOp B g⁻¹ u)) := by
    calc modelInner u (weilOp B g w)
      _ = B.Δ g * ∫ y : W, w (g⁻¹ • y) * starRingEnd ℂ (u y) ∂μ := by
        simp [weilOp, map_integrated_moveBy _ g, h_coeff]
      _ = starRingEnd ℂ (modelInner w (weilOp B g⁻¹ u)) := by
        simp [weilOp, map_integrated_eq_integral, h_coeff, ← integral_conj, mul_comm,
          MultiplierAction.Δ_inv]
  rw [h_adjoint, h_inv, conj_modelInner]

/-- For an action `B` with cocycle c such that c(g, 1) = 1 for all g, the subgroup of those s in G
with c(g, s) = 1 for every g. -/
def cocycleRadical (h1 : ∀ g : G, c g 1 = 1) : Subgroup G :=
  have h_assoc (g h k : G) := mul_assoc (weilOp B g) (weilOp B h) (weilOp B k)
  -- Apply both products to the vacuum and pair with the unit vector `weilOp B (g * h * k) vacElem`:
  -- by `weilOp_mul` this is the cocycle identity for `c`.
  have h_cocycle (g h k : G) : c g h * c (g * h) k = c h k * c g (h * k) := by
    simpa [weilOp_mul, h1, he.apply_zero, mul_assoc g] using
      congr(modelInner (weilOp B (g * h * k) vacElem) ($(h_assoc g h k) vacElem))
  { carrier := {s : G | ∀ g : G, c g s = 1}
    one_mem' := h1
    mul_mem' {s t} hs ht g := by simpa [hs g, ht _] using (h_cocycle g s t).symm
    inv_mem' {s} hs g := by simpa [hs _, h1] using h_cocycle g s⁻¹ s }

/-! ### The Weil representation -/

/-- The Weil representation of an action `A` with cocycle 1: the homomorphism
g ↦ (v ↦ Δ(g) ∫ v(y) ρ(g • y) vac dμ(y)) from G to the bounded operators on the model space, whose
value at g is `weilOp A g`. -/
def weilRep : G →* Model H →L[ℂ] Model H :=
  MonoidHom.mk ⟨weilOp A, weilOp_one A⟩ (by simp [weilOp_mul])

/-- Let `e` be a vacuum for `H` and `μ`, with model space `Model H` of integrable `v` satisfying
v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). Let `A` be an action of `G` on `W` that preserves β and μ and has
multiplier Δ and cocycle 1. Then each Weil operator `weilRep A g`, v ↦ Δ(g) ∫ v(y) ρ(g • y) e dμ(y),
preserves the pairing `modelInner` (v, w) = ∫ conj(v) w dμ. -/
lemma modelInner_weilRep : modelInner (weilRep A g v) (weilRep A g w) = modelInner v w := by
  simp [weilRep]

attribute [simp] weilOp modelInner_weilRep

/-- Let e be a vacuum for β and μ, and let `A` be a multiplier action of G on W with trivial
cocycle, that is, a continuous action preserving β and μ with multiplier Δ. For a first countable
group `G`, the map (g, v) ↦ `weilRep A g v` on `G × Model H` is continuous, where ω(g)v = Δ(g) ∫
v(y) ρ(g • y) e dμ(y) and `Model H` is the space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y)
dμ(y), with the L¹ norm. -/
@[fun_prop]
lemma continuous_weilRep [FirstCountableTopology G] :
    Continuous ↿(fun (g : G) (v : Model H) ↦ weilRep A g v) := by
  -- `weilRep A g v = Δ g • ∫ v y • heisenbergOp (g • y) vacElem`. The integral is Lipschitz in `v`
  -- with the constant `‖vacElem‖` for every `g`, so it suffices to prove continuity in `g` for
  -- fixed `v`.
  have h_lip (g : G) : LipschitzWith ‖he.vacElem‖₊
    ((heisenbergRep.moveBy A g).integrated.flip vacElem) :=
    lipschitzWith_of_opNorm_le (norm_integrated_flip_le he.vacElem (heisenbergRep.moveBy A g))
  -- Dominated convergence: `heisenbergOp` is isometric, so the integrand has the norm of
  -- `v y • vacElem`.
  have h_cont (v : Model H) :
      Continuous fun g : G ↦ ∫ y : W, v y • he.heisenbergOp (g • y) vacElem ∂μ :=
    continuous_of_dominated (bound := fun y ↦ ‖v y • he.vacElem‖) (by fun_prop)
      (fun g ↦ .of_forall fun y ↦ by simp [norm_smul, Rep.norm_map])
      (v.integrable.smul_const he.vacElem).norm (.of_forall (by fun_prop))
  exact A.continuous_delta.fst'.smul (continuous_prod_of_continuous_lipschitzWith' _ _ h_lip h_cont)

attribute [irreducible] weilRep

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

namespace New.Heisenberg

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Set _root_.GRHReadable.New.Heisenberg.MultiplierAction

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ}
  {W₁ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁]
  {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁]
  [SecondCountableTopology W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ}
  {W₂ : Type*} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure] {e₂ : W₂ → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- An isomorphism φ: W₁ × W₂ → W of topological groups under which the bicharacter of H and the
function e are the products of those of the factors (β₁β₂, e₁e₂). -/
structure OrthogonalSum (H : Heisenberg W) (H₁ : Heisenberg W₁) (H₂ : Heisenberg W₂) (e : W → ℂ)
    [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] where
  /-- The isomorphism of topological groups from `W₁ × W₂` onto `W`. -/
  equiv : W₁ × W₂ ≃ₜ+ W
  /-- Along `equiv`, the cocycle of `H` is the product of the cocycles of `H₁` and `H₂`. -/
  beta_equiv (x y : W₁ × W₂) : β H (equiv x) (equiv y) = β H₁ x.1 y.1 * β H₂ x.2 y.2
  /-- Along `equiv`, the function `e` is the product of the two vacua `e₁` and `e₂`. -/
  vac_equiv (x : W₁ × W₂) : e (equiv x) = e₁ x.1 * e₂ x.2

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂]
  (S : H.OrthogonalSum H₁ H₂ e) [he : H.IsVacuum μ e]
  (v : Model H₁) (w : Model H₂) (x : W) (f : X)

/-! ### Wiener's bound -/

/-! ### Tensor products along a splitting -/

/-- For a representation `R` of `H` on `X` and an orthogonal splitting `S` with `φ = S.equiv`, the
representation x ↦ R.ρ(φ(x, 0)) of `H₁` on `X`. -/
@[local simp]
def Rep.left : H₁.Rep X where
  ρ x := R.ρ (S.equiv (x, 0))
  mul := by simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  norm_map := by simp [norm_map]
  cont := by fun_prop

/-- For a representation `R` of `H` on `X` and an orthogonal splitting `S` with `φ = S.equiv`, the
representation x ↦ R.ρ(φ(0, x)) of `H₂` on `X`. -/
@[local simp]
def Rep.right : H₂.Rep X where
  ρ x := R.ρ (S.equiv (0, x))
  mul := by simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  norm_map := by simp [norm_map]
  cont := by fun_prop

/-- The tensor product of model vectors, a bounded bilinear map
`Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H`. With `φ = S.equiv`, it sends `v`, `w` to the iterated
integral `∫ v(y₁) ρ(φ(y₁, 0)) (∫ w(y₂) ρ(φ(0, y₂)) e dμ₂) dμ₁`, where `ρ` acts on the model space of
`e`. As a function it is `φ(x₁, x₂) ↦ v x₁ * w x₂`, see
`New.Heisenberg.OrthogonalSum.tmul_apply`. -/
noncomputable def OrthogonalSum.tmul : Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H :=
  ((heisenbergRep.left S).integrated.flip ∘L (heisenbergRep.right S).integrated.flip vacElem).flip

/-- Let `S` split `H` along `S.equiv : W₁ × W₂ ≃ W`, with `e` the product of the vacua `e₁` (for
`μ₁`) and `e₂` (for `μ₂`). Then `e` is a vacuum for `H` and the image of `μ₁ × μ₂` under
`S.equiv`. -/
lemma OrthogonalSum.isVacuum [LocallyCompactSpace W₁] [LocallyCompactSpace W₂] :
    H.IsVacuum ((μ₁.prod μ₂).map S.equiv) e := by
  -- Read through `S.equiv`, `e` is the product of the two vacua, and each property holds
  -- factorwise.
  have h₁ : H₁.IsVacuum μ₁ e₁ := inferInstance
  have h₂ : H₂.IsVacuum μ₂ e₂ := inferInstance
  have he_eq : e = (fun x : W₁ × W₂ ↦ e₁ x.1 * e₂ x.2) ∘ S.equiv.symm :=
    funext fun x ↦ by rw [Function.comp_apply, ← S.vac_equiv, S.equiv.apply_symm_apply]
  have h_cont : Continuous e := by
    rw [he_eq]
    exact (h₁.cont.fst'.mul h₂.cont.snd').comp S.equiv.symm.continuous
  exact
    { cont := h_cont
      apply_zero := by simp [he_eq, h₁.apply_zero, h₂.apply_zero]
      apply_neg := by simp [he_eq, h₁.apply_neg, h₂.apply_neg]
      conj_apply := by simp [he_eq, h₁.conj_apply, h₂.conj_apply]
      twisted_conv := S.equiv.surjective.forall₂.mpr fun y x ↦ by
        -- The convolution integral over the product is the product of the two convolutions.
        rw [integral_map (by fun_prop) (by fun_prop), S.vac_equiv, S.vac_equiv, mul_mul_mul_comm,
          ← h₁.twisted_conv, ← h₂.twisted_conv]
        simp [← map_sub, ← map_add, vac_equiv, beta_equiv, ← integral_prod_mul, mul_comm,
          mul_assoc, mul_left_comm]
      integrable := by
        rw [integrable_map_measure (by fun_prop) (by fun_prop)]
        simpa [Function.comp_def, vac_equiv] using h₁.integrable.mul_prod h₂.integrable }

/-- A vacuum fixes the normalisation of the Haar measure, so `S.equiv` carries `μ₁ × μ₂` to `μ`. -/
lemma OrthogonalSum.measurePreserving_equiv [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] : MeasurePreserving S.equiv (μ₁.prod μ₂) μ where
  measurable := by fun_prop
  map_eq :=
    addHaar_eq_of_integral_eq_one he.integral_norm_sq_eq_one S.isVacuum.integral_norm_sq_eq_one

omit [CompleteSpace X] in
lemma OrthogonalSum.integral_eq_integral_prod [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (f : W → X) :
    ∫ x : W, f x ∂μ = ∫ x : W₁ × W₂, f (S.equiv x) ∂μ₁.prod μ₂ := by
  rw [← S.measurePreserving_equiv.map_eq]
  exact S.equiv.isClosedEmbedding.integral_map f

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- Let `S` be an orthogonal sum, that is, an isomorphism φ = `S.equiv` : W₁ × W₂ → W of topological
groups under which β and e are the products β₁β₂ and e₁e₂. Let v and w lie in the model spaces of e₁
and e₂, the integrable functions reproduced by e₁ and e₂. Read through φ, the tensor product
`S.tmul v w` is the function (x₁, x₂) ↦ v x₁ * w x₂, so its value at x is
v((φ⁻¹x).1) · w((φ⁻¹x).2). -/
@[local simp]
lemma OrthogonalSum.tmul_apply : S.tmul v w x = v (S.equiv.symm x).1 * w (S.equiv.symm x).2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  -- The translate of the vacuum by `S.equiv (y₁, y₂)` is the product of the two reproducing
  -- kernels, so the double integral that defines `S.tmul` reproduces `v` at `a` and `w` at `b`.
  have h_kernel (y₁ : W₁) (y₂ : W₂) :
      (heisenbergRep.left S).ρ y₁ ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) =
        H₁.β y₁ a * e₁ (a - y₁) * (H₂.β y₂ b * e₂ (b - y₂)) := by
    simp [mul, beta_equiv, ← map_add, ← map_sub, vac_equiv, mul_mul_mul_comm]
  have h_inner (y₂ : W₂) :
      (heisenbergRep.left S).integrated v ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) =
        v a * (H₂.β y₂ b * e₂ (b - y₂)) := by
    rw [← valueAt_apply, map_integrated_eq_integral, ← v.integral_mul_beta_mul_eq a,
      ← integral_mul_const]
    simp_rw [valueAt_apply, h_kernel, smul_eq_mul, mul_assoc]
  rw [S.equiv.symm_apply_apply]
  calc S.tmul v w (S.equiv (a, b))
    _ = ∫ y₂ : W₂, w y₂ * (heisenbergRep.left S).integrated v
          ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) ∂μ₂ :=
      (heisenbergRep.right S).map_integrated_eq_integral
        (valueAt (S.equiv (a, b)) ∘L (heisenbergRep.left S).integrated v) w vacElem
    _ = v a * ∫ y₂ : W₂, w y₂ * (H₂.β y₂ b * e₂ (b - y₂)) ∂μ₂ := by
      simp_rw [h_inner, ← integral_const_mul, mul_left_comm (v a)]
    _ = v a * w b := by rw [w.integral_mul_beta_mul_eq b]

end New.Heisenberg

/-!
## Transport of the model along a linear or conjugate linear isomorphism

Let `e`, `e'` be vacua (`New.Heisenberg.IsVacuum`) for Heisenberg cocycles on `W`, `W'`, and let
`φ : W' ≃ W` be an isomorphism of topological groups that matches the vacua and matches the cocycles
up to `σ`, the identity or the conjugation of `ℂ`. `New.Heisenberg.IsVacuum.transport` is the
`σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the models `New.Heisenberg.IsVacuum.Model` (integrable
functions reproduced by the vacuum kernel); `New.Heisenberg.IsVacuum.map_integral_and_map_vacuum` is
the change of variables behind it.
-/

section ModelTransport

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex

namespace New.Heisenberg.IsVacuum

variable {W W' : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] [LocallyCompactSpace W]
  [AddCommGroup W'] [TopologicalSpace W'] [MeasurableSpace W'] [IsTopologicalAddGroup W']
  [BorelSpace W']
  {H : Heisenberg W} {μ : Measure W} {e : W → ℂ} {H' : Heisenberg W'} {μ' : Measure W'}
  {e' : W' → ℂ} [IsAddHaarMeasure μ] [IsAddHaarMeasure μ'] [he : IsVacuum H μ e]
  [he' : IsVacuum H' μ' e'] {σ : ℂ →+* ℂ} [RingHomIsometric σ] {φ : W' ≃ₜ+ W}

include he he'

variable (H H') in
/-- Let `e`, `e'` be vacua for the Haar measures `μ`, `μ'`. An isomorphism of topological groups
`φ : W' ≃ W` with `e ∘ φ = e'` carries `μ'` to `μ`. -/
lemma measurePreserving_equiv (hφ : ∀ x : W', e (φ x) = e' x) : MeasurePreserving φ μ' μ := by
  -- Both `μ` and the image of `μ'` are Haar measures, and both give `‖e‖ ^ 2` the integral `1`.
  have h_one : ∫ x : W, ‖e x‖ ^ 2 ∂map φ μ' = 1 := by
    calc ∫ x : W, ‖e x‖ ^ 2 ∂map φ μ'
        = ∫ x : W', ‖e (φ x)‖ ^ 2 ∂μ' := φ.isClosedEmbedding.integral_map _
      _ = ∫ x : W', ‖e' x‖ ^ 2 ∂μ' := by simp_rw [hφ]
      _ = 1 := he'.integral_norm_sq_eq_one
  have h_map : map φ μ' = μ := addHaar_eq_of_integral_eq_one he.integral_norm_sq_eq_one h_one
  exact ⟨by fun_prop, h_map⟩

variable (H H') in
/-- Let `e`, `e'` be vacua for the Haar measures `μ`, `μ'`. Change of variables along an isometric
ring map `σ` of `ℂ` (the identity or the conjugation) and an isomorphism `φ : W' ≃ W` with
`e ∘ φ = e'`: `σ (∫ f dμ) = ∫ σ ∘ f ∘ φ dμ'` for every `f`. -/
lemma map_integral_eq_integral_comp_equiv (hφ : ∀ x : W', e (φ x) = e' x) (f : W → ℂ) :
    σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ' := by
  -- `φ` preserves the measures, and `σ`, the identity or the conjugation, commutes with integrals.
  rw [← (measurePreserving_equiv H H' hφ).integral_comp φ.measurableEmbedding f]
  rcases ringHom_eq_id_or_conj_of_continuous σ.isometry.continuous with rfl | rfl
  · simp
  · simp [integral_conj]

omit he in
variable (H' μ') in
omit [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  [LocallyCompactSpace W] [IsTopologicalAddGroup W'] [BorelSpace W'] [IsAddHaarMeasure μ'] in
/-- For an isometric ring map `σ` of `ℂ` and `φ : W' ≃ W` with `e ∘ φ = e'`, also `σ ∘ e ∘ φ = e'`,
as the vacuum `e'` of `H'` and `μ'` is real-valued. -/
lemma map_vacuum_comp_equiv (hφ : ∀ x : W', e (φ x) = e' x) (x : W') : σ (e (φ x)) = e' x := by
  rcases ringHom_eq_id_or_conj_of_continuous σ.isometry.continuous with rfl | rfl
  · simp [hφ]
  · simp [hφ, he'.conj_apply]

/-- Change of variables along an isometric ring map `σ` of `ℂ` (the identity or the conjugation)
and an isomorphism `φ : W' ≃ W` that matches the vacua and, up to `σ`, the cocycles:
`σ (∫ f dμ) = ∫ σ ∘ f ∘ φ dμ'` for every `f`, and `σ ∘ e ∘ φ = e'`. The two parts are
`map_integral_eq_integral_comp_equiv` and `map_vacuum_comp_equiv`, which do not need `hβ`. -/
lemma map_integral_and_map_vacuum (_hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) :
    (∀ f : W → ℂ, σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ') ∧
      ∀ x : W', σ (e (φ x)) = e' x :=
  ⟨map_integral_eq_integral_comp_equiv H H' hφ, map_vacuum_comp_equiv H' μ' hφ⟩

variable [SecondCountableTopology W']

/-- For a topological isomorphism `φ : W' ≃ W` matching the vacua and, up to `σ`, the
bicharacters, the continuous `σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the reproducing spaces. -/
noncomputable def transport (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) : Model H →SL[σ] Model H' :=
  have h_pres : MeasurePreserving φ μ' μ := measurePreserving_equiv H H' hφ
  let σL : ℂ →SL[σ] ℂ := σ.toSemilinearMap.mkContinuous 1 (by simp)
  LinearMap.mkContinuous
    { toFun v :=
        ⟨fun x ↦ σL ((v.1 ∘ φ) x), σL.integrable_comp (h_pres.integrable_comp_of_integrable v.2.1),
          -- Apply `σ` to the reproducing formula of `v` at `φ x` and substitute `φ`.
          fun x ↦ by
            simpa [σL, map_integral_and_map_vacuum hβ hφ, ← map_sub, hβ] using
              congrArg σ (v.2.2 (φ x))⟩
      map_add' := by aesop
      map_smul' := by aesop }
    1 fun v ↦ by
      -- `σ` is isometric and `φ` preserves the measure, so the `L¹` norm is kept.
      refine le_of_eq ?_
      rw [norm_eq_integral_norm, norm_eq_integral_norm, one_mul,
        ← h_pres.integral_comp φ.measurableEmbedding]
      exact integral_congr_ae (.of_forall fun _ ↦ RingHomIsometric.norm_map)

@[simp]
lemma transport_apply (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) (v : Model H) (x : W') :
    transport hβ hφ v x = σ (v (φ x)) := rfl

end New.Heisenberg.IsVacuum

end ModelTransport

end
end GRHReadable
end


