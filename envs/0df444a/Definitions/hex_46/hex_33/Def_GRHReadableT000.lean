-- Prove2me | Definitions.hex_46.hex_33.Def_GRHReadableT000
-- name    : GRHReadableT000
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:13:37.764741+00:00
-- url     : https://prove2.me/theorems/46336ab1-0781-53a4-97f0-8c14804f7ae4
-- title:
--   Definitions bundle GRHReadableT000 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 402 declarations of that development: 115 definitions, 11 inductive types or structures, 63 instances, 212 theorems and 1 other declaration. The definitions and types are `GRHReadable.New.B2`, `GRHReadable.New.DiscreteModule`, `GRHReadable.New.DiscreteModule.Hom`, `GRHReadable.New.DiscreteModule.funModule`, `GRHReadable.New.DiscreteModule.sum`, `GRHReadable.New.FinPlace`, `GRHReadable.New.FinPlace.IsSplit`, `GRHReadable.New.FinPlace.comap`, `GRHReadable.New.FinPlace.q`, `GRHReadable.New.G`, `GRHReadable.New.G.adeleMatrix`, `GRHReadable.New.G.toUnitary`, `GRHReadable.New.GInf`, `GRHReadable.New.Gf`, `GRHReadable.New.Gf.atPlace`, `GRHReadable.New.Gp`, `GRHReadable.New.H2`, `GRHReadable.New.HasLevel`, `GRHReadable.New.LocField`, `GRHReadable.New.LocInt`, `GRHReadable.New.OC`, `GRHReadable.New.PadicField`, `GRHReadable.New.Period.Ainf`, `GRHReadable.New.Period.CFlat`, `GRHReadable.New.Period.FrobGal`, `GRHReadable.New.Period.OFlat`, `GRHReadable.New.Period.WittCFlat`, `GRHReadable.New.Period.epsPow`, `GRHReadable.New.Period.epsRoot`, `GRHReadable.New.Period.epsTilt`, `GRHReadable.New.Period.frobEnd`, `GRHReadable.New.Period.mu`, `GRHReadable.New.Period.tau`, `GRHReadable.New.Period.theta`, `GRHReadable.New.Period.xi`, `GRHReadable.New.PlaceEmbedding`, `GRHReadable.New.QZ`, `GRHReadable.New.QZ.carry`, `GRHReadable.New.QZ.fracRep`, `GRHReadable.New.QZ.mk` and 86 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.Adelic.QuotientMeasure.Basic`, `Lib.Adelic.Unitary.Defs`, `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.Places.GaloisDefs`, `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.Cohomology.Hodge.Site`, `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.FiniteFourier`, `Lib.General.Geometry.EtaleCharts`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.PadicHodge.PeriodRings.Ainf`, `Lib.PadicHodge.PeriodRings.AxTheorem`, `Lib.PortCompat`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT005`, `GRHReadableT006`, `GRHReadableT007`, `GRHReadableT009`, `GRHReadableT010`, `GRHReadableT011`, `GRHReadableT012` and `GRHReadableT194`; the statement `GRHReadable.New.DiscreteModule.exists_open_sylow`; the proof of `GRHReadable.New.DiscreteModule.exists_open_sylow`.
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

open _root_.AddSubgroup in
alias AddSubgroup.tendsto_coe_cofinite_of_isDiscrete := AddSubgroup.tendsto_coe_cofinite_of_discrete
open _root_.AddMonoidHom in
alias AddMonoidHom.tendsto_coe_cofinite_of_isDiscrete :=
  AddMonoidHom.tendsto_coe_cofinite_of_discrete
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

/-- A choice, for each infinite place w of E, of a complex embedding Φ w of E that induces w. -/
class PlaceEmbedding where
  /-- For each infinite place w, a complex embedding of E. -/
  Φ : InfinitePlace E → E →+* ℂ
  /-- The embedding Φ w induces the place w. -/
  mk_Φ (w : InfinitePlace E) : InfinitePlace.mk (Φ w) = w

export PlaceEmbedding (Φ mk_Φ)

attribute [simp] mk_Φ

variable [NumberField E]

/-- A number field is integral over `ℚ`. The instance `Star E` on a CM field needs this fact, and
instance search is too slow to find it. -/
instance isIntegral_rat : Algebra.IsIntegral ℚ E := .of_finite ℚ E

/-- The set of finite places of E, that is, nonzero prime ideals of its ring of integers. -/
abbrev FinPlace : Type _ := HeightOneSpectrum (𝓞 E)

/-- The ring of finite adeles of the number field E. -/
abbrev 𝔸f : Type _ := FiniteAdeleRing (𝓞 E) E

/-- The product of one copy of ℂ for each infinite place of E with the finite adeles of E. It is the
adele ring of E when E is totally complex. -/
abbrev 𝔸 : Type _ := (InfinitePlace E → ℂ) × 𝔸f E

variable {E} (w : FinPlace E)

/-- The diagonal embedding of E in its adeles, given at the infinite places by the embeddings chosen
in `New.PlaceEmbedding`. -/
@[simps! apply_fst apply_snd]
def toAdele [PlaceEmbedding E] : E →+* 𝔸 E := RingHom.prod (RingHom.pi Φ) (algebraMap E (𝔸f E))

-- An element of `E` is read as an adele and as a finite adele, by the diagonal embeddings.
instance instCoe𝔸OfPlaceEmbedding [PlaceEmbedding E] : Coe E (𝔸 E) := ⟨toAdele⟩

instance instCoe𝔸f : Coe E (𝔸f E) := ⟨algebraMap E (𝔸f E)⟩

/-- The completion E_w of E at the finite place w. -/
abbrev LocField : Type _ := w.adicCompletion E

/-- The ring of integers of the completion E_w of E at the finite place w. -/
abbrev LocInt : ValuationSubring (adicCompletion E w) := w.adicCompletionIntegers E

instance instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt : CommSemiring (LocInt w) := CommRing.toCommSemiring

-- The local ring structure, for the semiring structure that comes from the commutative ring one.
instance instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt : @IsLocalRing (LocInt w) CommRing.toCommSemiring.toSemiring := inferInstance

/-- The residue field of the completion E_w of E at the finite place w. -/
@[instance_reducible]
def ResField : Type _ := IsLocalRing.ResidueField (LocInt w)
  deriving Field, Algebra (𝓞 E)

/-- The absolute norm of the prime ideal w, that is, the order of its residue field. -/
abbrev FinPlace.q : ℕ := w.asIdeal.absNorm

@[simp] lemma FinPlace.one_lt_q : 1 < w.q := one_lt_absNorm w

lemma FinPlace.q_sub_one_pos : 0 < w.q - 1 := Nat.sub_pos_of_lt w.one_lt_q

lemma FinPlace.one_le_q : 1 ≤ w.q := w.one_lt_q.le

lemma FinPlace.q_pos : 0 < w.q := zero_lt_one.trans w.one_lt_q

lemma FinPlace.q_ne_zero : w.q ≠ 0 := w.q_pos.ne'

/-- The four consequences of `1 < w.q` for the order `w.q` of the residue field at `w`, collected
for `simp`. -/
@[simp] lemma FinPlace.q_bounds : 0 < w.q - 1 ∧ w.q ≠ 0 ∧ 1 ≤ w.q ∧ 0 < w.q :=
  ⟨w.q_sub_one_pos, w.q_ne_zero, w.one_le_q, w.q_pos⟩

/-- A chosen uniformiser of the completion of E at the finite place w. -/
def uniformizer : (adicCompletion E w)ˣ :=
  -- an element of valuation `exp (-1)`, which is not zero
  Units.mk0 (w.valuedAdicCompletion_surjective E (exp (-1))).choose (by grind [exp_pos])

/-- The chosen uniformiser at w has valuation exp (-1), the largest value less than 1. -/
@[simp] lemma v_uniformizer : v (uniformizer w).val = exp (-1) := by
  simpa [uniformizer] using (w.valuedAdicCompletion_surjective E (exp (-1))).choose_spec

/-- The ring homomorphism sending a finite adele to its component in E_w. -/
def evalAt : 𝔸f E →+* LocField w := evalRingHom (fun v ↦ LocField v) w

@[simp] lemma evalAt_apply (x : 𝔸f E) : evalAt w x = x w := rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- The map sending a in E_w to the finite adele with component a at w and 0 elsewhere, a ring
homomorphism that does not preserve 1. -/
def singleAdele : LocField w →ₙ+* 𝔸f E where
  toFun := RestrictedProduct.single LocInt w
  map_mul' x y := Subtype.ext (Pi.single_mul w x y)
  map_zero' := single_zero LocInt w
  map_add' := single_add LocInt w

@[simp] lemma singleAdele_same (x : LocField w) : singleAdele w x w = x := dif_pos rfl

@[simp]
lemma singleAdele_of_ne {v w : FinPlace E} (hv : v ≠ w) (x : LocField w) : singleAdele w x v = 0 :=
  dif_neg hv

variable (E) in
/-- The subring Ô of finite adeles of E that are integral at every finite place. -/
def Ô : Subring (𝔸f E) := ⨅ w : FinPlace E, (LocInt w).toSubring.comap (evalAt w)

/-- A finite adele x is integral if and only if each of its components has valuation at most 1. -/
lemma mem_Ô {x : 𝔸f E} : x ∈ Ô E ↔ ∀ w : HeightOneSpectrum (𝓞 E), v (x w) ≤ 1 := Subring.mem_iInf

/-- Reduction modulo w: the ring homomorphism from the integral finite adeles to the residue
field at w. -/
def reduceAt : Ô E →+* ResField w :=
  (residue (LocInt w)).comp
    (((evalAt w).domRestrict (Ô E)).codRestrict (LocInt w) fun x ↦ mem_Ô.1 x.2 w)

instance instMeasurableSpaceLocField : MeasurableSpace (LocField w) := borel _

instance instBorelSpaceLocField : BorelSpace (LocField w) := ⟨rfl⟩

instance instMeasurableSpace𝔸f : MeasurableSpace (𝔸f E) := borel _

instance instBorelSpace𝔸f : BorelSpace (𝔸f E) := ⟨rfl⟩

/-- The structure of ring with involution on a commutative ring R given by a ring endomorphism
whose square is the identity. -/
abbrev starRingOfInvolution {R : Type*} [CommRing R] (star : R →+* R)
    (star_involutive : Function.Involutive star) : StarRing R where
  star := star
  star_involutive := star_involutive
  star_mul := by grind
  star_add := by grind

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
  {w : FinPlace K} (x : 𝓞 K)

/-! ### Valuations on the completions -/

/-- The valuation v of the completion at w extends the w-adic valuation of K. -/
@[local simp]
lemma v_algebraMap_eq_valuation {w : FinPlace K} (x : K) :
    v (algebraMap K (LocField w) x) = w.valuation K x :=
  valued_coe ..

lemma mem_LocInt {w : FinPlace K} {x : adicCompletion K w} : x ∈ LocInt w ↔ v x ≤ 1 := .rfl

/-- On the ring of integers of K, the valuation of the completion at w is the w-adic valuation. -/
lemma v_algebraMap_eq_intValuation : v (algebraMap K (LocField w) x) = w.intValuation x := by
  simp [valuation_of_algebraMap]

@[local fun_prop] lemma continuous_v {w : FinPlace K} : Continuous (v : LocField w → ℤᵐ⁰) :=
  continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective K)

/-! ### Functoriality in the number field -/

/-- For f: K → L and a finite place w of L, the finite place of K below w: the preimage under f
of the prime ideal w. -/
def FinPlace.comap (w : FinPlace L) : FinPlace K :=
  let := f.toAlgebra
  w.under (𝓞 K)

/-- Let `e` be a map with dense range in a space `X`. Two maps `f`, `g` from `X` to a Hausdorff
space that are continuous (hypotheses `hf_cont`, `hg_cont`) and agree at every point `e i`
(hypothesis `h_agree`) agree at every point `x`. This is the pointwise form of
`DenseRange.equalizer`; by default continuity is proved by `fun_prop`. -/
lemma _root_.GRHReadable.DenseRange.eq {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {e : ι → X} (he : DenseRange e) {f g : X → Y} (h_agree : ∀ i : ι, f (e i) = g (e i))
    (hf_cont : Continuous f := by fun_prop) (hg_cont : Continuous g := by fun_prop) (x : X) :
    f x = g x :=
  he.induction_on x (isClosed_eq hf_cont hg_cont) h_agree

variable {u : FinPlace K} {w : FinPlace L}

/-- For a finite place w of L above the finite place u of K, the continuous extension of
`f : K → L` to a homomorphism of the completions at u and at w. -/
def locMap (h : w.comap f = u) : adicCompletion K u →+* adicCompletion L w :=
  let := f.toAlgebra
  have : w.1.LiesOver u.1 := .mk (congrArg HeightOneSpectrum.asIdeal h).symm
  -- `f` is uniformly continuous for the valuations at `u` and `w`, so it extends to the completions
  (equiv L w).symm.toRingHom.comp
    ((mapRingHom _ (uniformContinuous_algebraMap_liesOver K L u w).continuous).comp
      (equiv K u).toRingHom)

@[fun_prop] lemma continuous_locMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    Continuous (locMap f hw) :=
  continuous_induced_rng.mpr (continuous_map.comp (by fun_prop))

/-- For a finite place `w` of `L` above the place `u` of `K`, the map of completions `locMap f hw`
extends the field homomorphism `f : K →+* L`. -/
@[simp] lemma locMap_algebraMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) (x : K) :
    locMap f hw (algebraMap K (adicCompletion K u) x) =
      algebraMap L (adicCompletion L w) (f x) := by
  let : Algebra K L := f.toAlgebra
  have : w.asIdeal.LiesOver u.asIdeal := .mk (congrArg HeightOneSpectrum.asIdeal hw).symm
  let φ : WithVal (u.valuation K) →+* WithVal (w.valuation L) := algebraMap _ _
  have hφ : Continuous φ := (uniformContinuous_algebraMap_liesOver K L u w).continuous
  let x' : WithVal (u.valuation K) := algebraMap K _ x
  -- Through `equiv`, the map `locMap f hw` is the extension of `φ` to the uniform completions.
  change (equiv L w).symm (mapRingHom φ hφ x') = (equiv L w).symm (φ x')
  rw [mapRingHom_coe]

attribute [irreducible] locMap

/-- Let `f : K →+* L` be an embedding of number fields and `w` a finite place of `L` above the place
`u` of `K`. Along the induced map `locMap f hw` of completions, the valuation `v` is raised to some
nonzero power `e`. -/
lemma exists_v_locMap_eq_pow {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ x : adicCompletion K u, v (locMap f hw x) = v x ^ e := by
  let : Algebra K L := f.toAlgebra
  have : w.asIdeal.LiesOver u.asIdeal := .mk (congrArg HeightOneSpectrum.asIdeal hw).symm
  -- Take for `e` the ramification index of `w` over `u`. Both sides are continuous in `x`, so it
  -- suffices to treat elements of `K`, which is dense in its completion.
  refine ⟨w.asIdeal.ramificationIdx (𝓞 K), (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne',
    (denseRange_algebraMap K u).eq fun x : K ↦ ?_⟩
  rw [locMap_algebraMap, v_algebraMap_eq_valuation, v_algebraMap_eq_valuation,
    ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ u.ne_bot]
  exact (valuation_liesOver L u w x).symm

/-- The map of completions induced by a field homomorphism preserves and reflects integrality. -/
@[simp] lemma v_locMap_le_one_iff {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    {x : adicCompletion K u} : v (locMap f hw x) ≤ 1 ↔ v x ≤ 1 := by
  obtain ⟨e, he, h_pow⟩ := exists_v_locMap_eq_pow f hw
  rw [h_pow x, pow_le_one_iff he]

/-- If some value `log v (locMap f hw z)` is `±1`, then the map of completions `locMap f hw` induced
by f: K → L at a place w above u preserves the valuation. -/
lemma v_locMap_eq_of_isUnit_log {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    (h_unit : ∃ z : adicCompletion K u, IsUnit (v (locMap f hw z)).log) (x : adicCompletion K u) :
    v (locMap f hw x) = v x := by
  -- the valuation is raised to a power `e` that divides a unit of `ℤ`, so `e = 1`
  obtain ⟨e, -, h_pow⟩ := exists_v_locMap_eq_pow f hw
  obtain ⟨z, hz⟩ := h_unit
  have h_mul : IsUnit (e * (v z).log) := by simpa [h_pow] using hz
  obtain rfl : e = 1 := by simpa [Int.ofNat_isUnit] using isUnit_of_mul_isUnit_left h_mul
  rw [h_pow, pow_one]

/-- For a surjective field homomorphism f, the map of completions preserves the valuation. -/
lemma v_locMap_eq_of_surjective {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    (hf : Function.Surjective f) : ∀ x : adicCompletion K u, v (locMap f hw x) = v x := by
  -- as `f` is onto, `v ∘ locMap f hw` takes the value `exp 1`, whose logarithm is a unit of `ℤ`
  obtain ⟨a, ha⟩ : ∃ a : K, w.valuation L (f a) = exp 1 := (w.valuation_surjective L).comp hf _
  exact v_locMap_eq_of_isUnit_log f hw ⟨algebraMap K (adicCompletion K u) a, by simp [ha]⟩

omit [NumberField K] in
/-- The map taking a place of L to the place of K below it along f: K → L tends to the cofinite
filter along the cofinite filter, as its fibres are finite. -/
lemma tendsto_place_comap_cofinite : Tendsto (FinPlace.comap f) cofinite cofinite := by
  -- the places above `u` divide the nonzero ideal generated by `u`, so they are finitely many
  let : Algebra K L := f.toAlgebra
  refine .cofinite_of_finite_preimage_singleton fun u ↦
    (finite_factors (map_ne_bot_of_ne_bot (S := 𝓞 L) u.ne_bot)).subset ?_
  rintro w rfl
  change w.asIdeal ∣ (w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 K) (𝓞 L))
  exact dvd_iff_le.2 map_comap_le

/-- For an embedding f: K → L of number fields, the induced ring homomorphism from the finite
adeles of K to those of L; it gives base change and the Galois action. -/
def adeleMap : 𝔸f K →+* 𝔸f L :=
  mapAlongRingHom LocField LocField (FinPlace.comap f) (tendsto_place_comap_cofinite f)
    (fun _ ↦ locMap f rfl) (by simp [MapsTo, mem_LocInt])

variable (K L) in
/-- For an extension of number fields L over K, the inclusion of the finite adeles of K in those
of L. -/
abbrev finAdeleIncl [Algebra K L] : 𝔸f K →+* 𝔸f L := adeleMap (algebraMap K L)

/-- The component at w of the image of a finite adele x is the image of the component of x at the
place u below w. -/
lemma adeleMap_apply {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) (x : 𝔸f K) :
    adeleMap f x w = locMap f hw (x u) := by
  subst hw
  rfl

@[fun_prop] lemma continuous_adeleMap : Continuous (adeleMap f) :=
  mapAlong_continuous LocField LocField (FinPlace.comap f) (tendsto_place_comap_cofinite f) _
    (by simp [MapsTo, mem_LocInt]) fun _ ↦ continuous_locMap f rfl

/-- The homomorphism of finite adeles induced by f extends f. -/
@[simp] lemma adeleMap_algebraMap (x : K) : adeleMap f x = f x := by
  ext1 w
  exact (adeleMap_apply f rfl _).trans (locMap_algebraMap f rfl x)

/-! ### CM fields: complex conjugation and roots of unity -/

variable [IsCMField E]

instance instStarRingRingOfIntegers_solutions : StarRing (𝓞 E) := starRingOfInvolution (ringOfIntegersComplexConj E) (by aesop_cat)

@[simp, norm_cast] lemma coe_star_ringOfIntegers (x : 𝓞 E) : star x = star x.val := rfl

/-- A complex embedding φ of a CM field E commutes with complex conjugation: φ (x̄) is the complex
conjugate of φ x. -/
@[simp] lemma map_star_complex (φ : E →+* ℂ) (x : E) : φ (star x) = star (φ x) :=
  complexEmbedding_complexConj ..

instance instInvolutiveStarFinPlace : InvolutiveStar (FinPlace E) where
  star := comap (starRingEnd (𝓞 E)) star_involutive.surjective
  star_involutive w := by aesop

/-- The finite place w of the CM field E is split over the maximal real subfield: it differs
from its complex conjugate. -/
abbrev FinPlace.IsSplit (w : FinPlace E) : Prop := star w ≠ w

@[simp]
lemma mem_star_place {w : FinPlace E} {x : 𝓞 E} : x ∈ (star w).asIdeal ↔ star x ∈ w.asIdeal := .rfl

variable {u w : FinPlace E} (h : star u = w)

/-- For finite places u, w with ū = w, the homomorphism E_u → E_w of completions induced by
complex conjugation. -/
def conjLoc : adicCompletion E u →+* adicCompletion E w :=
  locMap (starRingEnd E) (star_eq_iff_star_eq.mp h)

@[simp] lemma v_conjLoc {u w : FinPlace E} (h : star u = w) (x : adicCompletion E u) :
    v (conjLoc h x) = v x :=
  v_locMap_eq_of_surjective _ _ starRingAut.surjective x

/-- The valuation of x̄ at the conjugate place w̄ equals the valuation of x at w. -/
@[simp] lemma valuation_star (w : FinPlace E) (x : E) :
    (star w).valuation E (star x) = w.valuation E x := by
  have h_map : conjLoc (rfl : star w = star w) (algebraMap E (LocField w) x) =
      algebraMap E (LocField (star w)) (star x) := locMap_algebraMap (starRingEnd E) _ x
  rw [← v_algebraMap_eq_valuation (star x), ← h_map, v_conjLoc, v_algebraMap_eq_valuation]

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

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.WithZero _root_.WithZeroTopology _root_.IsTopologicalAddGroup _root_.Valued _root_.Valued.integer _root_.RestrictedProduct _root_.Nat _root_.Set _root_.NumberField.Set _root_.Fact _root_.IsRightUniformAddGroup _root_.IsIntegralClosure _root_.IsLocalRing

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E)

/-- Two elements of the valuation ring of v have the same residue exactly when the valuation of
their difference is less than 1. -/
lemma residue_eq_iff_valuation_sub_lt_one {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation F Γ} {a b : v.valuationSubring} :
    residue v.valuationSubring a = residue v.valuationSubring b ↔ v (a - b) < 1 :=
  Ideal.Quotient.eq.trans v.mem_maximalIdeal_iff

/-! ### The completions at finite places -/

/-- An algebraic integer x maps to 0 in the residue field at w exactly when x lies in w. -/
@[simp] lemma algebraMap_ResField_eq_zero {w : FinPlace E} {x : 𝓞 E} :
    algebraMap (𝓞 E) (ResField w) x = 0 ↔ x ∈ w.asIdeal :=
  residue_eq_iff_valuation_sub_lt_one.trans (by simp [valuation_lt_one_iff_mem])

lemma isOpen_v_lt (γ : WithZero (Multiplicative ℤ)) : IsOpen {x : LocField w | v x < γ} :=
  isOpen_lt continuous_v (by fun_prop)

/-- Every element `x` of `LocInt w`, the ring of integers of the completion of `E` at `w`, is
approximated by algebraic integers `a` of `E` to any order: `a - x` has valuation `v` less than
`exp n`, the image of the integer `n` in the value group. -/
lemma exists_int_approx (x : LocInt w) (n : ℤ) :
    ∃ a : 𝓞 E, v (algebraMap E (adicCompletion E w) a - x.val) < exp n := by
  -- First approximate `x` by some `y ∈ E` that is integral at `w` (density of `E` in its
  -- completion), then approximate `y` at `w` by a global integer.
  have h_open : IsOpen {z : LocField w | v (z - x) < exp n ∧ z ∈ LocInt w} :=
    ((isOpen_v_lt w (exp n)).preimage (continuous_sub_right _)).inter (isOpen_integer _)
  obtain ⟨y, hy, hy_int⟩ : ∃ y : E, v (algebraMap E (LocField w) y - x) < exp n ∧
      algebraMap E (LocField w) y ∈ LocInt w :=
    (w.denseRange_algebraMap E).exists_mem_open h_open ⟨x, by simp, x.property⟩
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 E, w.valuation E (a - y) < exp n :=
    w.exists_valuation_sub_lt_of_integer (by rwa [← v_algebraMap_eq_valuation]) (expEquiv n)
  rw [← v_algebraMap_eq_valuation] at ha
  -- The ultrametric inequality for `(a - y) + (y - x)`.
  exact ⟨a, by simpa using v.map_add_lt ha hy⟩

/-- Every element of the residue field at w is the residue of an algebraic integer of E. -/
lemma algebraMap_ResField_surjective : Function.Surjective (algebraMap (𝓞 E) (ResField w)) := by
  -- A local integer is congruent to a global one modulo the maximal ideal.
  rintro ⟨x⟩
  exact (exists_int_approx w x 0).imp fun a ha ↦ residue_eq_iff_valuation_sub_lt_one.2 ha

/-- The residue field at w has `w.q` elements, the absolute norm of w. -/
lemma card_ResField : Nat.card (ResField w) = w.q := by
  have h_ker : w.asIdeal = RingHom.ker (algebraMap (𝓞 E) (ResField w)) := Ideal.ext (by simp)
  rw [FinPlace.q, h_ker]
  exact (card_congr
    (RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).toEquiv).symm

/-- The residue field at a finite place is finite. -/
instance instFiniteResField : Finite (ResField w) :=
  finite_of_card_ne_zero (by simp [card_ResField])

instance instProperSpaceLocField : ProperSpace (LocField w) :=
  properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
    ⟨inferInstance, v.valuationSubring_isDiscreteValuationRing, instFiniteResField w⟩

/-- The ring of integers of the completion at a finite place is compact. -/
instance compactSpace_LocInt : CompactSpace (LocInt w) :=
  properSpace_iff_compactSpace_integer.mp inferInstance

lemma isCompact_LocInt : IsCompact (LocInt w : Set (LocField w)) :=
  isCompact_iff_compactSpace.mpr (compactSpace_LocInt w)

instance instCharZeroLocField : CharZero (LocField w) := algebraRat.charZero _

instance (priority := low) instCountable_solutions : Countable E := (integralBasis E).repr.injective.countable

instance instCountableFinPlace : Countable (FinPlace E) :=
  -- there are finitely many ideals of each norm
  .of_preimage_singleton fun n ↦
    (Ideal.finite_setOfPred_absNorm_eq n).countable.preimage asIdeal_injective

/-! ### The topology of the finite adeles -/

instance instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt : Fact (∀ w : FinPlace E, IsOpen (LocInt w).carrier) :=
  ⟨fun w ↦ isOpen_integer (LocField w)⟩

deriving instance T0Space, LocallyCompactSpace for 𝔸f E

lemma isCompact_Ô : IsCompact (Ô E : Set (𝔸f E)) := by
  -- `Ô E` is the image of the compact product of the local rings of integers.
  have h_range : SetLike.coe (Ô E) = range (structureMap LocField (fun w ↦ LocInt w) .cofinite) :=
    (ext fun _ ↦ mem_Ô).trans (range_structureMap ..).symm
  rw [h_range]
  exact isCompact_range (X := ∀ w : FinPlace E, LocInt w) isEmbedding_structureMap.continuous

lemma isOpen_Ô : IsOpen (Ô E : Set (𝔸f E)) := by
  have h_set : ↑(Ô E) = {x : 𝔸f E | ∀ w : FinPlace E, x w ∈ LocInt w} := ext fun _ ↦ mem_Ô
  rw [h_set]
  exact isOpen_forall_mem out

@[fun_prop]
lemma continuous_evalAt : Continuous (evalAt w) := continuous_eval w

/-- The map sending a in E_w to the finite adele with component a at w and 0 elsewhere is
continuous. -/
@[fun_prop]
lemma continuous_singleAdele : Continuous (singleAdele w) := by
  classical
  -- `singleAdele w` factors through the adeles integral outside `w`, which carry the product
  -- topology.
  let single' (x : LocField w) : Πʳ u : FinPlace E, [LocField u, LocInt u]_[.principal {w}ᶜ] :=
    ⟨singleAdele w x, by aesop⟩
  have h_cont : Continuous single' := continuous_rng_of_principal.2 (_root_.continuous_single w)
  exact (continuous_inclusion (𝓕 := .cofinite) (by simp)).comp h_cont

/-- An element of `E` that lies in `Ô E`, the finite adeles integral at every finite place, is an
algebraic integer, and conversely. -/
@[simp]
lemma algebraMap_mem_Ô {x : E} : ↑x ∈ Ô E ↔ IsIntegral ℤ x := by
  have key : (∀ w : FinPlace E, w.valuation E x ≤ 1) ↔ IsIntegral ℤ x :=
    ⟨fun h ↦ isIntegral_iff.2 (mem_integers_of_valuation_le_one E x h),
      fun hx w ↦ w.valuation_le_one ⟨x, hx⟩⟩
  simpa [mem_Ô] using key

/-- The image of an algebraic integer in the finite adeles is integral at every finite place. -/
lemma coe_mem_Ô (a : 𝓞 E) : ↑a ∈ Ô E := algebraMap_mem_Ô.2 a.isIntegral_coe

lemma isUnit_natCast_finAdele {d : ℕ} (hd : d ≠ 0) : IsUnit (d : 𝔸f E) :=
  mod_cast (cast_ne_zero.mpr hd).isUnit.map (algebraMap E (𝔸f E))

variable (E) in
/-- Let M be a module over the finite adeles of E with a topology making scalar multiplication
continuous. For K compact and U a neighbourhood of 0 in M, some nonzero natural number N has
Nx in U for all x in K. -/
lemma exists_natCast_smul_mem_of_isCompact {M : Type*} [AddCommMonoid M] [Module (𝔸f E) M]
    [TopologicalSpace M] [ContinuousSMul (𝔸f E) M] {K U : Set M} (hK : IsCompact K)
    (hU : U ∈ nhds 0) : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ K, (N : 𝔸f E) • x ∈ U := by
  -- Small elements `a` of `Ô E` satisfy `a • K ⊆ U`, and in the compact group `Ô E` the multiples
  -- `N • 1` come close to `0` for arbitrarily large `N`.
  have : CompactSpace (Ô E) := isCompact_iff_compactSpace.1 isCompact_Ô
  have h_cont : Continuous fun p : Ô E × M ↦ (p.1 : 𝔸f E) • p.2 := by fun_prop
  have h_small : ∀ᶠ a : Ô E in nhds 0, ∀ x ∈ K, a.1 • x ∈ U :=
    hK.eventually_forall_of_forall_eventually fun x _ ↦ h_cont.tendsto' (0, x) 0 (by simp) hU
  have h_freq : ∃ᶠ N : ℕ in .atTop, ∀ x ∈ K, (N • (1 : Ô E)).1 • x ∈ U :=
    (mapClusterPt_zero_atTop_nsmul _).frequently h_small
  obtain ⟨N, hN, hN_mem⟩ := h_freq.forall_exists_of_atTop 1
  exact ⟨N, one_le_iff_ne_zero.1 hN, fun x hx ↦ by simpa using hN_mem x hx⟩

/-- A set `U` is a neighbourhood of `0` in the finite adeles `𝔸f E` exactly when it contains
`N * Ô E` for some nonzero natural number `N`, where `Ô E` is the ring of integral finite adeles. -/
lemma mem_nhds_zero_finAdele_iff {U : Set (𝔸f E)} :
    U ∈ nhds 0 ↔ ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ Ô E, (N : 𝔸f E) * x ∈ U := by
  refine ⟨exists_natCast_smul_mem_of_isCompact (E := E) isCompact_Ô, fun ⟨N, hN, hU⟩ ↦ ?_⟩
  -- `N` is a unit of the finite adeles, so `N * Ô E` is an open set that contains `0`.
  have h_nhds : (fun x : 𝔸f E ↦ (N : 𝔸f E) • x) '' Ô E ∈ nhds 0 :=
    ((isUnit_natCast_finAdele hN).isOpenMap_smul _ isOpen_Ô).mem_nhds ⟨0, zero_mem _, smul_zero _⟩
  exact Filter.mem_of_superset h_nhds (forall_mem_image.2 hU)

/-- Finitely many finite adeles are carried into Ô E by one nonzero natural number. -/
lemma exists_forall_mul_mem_Ô {ι : Sort*} [Finite ι] (x : ι → 𝔸f E) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i : ι, (N : 𝔸f E) * x i ∈ Ô E := by
  simpa using exists_natCast_smul_mem_of_isCompact E (finite_range x).isCompact
    (isOpen_Ô.mem_nhds (zero_mem _))

@[simp]
lemma finAdele_mul_apply (x y : 𝔸f E) (w : HeightOneSpectrum (𝓞 E)) : (x * y) w = x w * y w := rfl

/-- A finite adele x equals c y for some y in `Ô E`, that is, integral at every finite place, if and
only if v (x w) ≤ v (c w) at every finite place w. -/
lemma exists_eq_mul_iff_v_le {x c : 𝔸f E} :
    (∃ y ∈ Ô E, x = c * y) ↔ ∀ w : HeightOneSpectrum (𝓞 E), v (x w) ≤ v (c w) := by
  refine ⟨?_, fun h_le ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩ w
    simpa using mul_le_of_le_one_right' (a := v (c w)) (mem_Ô.1 hy w)
  -- At each place the inequality gives a local integer `a w` with `a w * c w = x w`.
  have h_local (w : FinPlace E) : ∃ a : LocInt w, (a : LocField w) * c w = x w :=
    (v.isEquiv_valuation_valuationSubring (x w) (c w)).1 (h_le w)
  choose a ha using h_local
  refine ⟨structureMap LocField (fun w ↦ LocInt w) .cofinite a,
    mem_Ô.2 fun w ↦ (a w).property, ext _ _ fun w ↦ ?_⟩
  exact ((mul_comm _ _).trans (ha w)).symm

instance instAlgebraRingOfIntegersSubtype𝔸fMemSubringÔ : Algebra (𝓞 E) (Ô E) := ((algebraMap ..).codRestrict _ coe_mem_Ô).toAlgebra

@[simp]
lemma coe_algebraMap_Ô (x : 𝓞 E) : (algebraMap (𝓞 E) (Ô E) x).val = ↑x := rfl

/-! ### Density of `𝓞 E` and `E`, and complex conjugation -/

/-- Chinese remainder theorem at the finite places. Let `m` be a finitely supported family of
natural numbers and `c` a family of algebraic integers, both indexed by the finite places of `E`.
Then some algebraic integer `b` is congruent to `c w` modulo `w ^ m w` at every place `w`. -/
lemma exists_forall_sub_mem_asIdeal_pow {m : FinPlace E → ℕ} (hm : m.HasFiniteSupport)
    (c : FinPlace E → 𝓞 E) : ∃ b : 𝓞 E, ∀ w : FinPlace E, b - c w ∈ w.asIdeal ^ m w := by
  obtain ⟨b, hb⟩ := exists_forall_sub_mem_ideal (s := hm.toFinset) asIdeal m
    (fun w _ ↦ w.prime) (fun _ _ _ _ h_ne ↦ asIdeal_injective.ne h_ne) fun w ↦ c w
  exact ⟨b, fun w ↦ if hw : m w = 0 then by simp [hw] else hb w (hm.mem_toFinset.2 hw)⟩

/-- For a nonzero algebraic integer a, every integral finite adele x (an element of the ring `Ô E`
of finite adeles integral at every finite place) is congruent modulo a to an algebraic integer b. -/
lemma exists_dvd_algebraMap_sub {a : 𝓞 E} (ha : a ≠ 0) (x : Ô E) :
    ∃ b : 𝓞 E, algebraMap (𝓞 E) (Ô E) a ∣ algebraMap (𝓞 E) (Ô E) b - x := by
  -- Approximate `x` at each place to the order of `a` there, and glue by Chinese remainders.
  let m (w : FinPlace E) : ℕ := multiplicity w.asIdeal (Ideal.span {a})
  have h_approx : ∀ w : FinPlace E,
      ∃ c : 𝓞 E, v (algebraMap E (LocField w) c - x.val w) < exp (-m w : ℤ) :=
    fun w ↦ exists_int_approx w ⟨x.val w, mem_Ô.1 x.property w⟩ (-m w)
  choose c hc using h_approx
  have hm : m.HasFiniteSupport := (Ideal.finite_factors (I := .span {a}) (by simpa)).subset
    fun w hw ↦ dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hw)
  obtain ⟨b, hb⟩ := exists_forall_sub_mem_asIdeal_pow hm c
  have h_le (w : FinPlace E) : v (algebraMap E (LocField w) b - x.val w) ≤ exp (-m w : ℤ) := by
    have h_glue : v (algebraMap E (LocField w) ↑(b - c w)) ≤ exp (-m w : ℤ) := by
      simpa only [v_algebraMap_eq_intValuation, intValuation_le_pow_iff_mem] using hb w
    simpa using v.map_add_le h_glue (hc w).le -- the ultrametric inequality
  -- Divisibility in `Ô E` is tested place by place, and `v a = exp (-m w)`.
  have h_v (w : FinPlace E) : v (algebraMap E (LocField w) a) = exp (-m w : ℤ) := by
    rw [v_algebraMap_eq_intValuation, intValuation_eq_exp_neg_multiplicity w ha]
  obtain ⟨y, hy, hy_eq⟩ : ∃ y ∈ Ô E, (b : 𝔸f E) - x.val = (a : 𝔸f E) * y :=
    exists_eq_mul_iff_v_le.2 fun w ↦ (h_le w).trans_eq (h_v w).symm
  exact ⟨b, ⟨y, hy⟩, Subtype.ext hy_eq⟩

/-- The algebraic integers of `E` are dense in `Ô E`, the ring of finite adeles that are integral at
every finite place. -/
lemma denseRange_algebraMap_Ô : DenseRange (algebraMap (𝓞 E) (Ô E)) := by
  intro x
  -- Take the closure in the finite adeles, where a neighbourhood `U` of `0` contains some
  -- `N * Ô E`; and `x` is congruent to an algebraic integer `b` modulo `N`.
  refine closure_subtype.2 (mem_closure_iff_nhds_zero.2 fun U hU ↦ ?_)
  obtain ⟨N, hN, h_sub⟩ := mem_nhds_zero_finAdele_iff.1 hU
  obtain ⟨b, y, hy⟩ : ∃ (b : 𝓞 E) (y : Ô E),
      algebraMap (𝓞 E) (Ô E) b - x = algebraMap (𝓞 E) (Ô E) N * y :=
    exists_dvd_algebraMap_sub (cast_ne_zero.2 hN) x
  have h_mem : (algebraMap (𝓞 E) (Ô E) b - x).val ∈ U := by simpa [hy] using h_sub y y.property
  exact ⟨algebraMap (𝓞 E) (Ô E) b, mem_image_of_mem _ (mem_range_self b), h_mem⟩

/-- The number field `E` is dense in its ring `𝔸f E` of finite adeles (strong approximation). -/
lemma denseRange_algebraMap_finAdele : DenseRange ((↑) : E → 𝔸f E) := by
  -- The closure `C` of `E` is an `E`-subspace containing `Ô E`, and `N * x ∈ Ô E` for some `N ≠ 0`.
  intro x
  let C : Submodule E (𝔸f E) := (Algebra.linearMap E (𝔸f E)).range.topologicalClosure
  change x ∈ C
  have h_int : (Ô E : Set (𝔸f E)) ⊆ C := by
    refine (Subtype.dense_iff.1 denseRange_algebraMap_Ô).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, rfl⟩
  obtain ⟨N, hN, hx⟩ := exists_forall_mul_mem_Ô fun _ : Unit ↦ x
  exact (C.smul_mem_iff (cast_ne_zero.2 hN : (N : E) ≠ 0)).1
    (by simpa [cast_smul_eq_nsmul] using h_int (hx ()))

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace in
instance instPolishSpace𝔸f : PolishSpace (𝔸f E) := by
  -- The countable field `E` is dense, and the neighbourhoods of `0` come from the countable product
  -- of the local rings of integers; a locally compact group is complete.
  have : TopologicalSpace.SeparableSpace (𝔸f E) := denseRange_algebraMap_finAdele.separableSpace'
  have : (nhds (0 : 𝔸f E)).IsCountablyGenerated :=
    (nhds_zero_eq_map_structureMap _ out).substr (Filter.map.isCountablyGenerated ..)
  have := IsUniformAddGroup.uniformity_countably_generated (α := 𝔸f E)
  constructor

variable [IsCMField E]

instance instStarRing𝔸f : StarRing (𝔸f E) :=
  -- conjugation is an involution on `E`, which is dense
  starRingOfInvolution (adeleMap (starRingEnd E))
    (denseRange_algebraMap_finAdele.eq fun x : E ↦ by simp)

/-- For a CM field `E`, the component of `star x` at the finite place `w` is the conjugate, by the
map of completions `conjLoc`, of the component of `x` at the conjugate place `star w`. -/
@[simp]
lemma finAdele_star_apply (x : 𝔸f E) : star x w = conjLoc (star_star w) (x (star w)) := rfl

instance instContinuousStar𝔸f : ContinuousStar (𝔸f E) := ⟨continuous_adeleMap _⟩

/-- Complex conjugation of finite adeles extends that of `E`. -/
@[simp]
lemma star_algebraMap_finAdele (x : E) : star (x : 𝔸f E) = ↑(star x) :=
  adeleMap_algebraMap (starRingEnd E) x

/-- Complex conjugation of adeles, given by that of `ℂ` at the infinite places and by `star` on the
finite adeles, extends that of the CM field `E` along the diagonal embedding `toAdele`. -/
@[simp]
lemma star_toAdele [PlaceEmbedding E] (x : E) : star (toAdele (x : E)) = ↑(star x) := by aesop

/-- The integral finite adeles are stable under complex conjugation. -/
lemma star_mem_Ô {x : 𝔸f E} (h_mem : x ∈ Ô E) : star x ∈ Ô E :=
  mem_Ô.2 fun w ↦ by simpa using mem_Ô.1 h_mem (star w)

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

open _root_.NumberField _root_.RestrictedProduct _root_.Valued _root_.StarSubsemiring _root_.Ideal _root_.NumberField.Ideal

namespace New

variable {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x y : 𝔸f E) (w : FinPlace E)

/-! ### Components of finite adeles -/

@[simp]
lemma finAdele_add_apply : (x + y) w = x w + y w := rfl

@[simp]
lemma finAdele_sub_apply : (x - y) w = x w - y w := rfl

@[simp]
lemma finAdele_neg_apply : (-x) w = -x w := rfl

@[simp]
lemma finAdele_one_apply : (1 : 𝔸f E) w = 1 := rfl

@[simp]
lemma finAdele_pow_apply (k : ℕ) : (x ^ k) w = x w ^ k := rfl

@[simp]
lemma finAdele_natCast_apply (k : ℕ) : (k : 𝔸f E) w = k := rfl

@[simp]
lemma finAdele_zero_apply : (0 : 𝔸f E) w = 0 := rfl

/-! ### Idempotents, reduction and units -/

open scoped _root_.Classical in
/-- The finite adele with component 1 at the places in S and 0 at the other places. -/
noncomputable def idem : 𝔸f E := ⟨fun w ↦ if w ∈ S then 1 else 0, by simp [ite_mem]⟩

/-- Reduction at `w` of integral finite adeles extends reduction of algebraic integers
modulo `w`. -/
@[simp]
lemma reduceAt_algebraMap (x : 𝓞 E) :
    reduceAt w (algebraMap (𝓞 E) (Ô E) x) = algebraMap (𝓞 E) (ResField w) x := rfl

open scoped _root_.Classical in
@[local simp]
lemma idem_apply : idem S w = if w ∈ S then 1 else 0 := rfl

/-- The adele `idem S`, with components 1 and 0, is integral at every finite place. -/
@[simp]
lemma idem_mem_Ô : idem S ∈ Ô E := by aesop_cat

open scoped _root_.Classical in
/-- The integral adele `idem S`, with component 1 on the set of places `S` and 0 elsewhere, is sent
by `reduceAt w`, reduction to the residue field at `w`, to 1 if `w` is in `S` and to 0 otherwise. -/
@[simp]
lemma reduceAt_idem : reduceAt w ⟨idem S, idem_mem_Ô S⟩ = if w ∈ S then 1 else 0 := by
  -- the component of `idem S` at `w` is `1` or `0` before reduction
  change IsLocalRing.residue (LocInt w) ⟨idem S w, mem_Ô.1 (idem_mem_Ô S) w⟩ = _
  have h_comp : (⟨idem S w, mem_Ô.1 (idem_mem_Ô S) w⟩ : LocInt w) = if w ∈ S then 1 else 0 :=
    Subtype.ext (by simp [apply_ite Subtype.val])
  rw [h_comp, apply_ite (IsLocalRing.residue (LocInt w)), map_one, map_zero]

variable {S x w}

@[simp]
lemma idem_of_mem (hw : w ∈ S) : idem S w = 1 := if_pos hw

@[simp]
lemma idem_of_notMem (hw : w ∉ S) : idem S w = 0 := if_neg hw

/-- The reduction at `w` of an integral finite adele vanishes if and only if its component at `w`
has valuation less than 1. -/
@[simp]
lemma reduceAt_eq_zero {x : Ô E} : reduceAt w x = 0 ↔ v (x.val w) < 1 := by
  have h_residue : reduceAt w x = 0 ↔ v (x.val w - 0) < 1 := residue_eq_iff_valuation_sub_lt_one
  rwa [sub_zero] at h_residue

/-- An element `x` of `Ô E`, the ring of finite adeles integral at every finite place, is a unit of
`Ô E` if and only if its component has valuation 1 at every finite place. -/
@[simp]
lemma isUnit_Ô {x : Ô E} :
    IsUnit x ↔ ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), v (x.val w) = 1 := by
  calc IsUnit x
    _ ↔ ∃ y ∈ Ô E, 1 = x.val * y := by simp [isUnit_iff_dvd_one, dvd_def, Subtype.ext_iff]
    _ ↔ ∀ w : FinPlace E, 1 ≤ v (x.val w) := by simp [exists_eq_mul_iff_v_le]
    _ ↔ ∀ w : FinPlace E, v (x.val w) = 1 := by simp [le_antisymm_iff, mem_Ô.1 x.property]

variable [IsCMField E] (x : 𝔸f E) (w : FinPlace E)

noncomputable instance instStarRingSubtype𝔸fMemSubringÔ : StarRing (Ô E) := starRing ⟨_, star_mem_Ô⟩

/-! ### Complex conjugation -/

@[simp, norm_cast]
lemma coe_star_Ô (x : Ô E) : (star x : Ô E) = star x.val := rfl

/-- The valuation of a conjugate adele at a place is that of the adele at the conjugate place. -/
@[simp]
lemma v_star_apply : v (star x w) = v (x (star w)) := by simp

/-- Conjugate places have residue fields of the same order. -/
@[simp]
lemma q_star : (star w).q = w.q :=
  -- conjugation of `𝓞 E` induces a bijection of the quotients by the two prime ideals
  Nat.card_eq_of_bijective _ ⟨quotientMap_injective, quotientMap_surjective starRingAut.surjective⟩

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

omit [NumberField K] in
/-- An integer of `K` lies in the place below `w` if and only if its image lies in `w`. -/
@[simp]
lemma FinPlace.mem_comap {w : FinPlace L} {x : 𝓞 K} :
    x ∈ (comap f w).asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := .rfl

/-- The maps of finite adeles induced by embeddings of number fields compose as the embeddings
do. -/
@[simp]
lemma adeleMap_adeleMap [NumberField L] :
    ∀ x : 𝔸f K, adeleMap g (adeleMap f x) = adeleMap (g.comp f) x :=
  denseRange_algebraMap_finAdele.eq fun x : K ↦ by simp

@[simp]
lemma adeleMap_id : ∀ x : 𝔸f K, adeleMap (RingHom.id K) x = x :=
  denseRange_algebraMap_finAdele.eq fun x : K ↦ by simp

omit [NumberField K] in
/-- For an embedding `f: K →+* L`, every finite place of `K` has a place of `L` above it. -/
lemma FinPlace.comap_surjective : Function.Surjective (comap f) := by
  -- Lying over: some prime `P` of `𝓞 L` lies over the given prime `p` of `𝓞 K`.
  rintro ⟨p, p_prime, p_ne_bot⟩
  let : Algebra K L := f.toAlgebra
  obtain ⟨P, P_prime, P_over⟩ := p.nonempty_primesOver (S := 𝓞 L)
  exact ⟨⟨P, P_prime, Ideal.ne_bot_of_liesOver_of_ne_bot p_ne_bot P⟩,
    IsDedekindDomain.HeightOneSpectrum.ext P_over.over.symm⟩

variable [NumberField L]

/-- A finite adele of `K` is integral if and only if its image in the finite adeles of `L` is. -/
@[simp]
lemma adeleMap_mem_Ô {x : 𝔸f K} : adeleMap f x ∈ Ô L ↔ x ∈ Ô K := by
  simp [mem_Ô, adeleMap_apply, (FinPlace.comap_surjective f).forall]

end New

end AdeleMap

/-!
## Base change of finite adeles and Galois descent

Base change of finite adeles along an extension `L / K` of number fields.
-/

section AdeleBaseChange

open _root_.Algebra _root_.Module _root_.Basis _root_.Module.Basis _root_.IsTopologicalAddGroup _root_.IsRightUniformAddGroup

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

variable [Algebra K L] {ι : Type*} [Fintype ι] (b : Basis ι K L)

/-- The finite adeles `𝔸f L` are an algebra over `𝔸f K`, via the inclusion `finAdeleIncl K L`. -/
instance (priority := low) adeleAlgebra : Algebra (𝔸f K) (𝔸f L) := (finAdeleIncl K L).toAlgebra

@[local simp]
lemma algebraMap_eq_finAdeleIncl : algebraMap (𝔸f K) (𝔸f L) = finAdeleIncl K L := rfl

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace

end New

end AdeleBaseChange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.QuotientMeasure.Basic
attribute [-instance] _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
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

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.ENNReal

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

instance instSecondCountableTopologySubtypeMem_solutions : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _

/-! ### Discrete subgroups of a locally compact group -/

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
attribute [-instance] _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat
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

section

variable [Countable m] [Countable n] [Monoid R] [TopologicalSpace R] [ContinuousMul R]
  [PolishSpace R]

instance instPolishSpaceUnits_solutions : PolishSpace Rˣ := by
  have : PolishSpace Rᵐᵒᵖ := opEquiv.symm.polishSpace_induced
  exact isClosedEmbedding_embedProduct.polishSpace

instance instPolishSpaceMatrixOfCountable_solutions {m n R : Type*} [Countable m] [Countable n]
    [TopologicalSpace R] [PolishSpace R] : PolishSpace (Matrix m n R) :=
  inferInstanceAs (PolishSpace (m → n → R))

variable [MeasurableSpace R] [BorelSpace R]

instance instMeasurableSpaceMatrix_solutions : MeasurableSpace (Matrix m n R) := .pi

end

section

variable [Countable m] [Countable n] [TopologicalSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] [Finite m] [Finite n] [Countable R] [LocallyCompactSpace R]

instance instCountableMatrixOfFinite_solutions {m n R : Type*} [Finite m] [Finite n] [Countable R] :
    Countable (Matrix m n R) :=
  inferInstanceAs (Countable (m → n → R))

instance instLocallyCompactSpaceMatrixOfFinite_solutions {m n R : Type*} [TopologicalSpace R]
    [Finite m] [Finite n] [LocallyCompactSpace R] : LocallyCompactSpace (Matrix m n R) :=
  inferInstanceAs (LocallyCompactSpace (m → n → R))

instance instBorelSpaceMatrixOfCountableOfSecondCountableTopology_solutions {m n R : Type*}
    [Countable m] [Countable n] [TopologicalSpace R] [SecondCountableTopology R] [MeasurableSpace R]
    [BorelSpace R] : BorelSpace (Matrix m n R) :=
  inferInstanceAs (BorelSpace (m → n → R))

end

/-! ### Special matrices -/

/-- The diagonal complex matrix whose entries are the signs s_i = ±1. -/
def signMatrix (s : n → ℤˣ) : Matrix n n ℂ := Matrix.diagonal fun i : n ↦ (s i : ℂ)

@[simp]
lemma signMatrix_one : signMatrix (n := n) 1 = 1 := by simp [signMatrix]

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R}

omit [Fintype n] in
lemma one_map_ringHom (f : R →+* S) : (1 : Matrix n n R).map f = 1 :=
  Matrix.map_one f f.map_zero f.map_one

/-- The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R) with these
entries. -/
def diagGL : (n → Rˣ) →* GL n R :=
  (Units.map (diagonalRingHom n R).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

@[simp]
lemma coe_diagGL (t : n → Rˣ) : (diagGL t).val = Matrix.diagonal fun i : n ↦ ↑(t i) := rfl

/-! ### Integral matrices and congruence subgroups -/

/-- For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O whose
inverse has entries in O. -/
def intGL (n : Type*) [Fintype n] [DecidableEq n] (O : Subring R) : Subgroup (GL n R) :=
  (GeneralLinearGroup.map (n := n) O.subtype).range

/-- A matrix lies in GL_n(O) if and only if its entries and those of its inverse lie in O. -/
lemma mem_intGL {g : GL n R} :
    g ∈ intGL n O ↔ (∀ i j : n, g i j ∈ O) ∧ ∀ i j : n, g⁻¹ i j ∈ O := by
  refine ⟨fun ⟨k, hk⟩ ↦ by simp [← hk, ← map_inv], fun ⟨h_val, h_inv⟩ ↦ ?_⟩
  -- Lift `g` and its inverse to matrices over `O`; they are still inverse to each other.
  let A : Matrix n n O := of fun i j ↦ ⟨g i j, h_val i j⟩
  let B : Matrix n n O := of fun i j ↦ ⟨g⁻¹ i j, h_inv i j⟩
  have hAB : (A * B).map O.subtype = (1 : Matrix n n O).map O.subtype := by
    rw [Matrix.map_mul, one_map_ringHom]
    exact g.mul_inv
  exact ⟨.mkOfMulEqOne A B (map_injective O.subtype_injective hAB), Units.ext rfl⟩

/-- The matrix over `O` with the entries of an element `k` of GL_n(O). -/
def intGL.toMatrix (k : intGL n O) : Matrix n n O :=
  of fun i j ↦ ⟨((k : GL n R) : Matrix n n R) i j, (mem_intGL.mp k.prop).left i j⟩

/-- The entry of `toMatrix k`, the matrix over `O` of an integral matrix `k`, at `(i, j)` is the
entry of `k`, read in `O`. -/
@[simp]
lemma intGL.toMatrix_apply (k : intGL n O) (i j : n) :
    toMatrix k i j = ⟨((k : GL n R) : Matrix n n R) i j, (mem_intGL.mp k.prop).left i j⟩ := rfl

/-- For a ring homomorphism f: O → S, the homomorphism GL_n(O) → GL_n(S) applying f to each
entry. -/
def intGL.map (f : O →+* S) : intGL n O →* GL n S :=
  (GeneralLinearGroup.map f).comp <| MonoidHom.toHomUnits
    { toFun := toMatrix
      map_one' := by aesop (add simp Matrix.one_apply)
      map_mul' := by aesop (add simp mul_apply) }

variable {f : O →+* S} {k : intGL n O}

/-- The entries of the image of an integral matrix k are the images under f of its entries, read
in `O`. -/
@[simp]
lemma intGL.map_apply (i j : n) : map f k i j = f (toMatrix k i j) := rfl

end Matrices

/-! ### Unitary groups -/

section Unitary

variable {m n R S : Type*} [Fintype n] [CommRing R] [CommRing S] [StarRing R] [StarRing S]

/-- A ring map f that commutes with the involutions carries zᴴ B z to (f z)ᴴ (f B) (f z). -/
lemma map_conjTranspose_mul_mul (f : R →+* S) (hf : ∀ x : R, f (star x) = star (f x))
    (z B : Matrix n n R) : (zᴴ * B * z).map f = (z.map f)ᴴ * B.map f * z.map f := by
  simp [conjTranspose_map _ hf]

/-- The Gram matrix of XY for the form J is Yᴴ (Xᴴ J X) Y. -/
lemma gram_mul {c : Type*} [Fintype m] (X : Matrix n m R) (J : Matrix n n R) (Y : Matrix m c R) :
    (X * Y)ᴴ * J * (X * Y) = Yᴴ * (Xᴴ * J * X) * Y := by simp [Matrix.mul_assoc]

variable [DecidableEq n]

/-- If x carries the form J to J' and y carries J' to J'', then xy carries J to J''. -/
lemma gram_mul_of_gram_eq {J J' J'' : Matrix n n R} {x y : GL n R} (hx : x.valᴴ * J * x = J')
    (hy : y.valᴴ * J' * y = J'') : (x * y).valᴴ * J * (x * y).val = J'' := by
  rw [Units.val_mul, gram_mul, hx, hy]

/-- If x carries the form J to J', then its inverse carries J' to J. -/
lemma gram_inv_of_gram_eq {J J' : Matrix n n R} {x : GL n R} (hx : x.valᴴ * J * x = J') :
    x⁻¹.valᴴ * J' * x⁻¹ = J := by simp [← hx, ← gram_mul]

/-- The unitary group U(J) of a matrix J over a commutative ring with involution: the g in
GL_n(R) with gᴴJg = J. -/
def U (J : Matrix n n R) : Subgroup (GL n R) where
  carrier := {g : GL n R | g.1ᴴ * J * g.1 = J}
  mul_mem' := gram_mul_of_gram_eq
  one_mem' := by simp
  inv_mem' := gram_inv_of_gram_eq

/-- For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε). -/
abbrev USign (ε : n → ℤˣ) := U (signMatrix ε)

variable {J : Matrix n n R}

lemma mem_U {g : GL n R} : g ∈ U J ↔ g.valᴴ * J * g = J := .rfl

-- An element of a unitary group is read as its matrix.
instance instCoeOutSubtypeGeneralLinearGroupMemSubgroupUMatrix : CoeOut (U J) (Matrix n n R) := ⟨(·.val.val)⟩

namespace U

/-- For invertible J and a matrix M with MᴴJM = J, the element of U(J) with matrix M. -/
@[simps! coe_val]
def of (hJ : IsUnit J) M (h : Mᴴ * J * M = J) : U J :=
  ⟨(isUnit_of_mul_isUnit_right (by rwa [h] : IsUnit (Mᴴ * J * M))).unit, h⟩

/-- For a ring homomorphism f commuting with the involutions and carrying J to J', the
homomorphism U(J) → U(J') applying f to each entry. By default `simp` proves both conditions. -/
def map (f : R →+* S) (hf : ∀ x : R, f (star x) = star (f x) := by simp) {J : Matrix n n R}
    {J' : Matrix n n S} (h : J.map f = J' := by simp) : U J →* U J' :=
  ((GeneralLinearGroup.map f).comp (U J).subtype).codRestrict (U J') fun g ↦ by
    -- Apply `f` to `gᴴ * J * g = J`.
    show ((g : Matrix n n R).map f)ᴴ * J' * (g : Matrix n n R).map f = J'
    rw [← h, ← map_conjTranspose_mul_mul f hf, mem_U.mp g.prop]

/-- For x in GL_n(R) with xᴴJx = J', the isomorphism U(J') ≅ U(J), g ↦ x g x⁻¹. -/
@[simps! apply_coe symm_apply_coe]
def conj (x : GL n R) {J} {J' : Matrix n n R} (h : x.1ᴴ * J * x = J') : U J' ≃* U J where
  toFun g := ⟨x * g * x⁻¹, gram_mul_of_gram_eq (gram_mul_of_gram_eq h g.2) (gram_inv_of_gram_eq h)⟩
  invFun g := ⟨x⁻¹ * g * x, gram_mul_of_gram_eq (gram_mul_of_gram_eq (gram_inv_of_gram_eq h) g.2) h⟩
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
  map_mul' g k := by simp [mul_assoc]

end U

end Unitary

/-! ### Topology of unitary groups -/

section Topology

variable {m n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

/-- The unitary group `U J` of a matrix J is closed in GL_n(R), for a Hausdorff topological ring R
with continuous involution. -/
lemma isClosed_U (J : Matrix n n R) [T2Space R] : IsClosed (U J : Set (GL n R)) :=
  isClosed_eq (f := fun g : GL n R ↦ g.valᴴ * J * g) (by fun_prop) continuous_const

instance instPolishSpaceSubtypeGeneralLinearGroupMemSubgroupU (J : Matrix n n R) [PolishSpace R] : PolishSpace (U J) := (isClosed_U J).polishSpace

end Topology

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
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

open _root_.NumberField _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.FourierTransform _root_.Algebra _root_.AddChar _root_.QuotientAddGroup

namespace New

variable (E : Type*) [Field E] [NumberField E]

/-! ### The standard additive character and the mass of the integral adeles -/

/-- The number 2^{r₂}/√|disc E|, where r₂ is the number of complex places of E. When E is totally
complex and the infinite places carry Lebesgue measure, it is the volume of the integral finite
adeles for which the quotient of the adeles by E has total mass one. -/
def volÔ : NNReal := 2 ^ InfinitePlace.nrComplexPlaces E / ‖NumberField.discr E‖₊.sqrt

variable {E} {n : Type*} (w : FinPlace E) [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

instance instMeasureSpaceLocField : MeasureSpace (LocField w) where
  -- the Haar measure that gives the local ring of integers mass one
  volume :=
    addHaarMeasure ⟨⟨LocInt w, isCompact_LocInt w⟩,
      (Valued.isOpen_integer (LocField w)).interior_eq.substr (by simp)⟩

/-- The chosen Haar measure on the completion `E_w` gives its ring of integers mass one. -/
@[simp]
lemma volume_LocInt : volume (LocInt w : Set (LocField w)) = 1 := addHaarMeasure_self

@[simp]
lemma volÔ_ne_zero : volÔ E ≠ 0 := by simp [volÔ, discr_ne_zero]

instance instMeasureSpace𝔸f : MeasureSpace (𝔸f E) where
  -- the Haar measure that gives `Ô E` the mass `volÔ E`
  volume := volÔ E • addHaarMeasure ⟨⟨Ô E, isCompact_Ô⟩, by simp [isOpen_Ô.interior_eq]⟩

/-- For the chosen Haar measure on the finite adeles of E, the ring Ô of integral finite adeles
has volume 2^{r₂}/√|disc E|. -/
@[simp]
lemma volume_Ô : volume (Ô E : Set (𝔸f E)) = volÔ E := by
  let K : TopologicalSpace.PositiveCompacts (𝔸f E) :=
    ⟨⟨Ô E, isCompact_Ô⟩, by simp [isOpen_Ô.interior_eq]⟩
  -- unfold the instance that defines `volume`
  change (volÔ E • addHaarMeasure K) (K : Set (𝔸f E)) = volÔ E
  simp [addHaarMeasure_self]

/-! ### The finite character, and further instances -/

end New

end AdditiveCharDefs

/-! ## Rational points as a cocompact lattice of covolume one -/

section RationalLattice

open _root_.NumberField _root_.MeasureTheory _root_.NumberField.InfinitePlace _root_.NumberField.IsTotallyComplex _root_.Metric _root_.Matrix _root_.QuotientAddGroup
open scoped _root_.Pointwise

namespace New

variable (E : Type*) [Field E] [PlaceEmbedding E] [NumberField E] (m n : Type*)
  {B I : Type*} [AddCommGroup B] [AddCommGroup I] [TopologicalSpace B]
  (f : I →+ B) (C : Set B) [MeasureSpace B]

/-! ### Rational points, fundamental domains and lattices -/

variable {E m n f C}

@[simp, grind .]
lemma toAdele_half_add_half : toAdele (2⁻¹ : E) + toAdele (2⁻¹ : E) = 1 := by
  norm_num [← map_add]

@[grind .]
lemma toAdele_inv_mul_cancel {x : E} (hx : x ≠ 0) : toAdele x⁻¹ * toAdele x = 1 := by
  simp [← map_mul, hx]

/-! ### From a fundamental domain to a lattice -/

/-! ### The rational points of the adeles and finiteness in compact sets -/

end New

end RationalLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.Basic
attribute [-instance] _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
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

open _root_.DoubleCoset _root_.MeasureTheory _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.IsLocallyConstant

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

/-- A representation in `Rep A G` may be applied to a group element as a function. -/
scoped instance instCoeFunRepForallEndV_solutions : CoeFun (Rep A G) (G → Module.End A ·) := ⟨(·.ρ)⟩

/-- The right regular representation of G on functions G → W: (g·F)(x) = F(xg). -/
@[simps! apply_apply]
def rightRegular : Representation A G (G → W) where
  toFun g := LinearMap.funLeft A W fun x ↦ x * g
  map_one' := LinearMap.ext fun F ↦ funext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun F ↦ funext fun x ↦ by simp [mul_assoc]

variable {A G W} (π : Representation A G W) (Γ K H : Subgroup G)

/-- For a representation π of G, a subgroup K and a character χ of K, the submodule of vectors v
with π(k)v = χ(k)v for all k in K. -/
def levelSpace (χ : K →* A := 1) : Submodule A W where
  carrier := {v : W | ∀ k : K, π k v = χ k • v}
  add_mem' hv hw k := by rw [map_add, hv k, hw k, smul_add]
  zero_mem' k := by rw [map_zero, smul_zero]
  smul_mem' a v hv k := by rw [map_smul, hv k, smul_comm]

/-- The subgroup Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK. -/
def classAut (g : G) : Subgroup G := Γ ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom

variable {π Γ K H} {Δ : Type*} [Group Δ]

@[simp]
lemma mem_levelSpace {χ : K →* A} {v : W} : v ∈ levelSpace π K χ ↔ ∀ k : K, π k v = χ k • v :=
  .rfl

@[simp]
lemma mem_classAut {g γ : G} : γ ∈ classAut Γ K g ↔ γ ∈ Γ ∧ g⁻¹ * γ * g ∈ K := by simp [classAut]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Open and compact subgroups of a topological group -/

/-- A function on a topological group that is invariant under right translation by all elements
of a neighbourhood of 1 is locally constant. -/
@[to_additive]
lemma isLocallyConstant_of_eventually_mul {X : Type*} {f : G → X}
    (h_fix : ∀ᶠ k : G in nhds 1, ∀ x : G, f (x * k) = f x) :
    IsLocallyConstant f :=
  -- The neighbourhoods of `x` are the left translates by `x` of those of `1`.
  (iff_eventually_eq f).2 fun x ↦ by
    rw [← map_mul_left_nhds_one x, Filter.eventually_map]
    filter_upwards [h_fix] with k hk using hk x

/-- For a compact subgroup `K` and an open subgroup `H` of a topological group, the index
`[K : H ∩ K]` is finite, so it is nonzero as a natural number. -/
@[to_additive relIndex_ne_zero_add]
lemma _root_.GRHReadable.IsCompact.relIndex_ne_zero (hK : IsCompact (K : Set G))
    (hH : IsOpen (H : Set G)) : H.relIndex K ≠ 0 := by
  -- An open subgroup of a compact group has finite index.
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact (quotient_finite_of_isOpen (H.subgroupOf K) hH.preimage_val).card_pos.ne'

/-- For `K` compact, `H` open and `μ` left invariant, `[K : H ∩ K] · μ (H ∩ K) = μ K`. -/
@[to_additive]
lemma relIndex_mul_measure_inf (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G))
    [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    H.relIndex K * μ ↑(H ⊓ K) = μ K := by
  -- Pull `μ` back to the group `K`; there `H ⊓ K` is a measurable subgroup of finite index,
  -- and its cosets, all of the same measure, partition `K`.
  have h_emb : MeasurableEmbedding K.subtype := .subtype_coe hK.measurableSet
  have : (H.subgroupOf K).FiniteIndex := ⟨hK.relIndex_ne_zero hH⟩
  have : (μ.comap K.subtype).IsMulLeftInvariant := .comap _ h_emb
  have h_index :
      (H.subgroupOf K).index * μ.comap K.subtype (H.subgroupOf K) = μ.comap K.subtype Set.univ :=
    index_mul_measure _ (h_emb.measurable hH.measurableSet) _
  -- Push the identity forward: `μ.comap` of a subset of `K` is `μ` of its image in `G`.
  have h_image : K.subtype '' (H.subgroupOf K) = ↑(H ⊓ K) := by
    rw [← coe_map, subgroupOf_map_subtype]
  rwa [h_emb.comap_apply, h_emb.comap_apply, h_image, Set.image_univ, coe_subtype,
    Subtype.range_coe] at h_index

/-- For `K` compact of mass one, `H` open and `μ` left invariant, `H ∩ K` has mass
`1 / [K : H ∩ K]`. -/
@[to_additive measure_inter_eq_inv_relIndex_add]
lemma measure_inter_eq_inv_relIndex (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G))
    [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ : μ K = 1) : μ (H ∩ K) = (↑(H.relIndex K))⁻¹ := by
  have h_mul : H.relIndex K * μ ↑(H ⊓ K) = 1 := (relIndex_mul_measure_inf hK hH μ).trans hμ
  simp [ENNReal.eq_inv_of_mul_eq_one_left h_mul]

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
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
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

open _root_.NumberField _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.WithZero _root_.Filter _root_.Valued

namespace New

section Components

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  (w : FinPlace E)

/-! ### Adelic matrices and their local components -/

/-- Two matrices over the finite adeles are equal if they have the same component at every finite
place. -/
lemma matrix_ext_evalAt {m n : Type*} {M N : Matrix m n (𝔸f E)}
    (h : ∀ u : FinPlace E, M.map (evalAt u) = N.map (evalAt u)) : M = N :=
  Matrix.ext fun i j ↦
    DFunLike.ext _ _ fun u ↦ by simpa [evalAt_apply] using congr_fun₂ (h u) i j

/-- The ring homomorphism 𝔸 → ℂ taking an adele of E to its component at the infinite place v;
in `𝔸 E` every infinite component is a complex number. -/
@[simps!]
def evalInf (v : InfinitePlace E) : 𝔸 E →+* ℂ := (Pi.evalRingHom _ v).comp (RingHom.fst ..)

/-- Two matrices over the adeles are equal if they have the same component at every infinite place
and the same finite part. -/
lemma matrix_ext_𝔸 {m n : Type*} {M N : Matrix m n (𝔸 E)}
    (h_inf : ∀ v : InfinitePlace E, M.map (evalInf v) = N.map (evalInf v))
    (h_fin : M.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) =
      N.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))) : M = N :=
  Matrix.ext fun i j ↦
    Prod.ext (funext fun v ↦ congr_fun₂ (h_inf v) i j) (congr_fun₂ h_fin i j)

/-- The homomorphism sending g in GL_n(E_w) to the element of GL_n(𝔸_f) with component g at w
and 1 at the other places. -/
def singleGL : GL n (LocField w) →* GL n (𝔸f E) :=
  Units.map
    { toFun g := 1 + (g - 1).map (singleAdele w)
      map_one' := by simp
      map_mul' := by noncomm_ring [← Matrix.map_mul, ← Matrix.map_add _ (map_add _), implies_true] }

/-- The component of `singleGL w g` at `w` itself is `g`. -/
@[simp]
lemma evalAt_singleGL (g : GL n (LocField w)) :
    (singleGL w g : GL n (𝔸f E)).map (evalAt w) = g := by
  have h_same (x : LocField w) : evalAt w (singleAdele w x) = x := singleAdele_same w x
  ext i j : 2
  -- `evalAt_apply` is left out so that `evalAt w` is pushed through sums as a ring homomorphism.
  simp [singleGL, -evalAt_apply, Matrix.one_apply, h_same]

/-- The component of `singleGL w g`, the adelic matrix placing `g` at `w`, at a place `u` other than
`w` is `1`. -/
@[simp]
lemma evalAt_singleGL_of_ne {u w : FinPlace E} (h : u ≠ w) (g : GL n (LocField w)) :
    (singleGL w g).map (evalAt u) = 1 := by
  have h_zero (x : LocField w) : evalAt u (singleAdele w x) = 0 := singleAdele_of_ne h x
  ext i j
  -- `evalAt_apply` is left out so that `evalAt u` is pushed through sums as a ring homomorphism.
  simp [singleGL, -evalAt_apply, Matrix.one_apply, h_zero]

lemma GL_ext_evalAt {a b : GL n (𝔸f E)}
    (h : ∀ u : FinPlace E, a.map (evalAt u) = b.map (evalAt u)) : a = b :=
  Units.ext (matrix_ext_evalAt fun u ↦ congrArg Units.val (h u))

/-! ### Topology of integral and congruence subgroups -/

end Components

/-! ### The local and adelic groups -/

section Groups

variable {E : Type*} [Field E] [NumberField E] (n : Type*) [Fintype n] [DecidableEq n]
  (w : FinPlace E)

variable (E) [IsCMField E]

/-- The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1. -/
@[instance_reducible]
def Gf : Type _ := ↥(U (1 : Matrix n n (𝔸f E)))
  deriving Group, TopologicalSpace, MeasurableSpace, DistribMulAction _ (n → 𝔸f E), PolishSpace,
  CoeOut _ (GL n (𝔸f E)), CoeOut _ (Matrix n n (𝔸f E)), SecondCountableTopology

@[simp]
lemma Gf.coe_mul (g k : Gf E n) : (g * k).val = g.val * k.val := rfl

/-- The matrix of the product of an element of G_f and an element of `U 1`, which is the same
group, is the product of the matrices. -/
@[simp]
lemma Gf.coe_mul_U (g : Gf E n) (k : U 1) : (g * k).val = g.val * k.val := rfl

@[simp]
lemma Gf.coe_inv (g : Gf E n) : g⁻¹.val = g.val⁻¹ := rfl

@[simp]
lemma Gf.coe_one : (1 : Gf E n).val = 1 := rfl

@[simp]
lemma Gf.subtype_eq_val (g : Gf E n) :
    DFunLike.coe (F := Gf E n →* GL n (𝔸f E)) (U (1 : Matrix n n (𝔸f E))).subtype g = g.val :=
  rfl

/-- A homomorphism f into GL_n(𝔸_f) with values in `U 1`, seen as a homomorphism into G_f, sends x
to f x with the proof that it is unitary. The type `M →* Gf E n` is given explicitly because
`simp` does not unfold `Gf`, so the lemma for `M →* U 1` does not apply to such terms. -/
@[simp]
lemma Gf.codRestrict_eq_mk {M : Type*} [Monoid M] (f : M →* GL n (𝔸f E))
    (h : ∀ x : M, f x ∈ U (1 : Matrix n n (𝔸f E))) (x : M) :
    DFunLike.coe (F := M →* Gf E n) (f.codRestrict (U (1 : Matrix n n (𝔸f E))) h) x =
      ⟨f x, h x⟩ :=
  rfl

@[ext]
lemma Gf.val_ext {g k : Gf E n} (h : g.val = k.val) : g = k := Subtype.ext h

variable {n} (s : n → ℤˣ)

/-- The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group U(diag
s) = `USign s`, the g in GL_n(ℂ) with gᴴ diag(s) g = diag(s), for each infinite place of E. -/
abbrev GInf : Type _ := InfinitePlace E → USign s

/-- The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the identity
matrix at the finite places. -/
abbrev G : Type _ := GInf E s × Gf E n

/-- Elements of `New.Gf` are viewed in `New.G` with component 1 at the infinite places. -/
instance instCoeGfG : Coe (Gf E n) (G E s) := ⟨(1, ·)⟩

/-- The diagonal adelic matrix that is diag(s) at every infinite place and the identity at the
finite places. -/
def stdForm : Matrix n n (𝔸 E) := diagonal (α := 𝔸 E) fun i ↦ (fun _ ↦ s i, 1)

end Groups

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} {w : FinPlace E} (hw : w.IsSplit)

/-- The function F on G = G_∞ × G_f is right invariant under K, a subset or subgroup of G_f:
F(g·(1, k)) = F(g) for all k ∈ K and all g ∈ G. -/
@[simp]
abbrev HasLevel {W : Sort*} {S : Type*} [Membership _ S] (F : G E s → W) (K : S) :=
  ∀ k ∈ K, ∀ g : G E s, F (g * (1, k)) = F g

/-! ### Conjugate places and split places -/

/-- For complex conjugate finite places, `star u = w`, the component at `w` of the conjugate of a
finite adele `x` is the image of its component at `u` under `conjLoc h : E_u →+* E_w`. -/
lemma evalAt_star_eq_conjLoc {u w : FinPlace E} (h : star u = w) (x : 𝔸f E) :
    evalAt w (star x) = conjLoc h (evalAt u x) :=
  adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp h) x

/-- Let `u` and `w` be complex conjugate finite places, `star u = w`, and `g` an invertible matrix
over the finite adeles. The component at `w` of the conjugate transpose of `g` is the transpose of
the component of `g` at `u`, carried to `E_w` by the conjugation `conjLoc h : E_u →+* E_w`. -/
lemma evalAt_star_GL {u w : FinPlace E} (h : star u = w) (g : GL n (𝔸f E)) :
    (GeneralLinearGroup.map (evalAt w) (star g)).val =
      ((GeneralLinearGroup.map (evalAt u) g).val.map (conjLoc h))ᵀ := by
  ext i j : 1
  change evalAt w (star (g j i)) = conjLoc h (evalAt u (g j i))
  exact evalAt_star_eq_conjLoc h (g j i)

/-- For finite places with `star u ≠ w`, where `star u` is the complex conjugate place, the
component at `u` of the conjugate transpose of `singleGL w g` (the adelic matrix with component `g`
at `w` and `1` elsewhere) is `1`. -/
@[local simp]
lemma evalAt_star_singleGL {u w : FinPlace E} (h : star u ≠ w) (g : GL n (LocField w)) :
    (star (singleGL w g)).map (evalAt u) = 1 := by
  ext1
  -- The component at `u` of the conjugate transpose comes from the component at `star u`.
  rw [evalAt_star_GL (star_star u), evalAt_singleGL_of_ne h]
  simp

/-- The homomorphism G_f → GL_n(E_w) sending an element to its component at w. -/
def Gf.atPlace (w : FinPlace E) : Gf E n →* GL n (LocField w) :=
  MonoidHom.comp (GeneralLinearGroup.map (evalAt w)) (U 1).subtype

/-- At a split place `w` (one moved by complex conjugation), the finite adelic matrix with
component `g` at `w`, the inverse of the conjugate transpose of `g` at `star w` and `1` elsewhere
is unitary. -/
lemma singleGL_mul_star_singleGL_inv_mem_U {w : FinPlace E} (hw : w.IsSplit)
    (g : GL n (LocField w)) :
    singleGL w g * star (singleGL w g⁻¹) ∈ U (1 : Matrix n n (𝔸f E)) := by
  set a : GL n (𝔸f E) := singleGL w g * star (singleGL w g⁻¹) with ha
  suffices h_eq : star a * 1 * a = 1 from congrArg Units.val h_eq
  -- The identity is checked at each place, treating `w` and `star w` separately.
  refine GL_ext_evalAt fun u ↦ ?_
  rcases eq_or_ne u w with rfl | hu
  · simp [ha, hw]
  rcases eq_or_ne (star u) w with rfl | hu_star
  · simp [ha, hu]
  · simp [ha, hu, hu_star]

/-- For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary element with
component g at w, the inverse conjugate transpose of g at w̄, and 1 at all other places. -/
def ofSplitPlace : GL n (LocField w) →* Gf E n :=
  MonoidHom.mk' (fun g ↦ ⟨singleGL w g * star (singleGL w g⁻¹),
    singleGL_mul_star_singleGL_inv_mem_U hw g⟩) fun _ _ ↦
    Subtype.ext <| GL_ext_evalAt fun u ↦ by
      by_cases hu : u = w <;> aesop

/-- For a finite place `w` of `E` that is split over the maximal real subfield and for `g` in
`GL_n(E_w)`, the component at `w` of the element `ofSplitPlace hw g` of `G_f` is `g`. -/
@[simp]
lemma atPlace_ofSplitPlace {w : FinPlace E} (hw : w.IsSplit) (g : GL n (LocField w)) :
    (ofSplitPlace hw g).atPlace w = g := by
  -- The factor placed at `star w` has component `1` at `w`, as `star w ≠ w`.
  simp [Gf.atPlace, ofSplitPlace, hw]

/-! ### Supports, levels and reductions -/

end SplitPlaces

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

/-- The homomorphism sending a family (a_w) in GL_n(ℂ), indexed by the infinite places, and b in
GL_n(𝔸_f) to the element of GL_n(𝔸) with components a_w and finite part b. -/
@[simps! apply_val]
def mkAdelicGL : (InfinitePlace E → GL n ℂ) × GL n (𝔸f E) →* GL n (𝔸 E) :=
  MonoidHom.toHomUnits
    { toFun g := of fun i j ↦ (fun v ↦ g.1 v i j, g.2 i j)
      map_one' := by
        ext <;> simp [apply_ite Prod.fst, apply_ite Prod.snd, ite_apply, Matrix.one_apply]
      map_mul' g h := Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, ← prod_mk_sum, funext_iff] }

/-- The isomorphism from G = G_∞ × G_f to the unitary group over the adeles of the form that is
diag(s) at the infinite places and 1 at the finite ones, `New.stdForm`. -/
def G.toUnitary : G E s ≃* U (stdForm E s) where
  toFun g :=
    ⟨mkAdelicGL (fun v ↦ g.1 v, g.2), by
      -- The relation is checked at every infinite place and on the finite part.
      apply matrix_ext_𝔸
      · simp only [↓Matrix.map_mul, stdForm, evalInf_apply, Prod.fst_zero, Pi.zero_apply,
          diagonal_map]
        exact fun v ↦ (g.1 v).property
      · simp only [↓Matrix.map_mul, RingHom.coe_snd, stdForm, Prod.snd_zero, diagonal_map,
          diagonal_one]
        exact g.2.property⟩
  invFun g :=
    (fun v ↦ U.map (evalInf v) (by simp) (by simp [stdForm, signMatrix]) g,
      U.map (RingHom.snd ..) (by simp) (by simp [stdForm]) g)
  map_mul' g k := Subtype.ext (mkAdelicGL.map_mul (_, g.2.1) (_, k.2.1))

/-- The matrix over the adeles of an element g of the adelic unitary group G. -/
@[local simp]
def G.adeleMatrix : Matrix n n (𝔸 E) := g.toUnitary.val.val

/-- At an infinite place, the entries of the adelic matrix `g.adeleMatrix` of an element `g` of
G = G_∞ × G_f are those of the component of `g` there. -/
@[simp]
lemma G.adeleMatrix_fst (g : G E s) (i j : n) (w : InfinitePlace E) :
    (g.adeleMatrix i j).1 w = (g.1 w).val i j :=
  rfl

/-- The finite parts of the entries of the adelic matrix `g.adeleMatrix` of an element `g` of
G = G_∞ × G_f are the entries of the finite component of `g`. -/
@[simp]
lemma G.adeleMatrix_snd (g : G E s) (i j : n) : (g.adeleMatrix i j).2 = g.2.val i j := rfl

@[simp]
lemma G.adeleMatrix_one : adeleMatrix (1 : G E s) = 1 := by simp

@[simp]
lemma G.adeleMatrix_mul (g k : G E s) : (g * k).adeleMatrix = g.adeleMatrix * k.adeleMatrix := by
  simp

@[fun_prop]
lemma G.continuous_adeleMatrix : Continuous (adeleMatrix : G E s → Matrix n n (𝔸 E)) := by
  refine continuous_matrix fun i j ↦ Continuous.prodMk (continuous_pi fun w ↦ ?_) ?_
  · change Continuous fun g : G E s ↦ (g.1 w).val i j
    fun_prop
  · change Continuous fun g : G E s ↦ g.2.val i j
    fun_prop

end

attribute [local simp] G.adeleMatrix

/-! ### Hermitian spaces with a point -/

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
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

/-! ### Profinite and local Galois groups -/

/-- A place `A` of `Ω` is read as its valuation: `A x`. -/
scoped instance instCoeFunValuationSubringForallValueGroup_solutions : CoeFun (ValuationSubring Ω) (Ω → ·.ValueGroup) := ⟨(·.valuation)⟩

/-! ### Frobenius elements, places and inertia -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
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

/-- On a discrete module, scalar multiplication by each constant of `R` is continuous. -/
instance (priority := 100) instContinuousConstSMul_solutions : ContinuousConstSMul R M := ⟨by fun_prop⟩

/-- The continuous 2-cocycles of `ρ`: continuous `f : G × G → M` with
`f (g * h, k) = f (g, h * k) - f (g, h) + ρ g (f (h, k))`. -/
def Z2 : Submodule R (G × G → M) :=
  ofLinearComb (R := R)
    {f : G × G → M | Continuous f ∧
      ∀ g h k : G, f (g * h, k) = f (g, h * k) - f (g, h) + ρ g (f (h, k))}
    ⟨0, continuous_zero, by simp⟩
    fun f ⟨hf, hf_eq⟩ f' ⟨hf', hf'_eq⟩ a b ↦ ⟨by fun_prop, fun g h k ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, hf_eq, hf'_eq, map_add, map_smul]
      module⟩

/-- The 2-coboundaries of `ρ`: the functions `(g, h) ↦ ρ g (c h) - c (g * h) + c g` on `G × G`, for
continuous `c : G → M`. -/
def B2 : Submodule R (G × G → M) :=
  ofLinearComb
    {f : G × G → M | ∃ c : G → M,
      Continuous c ∧ ∀ g h : G, f (g, h) = ρ g (c h) - c (g * h) + c g}
    ⟨0, 0, continuous_zero, by simp⟩
    fun f ⟨c, hc, hf⟩ f' ⟨c', hc', hf'⟩ a b ↦ ⟨a • c + b • c', by fun_prop, fun g h ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, hf, hf', map_add, map_smul]
      module⟩

/-- Continuous cohomology `H²(G, M)`: the continuous 2-cocycles of `ρ` modulo the coboundaries of
continuous 1-cochains `G → M`. -/
@[instance_reducible]
def H2 : Type _ := Z2 ρ ⧸ (B2 ρ).comap (Z2 ρ).subtype
  deriving AddCommGroup, Module R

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

section CyclicClass

open _root_.Int _root_.QuotientAddGroup

namespace New

/-- The group ℚ/ℤ; it is given the discrete topology. -/
def QZ : Type := AddCircle (1 : ℚ)
  deriving AddCommGroup, DivisibleBy _ ℤ

/-- The quotient homomorphism ℚ → ℚ/ℤ. -/
def QZ.mk : ℚ →+ QZ := mk' (AddSubgroup.zmultiples 1)

/-- For a class `a` in `ℚ/ℤ`, its unique rational representative in the interval `[0, 1)`. -/
def QZ.fracRep (a : QZ) : ℚ := (a.equivIco 1 0 : ℚ)

/-- For `a`, `b` in `ℚ/ℤ`, the integer part `⌊fracRep a + fracRep b⌋` of the sum of their
representatives in `[0, 1)`; it is `0` or `1`, as both representatives lie in `[0, 1)`. -/
def QZ.carry (a b : QZ) : ℤ := ⌊fracRep a + fracRep b⌋

@[simp]
lemma QZ.mk_fracRep (a : QZ) : mk a.fracRep = a := a.coe_equivIco

/-- The representative in `[0, 1)` of the class of a rational `r` is its fractional part. -/
lemma QZ.fracRep_mk (r : ℚ) : fracRep (mk r) = fract r :=
  show toIcoMod (zero_lt_one' ℚ) 0 r = fract r from toIcoMod_zero_one r

lemma QZ.fracRep_add (a b : QZ) : fracRep (a + b) = fract (fracRep a + fracRep b) := by
  rw [← fracRep_mk, map_add, mk_fracRep, mk_fracRep]

/-- The carry measures how far the representative in `[0, 1)` is from being additive:
`carry a b = fracRep a + fracRep b - fracRep (a + b)` in `ℚ`. -/
@[push_cast]
lemma QZ.cast_carry (a b : QZ) : carry a b = fracRep a + fracRep b - fracRep (a + b) := by
  rw [carry, fracRep_add, self_sub_fract]

end New

end CyclicClass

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

/-- A discrete Γ-module over R: an R-module with the discrete topology and a continuous R-linear
action of the topological group Γ. -/
structure New.DiscreteModule where of ::
  /-- The underlying type. -/
  {V : Type}
  /-- `V` is an abelian group. -/
  [addCommGroup : AddCommGroup V]
  /-- `V` is an `R`-module. -/
  [moduleR : Module R V]
  /-- The topology on `V`. -/
  [topologicalSpace : TopologicalSpace V]
  /-- The topology on `V` is discrete. -/
  [discrete : DiscreteTopology V]
  /-- The `R`-linear action of `Γ` on `V`. -/
  ρ : Representation R Γ V
  /-- The action map `Γ × V → V` is continuous. -/
  continuous : Continuous (ρ · ·).uncurry := by
    simp [continuous_prod_of_discrete_right, LinearMap.pi, LinearMap.restrict_apply]
    fun_prop

end DiscreteModule

namespace New.DiscreteModule

attribute [instance] addCommGroup moduleR topologicalSpace discrete

attribute [fun_prop] continuous

variable {R Γ : Type} {G : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G]
  [TopologicalSpace G] (M A : DiscreteModule R Γ)

/-- A discrete module is read as its underlying type `V`. -/
instance instCoeSortType : CoeSort (DiscreteModule R Γ) Type := ⟨V⟩

/-! ### Morphisms, cohomology and restriction -/

/-- For discrete Γ-modules M and A over R, the R-linear maps M → A commuting with the action of
Γ. -/
abbrev Hom : Type := M.ρ.IntertwiningMap A.ρ

/-! ### Short exact sequences -/

end New.DiscreteModule

namespace New.DiscreteModule

/-! ### Functions on a finite quotient `Γ ⧸ U` -/

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (A : DiscreteModule R Γ)
  [IsTopologicalGroup Γ] (U : Subgroup Γ) [Finite (Γ ⧸ U)] [DiscreteTopology (Γ ⧸ U)]

/-- The discrete Γ-module of functions f: Γ/U → A, for a subgroup U of finite index with Γ/U
discrete, with action (gf)(x) = g·f(g⁻¹x). -/
abbrev funModule : DiscreteModule R Γ :=
  of
    { toFun g := LinearMap.pi fun x : Γ ⧸ U ↦ A.ρ g ∘ₗ LinearMap.proj (g⁻¹ • x)
      map_one' := by aesop
      map_mul' := by aesop (add simp mul_smul) }

attribute [local instance low] Fintype.ofFinite in
/-- The Γ-equivariant linear map from A-valued functions on the finite set Γ/U to A sending f to the
sum of its values. -/
def sum : (A.funModule U).Hom A :=
  ⟨∑ x : Γ ⧸ U, LinearMap.proj x, by
    -- For each `g`, translation by `g⁻¹` permutes `Γ ⧸ U`, so the sum of the values of a function
    -- `f` moved by `g`, that is of `x ↦ g (f (g⁻¹ • x))`, is `g` applied to the sum of `f`.
    simp [DFunLike.ext_iff, ← map_sum, (MulAction.bijective _).sum_comp]⟩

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
-- module Solutions.GRHReadable.Lib.General.Algebra.AbsIntegrallyClosed
attribute [-instance] _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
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

/-- `A` is absolutely integrally closed: every monic polynomial over `A` of positive degree has a
root in `A`. -/
class IsAbsIntegrallyClosed (A : Type*) [CommRing A] : Prop where
  /-- Every monic polynomial over `A` of positive degree has a root in `A`. -/
  exists_root (P : A[X]) : Monic P → 0 < P.natDegree → ∃ x : A, P.IsRoot x

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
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

open _root_.CategoryTheory _root_.Functor _root_.CategoryTheory.Functor _root_.AddCommGrpCat _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Function _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext _root_.FreeAbelianGroup

namespace New.Variety

variable (C : Type 1)
  {C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C']
  {D T : Type*} [Category* D] [Category* T]

/-- A functor is applied to an object. -/
scoped instance instCoeFunFunctorForall_solutions : CoeFun (D ⥤ T) fun _ ↦ D → T := ⟨obj⟩

/-- A map of functors is applied to an object. -/
scoped instance instCoeFunHomFunctorForallObj_solutions {F G : D ⥤ T} : CoeFun (F ⟶ G) fun _ ↦ ∀ A : D, F A ⟶ G A := ⟨(·.app)⟩

/-- A subfunctor is applied to an object. -/
scoped instance instCoeFunSubfunctorForallSetObj_solutions {F : D ⥤ Type _} : CoeFun (Subfunctor F) fun _ ↦ ∀ A : D, Set (F A) := ⟨(·.obj)⟩

/-- The category of covariant functors from C to abelian groups. -/
abbrev AbFunctor : Type 2 := C ⥤ AddCommGrpCat.{1}

-- `HasAbFunctorExt` is a reducible `def` and not an `abbrev`: the kernel then compares these
-- instances by `C` alone instead of unfolding them.
/-- The assertion that Ext groups in the category of functors from C to abelian groups exist,
with values in a larger universe. -/
@[reducible]
def HasAbFunctorExt : Prop := HasExt.{2} (AbFunctor C)

variable {C} {Y E : D ⥤ Type 1} (p : E ⟶ Y) {J : Type 1} (X : J → C ⥤ Type 1)

/-! ### Fibre powers and disjoint unions -/

variable {Y E W : C ⥤ Type 1} (ι : C ⥤ CommRingCat.{0}) (R : Type*) [Ring R]
  (N F G : AbFunctor C) (n : ℕ) (U : Subfunctor Y) (φ : C' ⥤ C) (u : W ⟶ Y) (p : E ⟶ Y)

instance instHasAbFunctorExt : HasAbFunctorExt C := .standard _

/-! ### Cohomology, equivalences and comparisons -/

/-- The group Ext^n(N,F) in the category of functors from C to abelian groups; for N = Z[Y] it
is the cohomology H^n(Y,F). -/
abbrev H : Type 2 := Abelian.Ext N F n

/-- The functor sending a set-valued functor Y to Z[Y], whose value at A is the free abelian group
on Y(A). -/
def freeAb : (D ⥤ Type 1) ⥤ D ⥤ Ab.{1} := (whiskeringRight D (Type 1) Ab) free

/-- A functor from C to small abelian groups, regarded as taking values in abelian groups of the
next universe. -/
def liftCoeff (F : C ⥤ Ab.{0}) : AbFunctor C := F ⋙ AddCommGrpCat.uliftFunctor

/-- The contravariant functor sending an object A of C to the set-valued functor h_A = Hom(A,−),
lifted to the next universe. -/
def reprFunctor : Cᵒᵖ ⥤ C ⥤ Type 1 := uliftCoyoneda.{1} (C := C)

/-- The functor h_A = Hom(A,−) represented by the object A. -/
abbrev reprBy (A : C) : C ⥤ Type 1 := reprFunctor ⟨A⟩

/-- For φ: C' → C, the functor N ↦ N∘φ from functors on C to functors on C', with values in D. -/
abbrev restrictAlong : (C ⥤ D) ⥤ C' ⥤ D := (whiskeringLeft C' C D) φ

/-- For α: N' → N, the homomorphism Ext^n(N,F) → Ext^n(N',F) given by precomposition with α. -/
def H.map {N N' : AbFunctor C} (F : AbFunctor C) (α : N' ⟶ N) (n : ℕ) : H N F n →+ H N' F n :=
  (mk₀ α).precomp F n.zero_add

/-- For β: F → F', the homomorphism Ext^n(N,F) → Ext^n(N,F') given by postcomposition with β. -/
def H.push {F F' : AbFunctor C} (β : F ⟶ F') (n : ℕ) : H N F n →+ H N F' n := (mk₀ β).postcomp N rfl

/-- An action of the ring R on the functor F, that is, a ring homomorphism from R to the
endomorphism ring of F. -/
class CoeffAction where
  /-- The ring homomorphism from `R` to the endomorphisms of `F`. -/
  act : R →+* End F

instance instModuleHOfCoeffAction [CoeffAction R F] (n : ℕ) : Module R (H N F n) :=
  (ModuleCat.mkOfSMul
    (.comp (.mk' ((extFunctorObj N n).mapEnd F) fun _ _ ↦ End.ext (extFunctorObj N n).map_add)
      CoeffAction.act)).isModule

/-- A comparison from F on C to F' on C': a functor φ: C' → C (the field `functor`) with a natural
transformation (the field `coeffHom`) β: F∘φ → F'. -/
structure Comparison (F' : AbFunctor C') where of ::
  /-- The functor `C' ⥤ C` between the categories of tests. -/
  functor : C' ⥤ C
  /-- The map from the restriction of `F` along `functor` to `F'`. -/
  coeffHom : functor ⋙ F ⟶ F'

/-- The comparison from F to itself given by the identity functor of C and the identity of F. -/
abbrev Comparison.id : Comparison F F := of (𝟭 C) (𝟙 F)

/-- For a comparison (φ,β) and α: N' → N∘φ, the homomorphism Ext^n(N,F) → Ext^n(N',F') obtained
by restricting along φ, pushing by β and pulling by α. -/
def Comparison.pull {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F') {N : AbFunctor C}
    {N' : AbFunctor C'} (α : N' ⟶ c.functor ⋙ N) (n : ℕ) : H N F n →+ H N' F' n :=
  (H.map F' α n).comp
    ((H.push (c.functor ⋙ N) c.coeffHom n).comp ((restrictAlong c.functor).mapExtAddHom N F n))

/-! ### Fibre products, points and dense subfunctors -/

/-- The map h_A → Y corresponding to a point y of Y(A) by the Yoneda lemma. -/
def pointMap {A : C} (y : Y A) : reprBy A ⟶ Y := uliftCoyonedaEquiv.symm y

/-! ### Tests with rings: idempotents and Zariski descent -/

/-! ### Pointwise surjections, integer relations and products of coefficients -/

end New.Variety

end Defs

/-!
## Test rings, functors of points and locally constant coefficients

* `New.Variety.PointFunctor`, `New.Variety.pointsToBase`: spaces, and the map from the functor of
  points of a scheme over Spec R to h_R.
-/

section TestCohomology

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.ObjectProperty _root_.CategoryTheory.Subfunctor

namespace New.Variety

variable (A : Type*) [CommRing A] (Λ : Ab.{0})

/-! ### Test rings -/

/-! ### Spaces and their cohomology -/

/-- The category of covariant functors from (small) commutative rings to sets of the next
universe. -/
abbrev PointFunctor : Type 2 := CommRingCat.{0} ⥤ Type 1

variable {X Y : PointFunctor} (u : X ⟶ Y) {R : CommRingCat} (s : X ⟶ reprBy R) (I : Set R)
  {B : CommRingCat} (φ : R ⟶ B)

/-! ### Spaces over a ring -/

/-- For s: X → h_R and a point x ∈ X(B), the ring homomorphism R → B that is the image of x
under s. -/
def baseRingMap (x : X B) : R ⟶ B := (s B x).down

/-- The map of `h_R` along `f : B ⟶ B'` sends a ring map `R ⟶ B` to its composite with `f`. -/
lemma reprBy_map_down {B' : CommRingCat} (f : B ⟶ B') (y : (reprBy R).obj B) :
    ((reprBy R).map f y).down = y.down ≫ f :=
  rfl

@[simp]
lemma baseRingMap_map {B' : CommRingCat} (f : B ⟶ B') (x : X.obj B) :
    baseRingMap s (X.map (X := B) (Y := B') f x) = baseRingMap s x ≫ f := by
  simp [baseRingMap, NatTrans.naturality_apply, reprBy_map_down]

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

/-!
## Functoriality of cohomology and induction by dimension shifting

For a comparison `c = (φ, β)` (`New.Variety.Comparison`), `c.pull α` restricts along the functor
`φ`, pushes by `β` and pulls by `α`.

* `New.Variety.Comparison.map_pull_eq_pull_map`, `New.Variety.Comparison.pull_push`,
  `New.Variety.Comparison.pull_trans`: comparisons commute with pull-back and push-forward, and they
  compose.
-/

section Functoriality

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian.Ext _root_.Functor _root_.CategoryTheory.Functor _root_.Function _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.ShortExact _root_.CategoryTheory.ShortComplex.ShortExact

variable {D : Type _}
  {C C' C'' : Type 1} [Category D] [Category C] [Category C'] [Category C'']
  {F G N M K : AbFunctor C} {F' G' N' M' : AbFunctor C'} {F'' N'' : AbFunctor C''} {n : ℕ}
  (c : Comparison F F') (c' : Comparison F' F'') (a' : M' ⟶ N') (a : N' ⟶ c.functor ⋙ N)
  (α' : K ⟶ M) (α : M ⟶ N) (β : F ⟶ G) (β' : G ⟶ K) (Ξ : (D ⥤ Ab) ⥤ AbFunctor C')
  {R : Type _} [Ring R]

/-! ### Induction on classes and exact functors -/

/-- The functor is exact: it is additive and preserves finite limits and finite colimits. -/
class abbrev IsExactFunctor :=
  Additive Ξ, PreservesFiniteLimits Ξ, PreservesFiniteColimits Ξ

variable (R)
  {Φ Ψ : (C ⥤ Ab) ⥤ AbFunctor C'} [IsExactFunctor (D := C) (C' := C') Φ] [IsExactFunctor Ψ]
  {Θ : (C' ⥤ Ab) ⥤ AbFunctor C''} [IsExactFunctor (D := C') (C' := C'') Θ] (η : Φ ⟶ Ψ) (x : H N F n)

/-- Functors from `C` to abelian groups form a Grothendieck abelian category. -/
instance instIsGrothendieckAbelianAbFunctor : IsGrothendieckAbelian.{1} (AbFunctor C) :=
  { ab5OfSize := { ofShape := fun _ ↦ inferInstance }
    hasSeparator := .of_equivalence (opOpEquivalence C).congrLeft }

/-- Induction on Ext classes out of `N`: a property `P` holds for every class `x` in `Ext^n(N,F)` if
it holds for the classes `mk₀ f` of morphisms `f : N ⟶ F` (`h₀`) and, for each short exact
sequence `S` of functors `0 → S.X₁ → S.X₂ → S.X₃ → 0` and each `y` in `Ext^n(N,S.X₃)`, passes from
`y` to its image in `Ext^{n+1}(N,S.X₁)` under the connecting class (`h`). -/
@[induction_eliminator]
lemma H.dimension_shift_induction {P : ∀ {F : AbFunctor C} {n : ℕ}, H N F n → Prop}
    (h₀ : ∀ (F : AbFunctor C) (f : N ⟶ F), P (F := F) (n := 0) (mk₀ f))
    (h : ∀ (S : ShortComplex (AbFunctor C)) (hS : ShortExact S) (n : ℕ) (y : H N S.X₃ n),
      P y → P (y.comp hS.extClass rfl)) :
    P x := by
  -- Dimension shifting: induction on the degree `n`, for all coefficients `F` at once.
  induction n generalizing F with
  | zero =>
    obtain ⟨f, rfl⟩ := (mk₀_bijective N F).surjective x
    exact h₀ F f
  | succ n ih =>
    -- Embed `F` in an injective object `I`; `x` dies in `Ext^{n+1}(N,I)`, so it is the image of a
    -- class on the cokernel `I/F` under the connecting map.
    let S : ShortComplex (AbFunctor C) :=
      ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : ShortExact S := ⟨exact_cokernel (Injective.ι F)⟩
    obtain ⟨y, rfl⟩ : ∃ y : H N S.X₃ n, y.comp hS.extClass rfl = x :=
      x.covariant_sequence_exact₁ N hS (eq_zero_of_injective _) rfl
    exact h S hS n y (ih y)

set_option backward.isDefEq.respectTransparency false

namespace H

@[simp]
lemma map_id : map F (𝟙 N) n x = x := by simp [map]

lemma push_comp : push N (β ≫ β') n x = push N β' n (push N β n x) := by simp [H.push]

lemma map_push : map G α n (push N β n x) = push M β n (map F α n x) := by simp [map, H.push]

/-- For a ring R acting on F and α: M → N, the pull-back Ext^n(N,F) → Ext^n(M,F) as an R-linear
map. -/
def mapₗ (F : AbFunctor C) [CoeffAction R F] (α : M ⟶ N) (n : ℕ) : H N F n →ₗ[R] H M F n :=
  { map F α n with map_smul' r := map_push α (CoeffAction.act r : End F).asHom }

lemma mapExactFunctor_restrictAlong_id : x.mapExactFunctor (restrictAlong (𝟭 C)) = x := by
  induction x with
  | h₀ F f => simp [mapExactFunctor_mk₀, show (𝟭 C).whiskerLeft f = f from rfl]
  | h S hS n x ih => simp [ih, mapExactFunctor_comp, mapExactFunctor_extClass]

end H

@[simp]
lemma Comparison.id_pull : (id F).pull α = H.map F α := by
  ext n x
  simp [mapExactFunctor_restrictAlong_id, x.comp_mk₀_id, pull, H.map, H.push, mapExtAddHom]

variable {c c' a a' α' α}

namespace Comparison

/-! ### Squares and composites of comparisons -/

/-- The comparison `c` is natural in the source of cohomology: if `a' : M' ⟶ N'` lies over
`α : M ⟶ N`, in the sense that the square formed with `a` and `b` commutes, then pulling a class
back by `c` along `a` and then along `a'` is pulling it back along `α` and then by `c` along `b`. -/
lemma map_pull_eq_pull_map {a' : M' ⟶ N'} {a : N' ⟶ c.functor ⋙ N} {α : M ⟶ N}
    {b : M' ⟶ c.functor ⋙ M} (h_comm : a' ≫ a = b ≫ whiskerLeft c.functor α) (n : ℕ) (x : H N F n) :
    H.map F' a' n (c.pull a n x) = c.pull b n (H.map F α n x) := by
  -- both sides precompose the restricted and pushed class with one side of the square
  simp [H.map, pull, H.push, mapExtAddHom, mapExactFunctor_comp, mapExactFunctor_mk₀, h_comm]

end Comparison

end Functoriality

end New.Variety

/-!
## Module coefficients and points of an `R`-scheme in `k`-algebras

* `New.Variety.algPoints`: a scheme `X` over `R` gives the functor `A ↦ X(A)` on commutative
  `k`-algebras.
-/

section AlgebraPoints

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.Functor _root_.CategoryTheory.Functor

namespace New.Variety

variable {k : Type} [CommRing k] {C : Type 1} [Category C] (F : C ⥤ ModuleCat k)

/-- A functor F from C to k-modules, regarded as a functor to abelian groups, so that it can
serve as the coefficients of cohomology. -/
def moduleCoeff : AbFunctor C := liftCoeff (F ⋙ forget₂ (ModuleCat k) Ab)

/-- The ring `k` acts on `moduleCoeff F` through the action of `k` on the values of `F`. -/
instance instCoeffActionModuleCoeff : CoeffAction k (moduleCoeff F) where
  act :=
    .comp ⟨((whiskeringRight ..) (forget₂ .. ⋙ AddCommGrpCat.uliftFunctor)).mapEnd F, rfl, by tauto⟩
      (algebraMap ..)

/-! ### Commutative algebras and functors of points -/

/-- The category of (small) commutative algebras over a commutative ring k. -/
abbrev CommAlg (k : Type) [CommRing k] : Type 1 := CommAlgCat.{0, 0} k

/-- A ring map of k-algebras that respects the structure maps, as a morphism of k-algebras. -/
abbrev CommAlg.homOfRingHom {A T : CommAlg k} (f : A →+* T)
    (e : ∀ (r : k), f.toFun ((algebraMap k A) r) = (algebraMap k T) r) : A ⟶ T :=
  (ConcreteCategory.ofHom ⟨f, e⟩ : A ⟶ T)

variable (k) (k' : Type) [CommRing k'] [Algebra k k'] (R : CommRingCat.{0}) [Algebra R k]

/-- Restriction of scalars along k → k': the functor regarding a commutative k'-algebra as a
k-algebra. -/
def restrictAlg : CommAlg k' ⥤ CommAlg k :=
  CategoryTheory.Functor.mk
    (id (@CommAlgCat.of k _ · _ {Algebra.restrictScalars .. with smul := (algebraMap k k' · • ·)}))
    (@id _ fun f ↦ CommAlg.homOfRingHom f.hom'.toRingHom fun _ ↦ f.hom'.commutes' _)

end New.Variety

end AlgebraPoints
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

open _root_.CategoryTheory _root_.CategoryTheory.NatTrans _root_.Function _root_.FreeAbelianGroup _root_.AddCommGrpCat _root_.CategoryTheory.ShortComplex _root_.QuotientAddGroup

namespace New.Variety

variable {C : Type _} [Category C]
  {F M N : C ⥤ Ab} {Y : C ⥤ Type 1} (A : C) (α : M ⟶ N) (U : Subfunctor Y)

/-- For maps `s A : Y(A) → F(A)` natural in `A` (this is `h`), the morphism ℤ[Y] → F sending each
generator [y] to `s A y`. -/
def freeAb.desc (s : (A : C) → Y.obj A → F.obj A)
    (h : ∀ (A B : C) (f : A ⟶ B) (y : Y.obj A), s B (Y.map f y) = F.map f (s A y)) :
    freeAb.obj Y ⟶ F where
  app A := ofHom (FreeAbelianGroup.lift (s A))
  naturality := by aesop (add simp [freeAb, free])

@[simp]
lemma freeAb.desc_of (s : (A : C) → Y.obj A → F.obj A)
    (h : ∀ (A B : C) (f : A ⟶ B) (y : Y.obj A),
      s B ((ConcreteCategory.hom (Y.map f)) y) = (ConcreteCategory.hom (F.map f)) (s A y))
    (A : C) (y : Y.obj A) :
    desc (F := F) (Y := Y) s h A (FreeAbelianGroup.of y) = s A y := by
  -- at `A` the map is the lift of `s A` to the free abelian group
  show FreeAbelianGroup.lift (s A) (FreeAbelianGroup.of y) = s A y
  exact FreeAbelianGroup.lift_apply_of (s A) y

@[simp]
lemma freeAb.map_of {E : C ⥤ Type 1} (u : E ⟶ Y) (A : C) (y : E.obj A) :
    freeAb.map u A (FreeAbelianGroup.of y) = FreeAbelianGroup.of (u A y) :=
  rfl

/-! ### Cokernels and relative chains -/

end New.Variety

end Representable

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Fin

variable {C : Type _} [Category C] {Y E W V : C ⥤ Type 1} {p : E ⟶ Y} {u : W ⟶ Y} {q : V ⟶ W}
  {v : V ⟶ E}

/-- A square of functors is a pull-back if and only if it commutes and is a pull-back on points at
every object. -/
@[local simp]
lemma isPullback_iff :
    IsPullback v q p u ↔
      (∀ (B : C) (z : V.obj B), p B (v B z) = u B (q B z)) ∧
      ∀ (B : C) (w : W.obj B) (x : E.obj B),
        p B x = u B w → ∃! z : V.obj B, q B z = w ∧ v B z = x := by
  -- Object by object, a pull-back of sets is a commuting square in which each compatible pair
  -- `(x, w)` has a point over it, and at most one.
  have h_app : IsPullback v q p u ↔ ∀ B : C,
      (∀ z : V.obj B, p B (v B z) = u B (q B z)) ∧
      (∀ z₁ z₂ : V.obj B, v B z₁ = v B z₂ → q B z₁ = q B z₂ → z₁ = z₂) ∧
      ∀ (x : E.obj B) (w : W.obj B), p B x = u B w → ∃ z : V.obj B, v B z = x ∧ q B z = w := by
    simp [IsPullback.iff_app, Types.isPullback_iff, ConcreteCategory.hom_ext_iff]
  grind [ExistsUnique]

end BijectiveEquivalence

/-! ## Bijective comparisons: representable case, fibres, universal points -/

section BijectiveComparisons

open _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.Arrow _root_.CategoryTheory.Iso

/-! ### Bijective comparisons and representable functors -/

namespace Comparison

attribute [instance] subsingleton_of_projective

end Comparison

end BijectiveComparisons

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

open _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext _root_.TensorProduct _root_.Functor _root_.CategoryTheory.Functor _root_.DirectSum _root_.Function _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

/-! ### The pointwise tensor product and flat functors -/

@[ext high]
lemma addCommGrp_tensor_hom_ext {A B X : Ab} {f g : .of (A ⊗[ℤ] B) ⟶ X}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ b) = g (a ⊗ₜ b)) :
    f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (ext' h))

/-! ### Total cohomology and the Yoneda product -/

/-- The sum `x + y` of two classes in `Ext^a(N, F)`, as a named constant for
`New.Variety.addCommGroupH`. -/
@[reducible]
def H.add (x y : H N F a) : H N F a := x + y

/-- The abelian group structure of `Ext^a(N, F)`, equal to Mathlib's by definition. The addition is
written through `New.Variety.H.add` for elaboration only: without the named constant,
definitional equality checks on sums of classes time out in later files. -/
instance addCommGroupH : AddCommGroup (H N F a) := { Ext.instAddCommGroup with add := .add }

/-- The total Ext group, the direct sum of the Ext^n(N,F) over all n ≥ 0. -/
abbrev TotalH (N F : AbFunctor C) : Type 2 := DirectSum ℕ (H (C := C) N F)

/-- The biadditive map from total `Ext(M, N)` and total `Ext(N, F)` to total `Ext(M, F)` that
extends the Yoneda composition of homogeneous classes. The `choose` makes no real choice: it only
keeps the formula from unfolding. See `TotalH.comp_def` and `TotalH.comp_of`. -/
@[irreducible]
def TotalH.comp : TotalH M N →+ TotalH N F →+ TotalH M F :=
  (@exists_eq (TotalH M N →+ TotalH N F →+ TotalH M F)
    (toAddMonoid fun a ↦
      (toAddMonoid fun b ↦
        ((bilinearComp M N F a b (a + b) rfl).compr₂
          (DirectSum.of (H M F) (a + b))).flip).flip)).choose

/-- `comp` is the biadditive extension to the direct sums of the Yoneda compositions
`Ext^a(M, N) × Ext^b(N, F) → Ext^(a + b)(M, F)`. -/
lemma TotalH.comp_def :
    (comp : TotalH M N →+ TotalH N F →+ TotalH M F) =
      toAddMonoid fun a : ℕ ↦ (toAddMonoid fun b : ℕ ↦
        ((bilinearComp M N F a b (a + b) rfl).compr₂
          (DirectSum.of (H M F) (a + b))).flip).flip := by
  unfold comp
  exact exists_eq.choose_spec

/-- On homogeneous classes `comp` is the Yoneda composition. -/
@[local simp]
lemma TotalH.comp_of (x : H M N a) (y : H N F b) (h : a + b = n) :
    comp (DirectSum.of (H M N) a x) (DirectSum.of (H N F) b y) =
      DirectSum.of (H M F) n (x.comp y h) := by
  subst h
  simp [comp_def]

namespace TotalH

/-- For an exact functor `Φ`, the additive map from total `Ext(N, F)` to total `Ext(Φ N, Φ F)`
obtained by applying `Φ` in each degree. See `TotalH.map_def` and `TotalH.map_of`. -/
@[irreducible]
def map : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F) :=
  (@exists_eq (TotalH N F →+ TotalH (Φ N) (Φ F)) (DirectSum.map (Φ.mapExtAddHom N F))).choose

/-- `map Φ` is the direct sum of the maps induced by `Φ` on `Ext` in each degree. -/
@[local simp]
lemma map_def :
    map Φ =
      (DirectSum.map (Φ.mapExtAddHom N F) : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F)) := by
  unfold map
  exact exists_eq.choose_spec

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

/-- A morphism f: N → F as a degree-zero element of total Ext(N,F). -/
abbrev homClass (f : N ⟶ F) : TotalH N F := DirectSum.of (H N F) 0 (mk₀ f)

/-- On a homogeneous class `map Φ` is the image of the class under `Φ`. -/
@[simp]
lemma map_of (x : H N F a) :
    map Φ (DirectSum.of (H N F) a x) =
      DirectSum.of (H (Φ.obj N) (Φ.obj F)) a (x.mapExactFunctor Φ) := by
  simp [map_def]

@[simp]
lemma comp_id : comp x (homClass (𝟙 N)) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x => simp

/-! ### Reassociated forms -/

/-! ### The exact triangle and representable functors -/

end TotalH

/-! ### External products -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.EtaleCharts
attribute [-instance] _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
namespace GRHReadable.New.Variety.EtaleChart end GRHReadable.New.Variety.EtaleChart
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

open _root_.CategoryTheory _root_.Function _root_.Set _root_.CategoryTheory.MonoidalCategory _root_.CommAlgCat _root_.RingHom _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Set.Quotient _root_.Ideal.Quotient

namespace New.Variety

section Definitions

variable {C : Type 1} [Category.{0} C] (k : Type) [CommRing k] (d : outParam ℕ)

/-- A test for Hodge cohomology over k: a commutative k-algebra A and a finite index set ι,
standing for the pair (A, M) with M = A^ι. -/
structure HodgeTest where
  /-- The commutative `k`-algebra `A`. -/
  baseAlg : CommAlg k
  /-- The index set of the standard basis of the free module `M = A^ι`. -/
  Index : Type
  /-- The index set is finite. -/
  [fintypeIndex : Fintype Index]
  /-- A chosen linear order on the index set. -/
  [linearOrderIndex : LinearOrder Index]

attribute [instance] HodgeTest.fintypeIndex HodgeTest.linearOrderIndex

variable {k} {X Y : CommAlg k ⥤ Type 1} (V : Subfunctor X) {A B : CommAlg k}
  (P : (K : CommAlg k) → X.obj K → Prop)

/-- The structure map k → A of a k-algebra A. -/
@[simp]
abbrev structureMap : of k k ⟶ A := ofHom (Algebra.ofId k A)

/-- V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A such that, for φ: A → B,
φ(x) ∈ V(B) iff φ(I)B = B. -/
def IsOpenSubfunctor : Prop :=
  ∀ (A : CommAlg k) (x : X.obj A), ∃ I : Ideal A, ∀ (B : CommAlg k) (φ : A ⟶ B),
    X.map (X := A) (Y := B) φ x ∈ V B ↔ Ideal.map φ.hom I = ⊤

variable (X) (ι : C ⥤ CommAlg k)

/-- A chart of X: a k-algebra R (`coordRing`) with d étale coordinates (`coordinate`) and a point y
(`point`) in X(R) that embeds Spec R as an open subfunctor. -/
structure EtaleChart where
  /-- The `k`-algebra of functions on the chart. -/
  coordRing : CommAlg k
  /-- The point of `X` over `R`, that is, the map `Spec R → X`. -/
  point : X.obj coordRing
  /-- The `d` coordinates on the chart. -/
  coordinate : Fin d → coordRing
  /-- The coordinates make `R` étale over the polynomial ring in `d` variables. -/
  etale : (MvPolynomial.aeval (R := k) coordinate).1.Etale
  /-- The map `Spec R → X` is injective on `A`-points, for every `A`. -/
  injective (A : CommAlg k) : Function.Injective (X.map (X := coordRing) (Y := A) · point)
  /-- The image of `Spec R → X` is an open subfunctor. -/
  isOpenSubfunctor : IsOpenSubfunctor (Subfunctor.range (pointMap point))

end Definitions

section Properties

variable {k : Type} [CommRing k] {d : ℕ} {X Y : CommAlg k ⥤ Type 1} {V W : Subfunctor X}
  {A B : CommAlg k} (I : Ideal A)

/-! ### Properties of open subfunctors and of points -/

/-- The images of a `k`-point are compatible with maps of `k`-algebras. -/
@[simp]
lemma map_map_structureMap (φ : A ⟶ B) (z : X.obj (of k k)) :
    X.map φ (X.map structureMap z) = X.map structureMap z := by
  -- there is only one map of `k`-algebras out of `k`
  rw [← X.map_comp_apply]
  rcongr

/-! ### Open subfunctors of separated functors, and covers -/

end Properties

end New.Variety

end OpenSubfunctors

/-!
## Calculus of étale charts and covers by pieces étale over tori

* `New.Variety.EtaleChart.exists_eq_iff_coordinate_eq`: two points of a chart are equal iff their
  coordinates agree and a fixed element of `a.coordRing ⊗ a.coordRing` maps to a unit.
-/

namespace New.Variety

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Algebra _root_.CategoryTheory.Algebra _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.New.Variety.EtaleChart _root_.CommAlgCat _root_.MvPolynomial _root_.Ideal _root_.IsLocalization.Away _root_.KaehlerDifferential _root_.Set _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.Fin _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.Set.Quotient _root_.AlgHom _root_.Algebra.FormallyUnramified

variable {k : Type} [CommRing k] {X Y : CommAlg k ⥤ Type 1} {A B R : CommAlg k} {d n : ℕ}
  (x : Fin d → R) (a : EtaleChart d X) (b : EtaleChart n Y) (u : Y ⟶ X) [Mono u]

/-! ### The lifting criterion for étale coordinates -/

/-- The ring homomorphism k[X_i] → R sending X_i to x_i. -/
abbrev polyEval : MvPolynomial (Fin d) k →+* R := (aeval (R := k) x).toRingHom

/-- The ring of a chart a as an algebra over the polynomial ring k[X_1, …, X_d], with X_i sent
to the i-th coordinate of a. -/
abbrev EtaleChart.polyAlgebra : Algebra (MvPolynomial (Fin d) k) a.coordRing :=
  (polyEval a.coordinate).toAlgebra

attribute [local instance] EtaleChart.polyAlgebra

/-! ### Shrinking a chart -/

/-! ### Products and intersections of charts -/

/-! ### Differentials, equality of points, preimages of charts -/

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.Site
attribute [-instance] _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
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

open _root_.CategoryTheory _root_.Functor _root_.CategoryTheory.Functor _root_.Function _root_.Module _root_.ExteriorAlgebra _root_.TrivSqZeroExt _root_.CommAlgCat _root_.Pi _root_.CategoryTheory.Pi

namespace New.Variety

set_option backward.isDefEq.respectTransparency false

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (m : M →ₛₗ[a] M')

/-! ### Semilinear maps on exterior algebras -/

/-- For a ring map a: T → T' and an a-semilinear map m: M → M', the ring homomorphism ⋀_T M →
⋀_{T'} M' extending a and m. -/
def exteriorMap : ExteriorAlgebra T M →+* ExteriorAlgebra T' M' :=
  -- View the target as a `T`-algebra through `a`; then `ι ∘ m` is `T`-linear with squares zero.
  letI := Algebra.compHom (ExteriorAlgebra T' M') a
  (ExteriorAlgebra.lift T ⟨⟨(ι T' ∘ₛₗ m).toAddHom, (ι T' ∘ₛₗ m).map_smul'⟩, by simp⟩).toRingHom

@[simp]
lemma exteriorMap_iota (x : M) : exteriorMap m (ι T x) = ι T' (m x) := by
  simp [exteriorMap]

@[simp]
lemma exteriorMap_smul (r : T) (x : ExteriorAlgebra T M) :
    exteriorMap m (r • x) = a r • exteriorMap m x := by
  -- `exteriorMap m` is `T`-linear for the action of `T` on the target through `a`, and that
  -- action of `r` is the action of `a r`.
  let : Algebra T (ExteriorAlgebra T' M') := Algebra.compHom (ExteriorAlgebra T' M') a
  exact map_smul (ExteriorAlgebra.lift T _) r x

variable {k : Type} [CommRing k] (ι : Type) [Fintype ι] [LinearOrder ι]

/-- Pairs form a category: a morphism (A, A^ι) → (B, B^κ) is a pair f = ⟨f.1, f.2⟩ of a
k-algebra map f.1 : A → B and an f.1-semilinear map f.2 : A^ι → B^κ. -/
instance instCategoryHodgeTest : Category (HodgeTest k) where
  Hom X Y :=
    Σ a : X.baseAlg ⟶ Y.baseAlg,
      (X.Index → X.baseAlg) →ₛₗ[(a.hom : X.baseAlg →+* Y.baseAlg)] Y.Index → Y.baseAlg
  id _ := ⟨𝟙 _, .id⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.toAddHom.comp f.2.toAddHom, by simp⟩

lemma HodgeTest.id_fst (P : HodgeTest k) : (𝟙 P : P ⟶ P).1 = 𝟙 P.baseAlg := rfl

lemma HodgeTest.id_snd_apply (P : HodgeTest k) (x : P.Index → P.baseAlg) :
    (𝟙 P : P ⟶ P).2 x = x := rfl

lemma HodgeTest.comp_fst {P Q R : HodgeTest k} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- The semilinear map of a composite of morphisms of pairs is the composite of the semilinear
maps. -/
lemma HodgeTest.comp_snd_apply {P Q R : HodgeTest k} (f : P ⟶ Q) (g : Q ⟶ R)
    (x : P.Index → P.baseAlg) : (f ≫ g).2 x = g.2 (f.2 x) := rfl

/-! ### Functors on pairs: square-zero extension and exterior algebra -/

variable {ι} {A B : CommAlg k} (f : A ⟶ B) (a) (v : ι → M')

/-- For a ring map a: T → T' and vectors v_i in M', the a-semilinear map T^ι → M', (t_i) ↦ Σ
a(t_i) v_i. -/
def semilinearOfBasis : (ι → T) →ₛₗ[a] M' :=
  ∑ i : ι, LinearMap.toSpanSingleton T' M' (v i) ∘ₛₗ a.toSemilinearMap ∘ₛₗ LinearMap.proj i

@[simp]
lemma semilinearOfBasis_single (i : ι) : semilinearOfBasis a v (single i 1) = v i := by
  simp [semilinearOfBasis, single_apply]

/-- The functor sending a pair (A, M) to the square-zero extension A ⊕ M, as a k-algebra. -/
def HodgeTest.sqZeroExt : HodgeTest k ⥤ CommAlg k where
  obj X := CommAlgCat.of k (TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg))
  map f :=
    ofHom
      { toFun x := (f.1 x.fst, f.2 x.snd)
        map_one' := by simp [TrivSqZeroExt.ext_iff]
        map_mul' := by simp [TrivSqZeroExt.ext_iff]
        map_zero' := by simp [TrivSqZeroExt.ext_iff]
        map_add' := by simp [TrivSqZeroExt.ext_iff]
        commutes' := by simp [TrivSqZeroExt.ext_iff, Algebra.algebraMap_eq_smul_one] }

/-- The functor sending a pair (A, M) to the exterior algebra ⋀_A M, as a k-algebra. -/
def exteriorAlg : HodgeTest k ⥤ AlgCat k where
  obj X := AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  map f :=
    AlgCat.ofHom <|
      AlgHom.mk' (exteriorMap f.2) fun r x ↦ by simpa using exteriorMap_smul f.2 (r • 1) x
  map_id X := by
    ext x
    induction x using induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, HodgeTest.id_fst]
    | ι v => simp [HodgeTest.id_snd_apply]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
    | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy]
  map_comp f g := by
    ext x
    induction x using induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, HodgeTest.comp_fst]
    | ι v => simp [HodgeTest.comp_snd_apply]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
    | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy]

/-- The functor (A, M) ↦ ⋀_A M with values in abelian groups: the coefficient of Hodge
cohomology. -/
abbrev hodgeCoeff : AbFunctor (HodgeTest k) :=
  moduleCoeff (exteriorAlg ⋙ forget₂ (AlgCat k) (ModuleCat k))

open _root_.GRHReadable.New.Variety.HodgeTest _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.IsLocalization _root_.CategoryTheory.Functor.IsLocalization
variable {N N' : AbFunctor (CommAlg k)} {q : ℕ} (t : k) {C : Type _} [Category C]
  {P Q : HodgeTest k}

/-! ### Hodge cohomology, scaling, localisation and base change -/

/-- Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q from (A, M) ↦ N(A
⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs. -/
abbrev HodgeH (N : CommAlg k ⥤ AddCommGrpCat) (q : ℕ) : Type 2 :=
  H (HodgeTest.sqZeroExt (k := k) ⋙ N) hodgeCoeff q

/-- For α: N' → N, the k-linear pull-back from the degree-q Hodge cohomology of N to that of N'. -/
abbrev HodgeH.map (α : N' ⟶ N) : HodgeH N q →ₗ[k] HodgeH N' q :=
  mapₗ k hodgeCoeff (whiskerLeft HodgeTest.sqZeroExt α) q

variable {E : Type} [CommRing E] [Algebra E k] {N N' : AbFunctor (CommAlg E)}

/-- For an E-algebra k, the comparison from Hodge coefficients over E to those over k, given by
restriction of scalars on pairs and the identity of ⋀_A M. -/
def HodgeTest.baseComparison : Comparison (hodgeCoeff (k := E)) (hodgeCoeff (k := k)) where
  functor :=
          { obj X := ⟨(restrictAlg E k).obj X.baseAlg, X.Index⟩
            map f := ⟨(restrictAlg E k).map f.1, f.2⟩ }
  coeffHom := by apply 𝟙

/-- Base change: for an E-algebra k, the additive map from the Hodge cohomology over E of N to
that over k of N restricted to k-algebras. -/
def HodgeH.baseChange : HodgeH N q →+ HodgeH (restrictAlg E k ⋙ N) q :=
  baseComparison.pull (whiskerRight (𝟙 (HodgeTest.sqZeroExt ⋙ restrictAlg E k)) N) q

/-! ### The universal point of a chart -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.AdicCompletion
attribute [-instance] _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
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

/-- The statement that p is prime, as a class that fixes the prime p in scope. -/
class ThePrime (p : outParam ℕ) : Prop extends Fact p.Prime

/-! ### Normed fields over `ℚ_[p]` -/

/-- A normed field F that is a normed algebra over Q_p, not necessarily complete; the prime p is
read off from F (an `outParam`). -/
class PadicField (F : Type*) (p : outParam ℕ) [Fact p.Prime] [NormedField F] extends
  NormedAlgebra ℚ_[p] F

variable {R : Type*} (N : Type*) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R}
  {p n : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [PadicField F p] {S : Type*} [CommRing S]

noncomputable instance instPadicFieldPadicComplex : PadicField ℂ_[p] p where

lemma norm_p_eq_inv : ‖(p : F)‖ = (↑p)⁻¹ := by
  simpa using norm_algebraMap' F (p : ℚ_[p])

lemma norm_p_lt_one : ‖(p : F)‖ < 1 := by simp [norm_p_eq_inv, ← norm_p]

/-- The ring of integers of `ℂ_p`: the elements of norm at most one. It has the same elements as
Mathlib's `PadicComplexInt p`; here membership is the inequality `‖x‖ ≤ 1` by definition. -/
noncomputable def valRingCp (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] :=
  (NormedField.valuation (K := ℂ_[p])).integer

@[simp]
lemma mem_valRingCp {x : ℂ_[p]} : x ∈ valRingCp p ↔ ‖x‖ ≤ 1 := Iff.rfl

@[simp]
lemma valRingCp.algebraMap_apply (x : valRingCp p) : algebraMap (valRingCp p) ℂ_[p] x = x := rfl

lemma valRingCp.dvd_iff_norm_le (x y : valRingCp p) : x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ :=
  (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).dvd_iff_le

lemma valRingCp.isClosed : IsClosed (valRingCp p : Set ℂ_[p]) :=
  isClosed_Iic.preimage continuous_norm

instance instValuationRingSubtypePadicComplexMemSubringValRingCp : ValuationRing (valRingCp p) :=
  inferInstanceAs (ValuationRing (NormedField.valuation (K := ℂ_[p])).integer)

/-! ### Divisibility by powers and adic completeness -/

/-- In a commutative ring, x and y are congruent modulo the submodule (π)^n of the ring if and only
if π^n divides x − y. -/
lemma smodEq_span_pow_iff_dvd :
    x ≡ y [SMOD ((span {π} : Ideal R) ^ n • ⊤ : Ideal R)] ↔ π ^ n ∣ x - y := by
  simp [SModEq.sub_mem, span_singleton_pow, mem_span_singleton]

/-- In a ring that is separated for `(π)`, two elements congruent modulo every power of `π` are
equal. -/
lemma eq_of_forall_pow_dvd_sub (π : R) [IsHausdorff (span {π}) R]
    (h_dvd : ∀ n : ℕ, π ^ n ∣ x - y) : x = y :=
  IsHausdorff.eq_iff_smodEq.2 fun n ↦ smodEq_span_pow_iff_dvd.2 (h_dvd n)

end New

/-! ## Ring maps to a p-adically separated ring that agree on a dense set -/

/-- Let `F` and `G` be ring maps from `A` to a `p`-adically separated ring `R`. If every element of
`A` is congruent, modulo each power of `p`, to an element on which `F` and `G` agree, then
`F = G`. -/
lemma New.Adic.ringHom_ext_of_approx {p : ℕ} {A R : Type*} [CommRing A] [CommRing R]
    [IsHausdorff (.span {(p : R)}) R] {F G : A →+* R}
    (h_approx : ∀ (a : A) (n : ℕ), ∃ b : A, F b = G b ∧ (p : A) ^ n ∣ a - b) : F = G := by
  refine F.ext fun a ↦ eq_of_forall_pow_dvd_sub p fun n ↦ ?_
  obtain ⟨b, hb, c, hc⟩ := h_approx a n
  have h_diff : F a - G a = (p : R) ^ n * (F c - G c) := by
    simp [sub_eq_iff_eq_add.mp hc, hb, mul_sub]
  exact ⟨F c - G c, h_diff⟩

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

/-- The action of a monoid M on a ring B by ring endomorphisms given by a family f(m) with f(1)
the identity and f(ab) = f(a)∘f(b). -/
abbrev actionOfHoms (h_one : f 1 = 1) (h_mul : ∀ a b : M, f (a * b) = f a * f b) :
    MulSemiringAction M B :=
  { MulSemiringAction.compHom B { toFun := f, map_one' := h_one, map_mul' := h_mul } with
    smul := fun m ↦ f m }

/-- A ring action of `M` on `R` induces an action of `M` on the Witt vectors `WittVector p R`. Each
element acts by mapping Witt vector coordinates through its ring endomorphism of `R`. -/
instance (priority := 50) wittAction (p : ℕ) [Fact p.Prime] :
    MulSemiringAction M (WittVector p R) :=
  actionOfHoms M (WittVector.map <| toRingHom M R ·) (by aesop) (by aesop (add simp mul_smul))

variable {M} [SMul M A]

/-- Let `M` act on `A` and on the `A`-algebra `R`. If `m • (a • r) = (m • a) • (m • r)`, then the
algebra map `A → R` is equivariant. -/
@[simp]
lemma smul_algebraMap_eq_algebraMap_smul [SMulDistribClass M A R] (a : A) :
    m • (a : R) = ↑(m • a) :=
  (algebraMap.smul' m a R).symm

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.FiniteFourier
attribute [-instance] _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.AddChar end GRHReadable.AddChar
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

open _root_.Matrix _root_.Finset _root_.Fintype _root_.GRHReadable.AddChar _root_.AddChar _root_.Function

open _root_.AddChar in
/-- An additive character `ψ` sends a finite sum to the product of its values on the terms. -/
lemma AddChar.map_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, map_add_eq_mul, ih]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.AxTheorem
attribute [-instance] _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat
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

open _root_.Ideal _root_.WittVector _root_.Metric _root_.Perfection _root_.PadicComplex _root_.RingHom _root_.Valuation _root_.Valued _root_.ValuationRing

namespace New.Variety

variable {p : ℕ} [Fact p.Prime]
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Fact ¬IsUnit (p : R)]
  [Fact ¬IsUnit (p : R')] [Fact ¬IsUnit (p : R'')]
  (f : R →+* R') (g : R' →+* R'') (x : PreTilt R p)

/-! ### Functoriality of the tilt and of `θ` -/

/-- The tilt `PreTilt R p` is the inverse limit of `R / p` along `x ↦ x ^ p`. A ring homomorphism
`f : R → R'` induces the ring homomorphism `tiltMap f` between the tilts, which applies `f` modulo
`p` to each component. -/
def tiltMap : PreTilt R p →+* PreTilt R' p := map p (quotientMap _ f (by simp))

/-- If `y ∈ R` lifts the `n`-th component of `x` in `R / p`, then `f y` lifts the `n`-th component
of `tiltMap f x` in `R' / p`. -/
lemma coeff_tiltMap {x : PreTilt R p} {n : ℕ} {y : R}
    (hy : y = Perfection.coeff (ModP R p) p n x) :
    f y = Perfection.coeff (ModP R' p) p n (tiltMap f x) := by
  -- `tiltMap f` acts on each component by the map `R / p → R' / p` that `f` induces
  change _ = quotientMap (span {(p : R')}) f (by simp) (Perfection.coeff (ModP R p) p n x)
  rw [← hy, quotientMap_mk]

/-- The identity of `R` induces the identity of its tilt. -/
lemma tiltMap_id : tiltMap (RingHom.id R) x = x := by
  -- a lift `y ∈ R` of the `n`-th component of `x` also lifts the `n`-th component of the left side
  refine ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff (ModP R p) p n x)
  exact (coeff_tiltMap (RingHom.id R) hy).symm.trans hy

/-- The map of tilts induced by a composite is the composite of the induced maps. -/
lemma tiltMap_comp : tiltMap (g.comp f) x = tiltMap g (tiltMap f x) := by
  -- if `y ∈ R` lifts the `n`-th component of `x`, then `g (f y)` lifts that of both sides
  refine ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff (ModP R p) p n x)
  rw [← coeff_tiltMap (g.comp f) hy, ← coeff_tiltMap g (coeff_tiltMap f hy), RingHom.comp_apply]

/-- Let b be a perfect ring of characteristic p and R a p-adically separated commutative ring.
Two ring homomorphisms W(b) → R that agree on all Teichmüller lifts are equal. -/
lemma wittVector_ringHom_ext_of_teichmuller {b R : Type*} [CommRing b] [CharP b p] [PerfectRing b p]
    [CommRing R] [IsHausdorff (span {(p : R)}) R] {f g : WittVector p b →+* R}
    (h_teichmuller : ∀ x : b, f (WittVector.teichmuller p x) = g (WittVector.teichmuller p x)) :
    f = g := by
  -- modulo `p ^ (n + 1)` every Witt vector is a finite sum of terms `teichmuller p _ * p ^ i`, on
  -- which `f` and `g` agree
  refine Adic.ringHom_ext_of_approx (p := p) fun x n ↦ ?_
  let approx : WittVector p b := ∑ (i ≤ n),
    WittVector.teichmuller p (((_root_.frobeniusEquiv b p).symm ^ i) (x.coeff i)) * p ^ i
  have h_dvd : (p : WittVector p b) ^ (n + 1) ∣ x - approx :=
    dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
  exact ⟨approx, by simp [approx, h_teichmuller], (pow_dvd_pow _ n.le_succ).trans h_dvd⟩

variable [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : R')}) R']

/-- The untilt commutes with the maps of tilts: `(tiltMap f x)^♯ = f (x^♯)` for `p`-adically
complete `R` and `R'`. -/
@[simp]
lemma untilt_tiltMap : (tiltMap f x).untilt = f x.untilt := by
  -- The `n`-th component of `tiltMap f x` lifts to `f` of the untilt of the `p ^ n`-th root `root`
  -- of `x`, and the `p ^ n`-th power of this lift is `f x.untilt`.
  refine teichmuller_spec fun n ↦ ?_
  let root : PreTilt R p := (powMulEquiv _ p).symm^[n] x
  have h_root_lift : (root.untilt : ModP R p) = Perfection.coeff (ModP R p) p n x := by aesop
  have h_pow : f root.untilt ^ p ^ n = f x.untilt := by simp [root, ← map_pow]
  exact ⟨f root.untilt, coeff_tiltMap f h_root_lift, by rw [h_pow]⟩

/-- Fontaine's `θ` is natural: it commutes with a ring map `f` and the map of Witt vectors of
the tilts that `f` induces. -/
lemma fontaineTheta_map_tiltMap (x : WittVector p (PreTilt R p)) :
    fontaineTheta R' p (WittVector.map (tiltMap f) x) = f (fontaineTheta R p x) := by
  -- both sides are ring maps that agree on Teichmüller lifts, where `θ [y] = y^♯`
  have h_maps_eq :
      (fontaineTheta R' p).comp (WittVector.map (tiltMap f)) = f.comp (fontaineTheta R p) :=
    wittVector_ringHom_ext_of_teichmuller fun y ↦ by simp [untilt_tiltMap]
  exact RingHom.congr_fun h_maps_eq x

/-- Let R be a p-adically complete, integrally closed domain in which p is not a unit. For x, y
in the tilt of R, x^♯ divides y^♯ in R if and only if x divides y. -/
lemma untilt_dvd_iff [IsDomain R] [IsIntegrallyClosed R] {x y : PreTilt R p} :
    x.untilt ∣ y.untilt ↔ x ∣ y := by
  -- The tilt is the multiplicative monoid of sequences `(xₙ)` in `R` with `xₙ₊₁ ^ p = xₙ`, and
  -- `untilt` is `x₀`. If `x₀ ∣ y₀` then `xₙ ∣ yₙ` for all `n` as `R` is integrally closed, and the
  -- quotients form such a sequence.
  obtain ⟨x, rfl⟩ := (quotientMulEquiv p (span {(p : R)})).surjective x
  obtain ⟨y, rfl⟩ := (quotientMulEquiv p (span {(p : R)})).surjective y
  refine ⟨fun h_untilt_dvd ↦ map_dvd _ ?_, map_dvd _⟩
  have h_untilt (z : Perfection R p) :
      PreTilt.untilt (quotientMulEquiv p (span {(p : R)}) z) = coeffMonoidHom R p 0 z :=
    teichmuller₀_mapMonoidHom_idealQuotientMk
  rw [h_untilt, h_untilt] at h_untilt_dvd
  have hp_pow (n : ℕ) : p ^ n ≠ 0 := pow_ne_zero n (NeZero.ne p)
  have h_dvd (n : ℕ) : ∃ e : R, coeffMonoidHom R p n y = coeffMonoidHom R p n x * e := by
    -- `xₙ ^ p ^ n = x₀`, and in an integrally closed domain `a ^ m ∣ b ^ m` implies `a ∣ b`
    refine (IsIntegrallyClosed.pow_dvd_pow_iff (hp_pow n)).mp ?_
    rwa [coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self]
  choose e hy_eq using h_dvd
  -- as `zₙ ^ p ^ n = z₀`, the term `zₙ` is zero if and only if `z₀` is
  have h_zero_iff (z : Perfection R p) (n : ℕ) :
      coeffMonoidHom R p n z = 0 ↔ coeffMonoidHom R p 0 z = 0 := by
    rw [← coeffMonoidHom_pow_p_pow_self z n, pow_eq_zero_iff (hp_pow n)]
  by_cases hx_zero : coeffMonoidHom R p 0 x = 0
  · -- every `xₙ` is zero, hence so is every `yₙ = xₙ * eₙ`, and `y = x * 1`
    refine ⟨1, extMonoid fun n ↦ ?_⟩
    rw [mul_one, hy_eq, (h_zero_iff x n).mpr hx_zero, zero_mul]
  · -- cancel `xₙ` in `yₙ₊₁ ^ p = yₙ` to get `eₙ₊₁ ^ p = eₙ`; then `y = x * e`
    have he_pow (n : ℕ) : e (n + 1) ^ p = e n := by
      refine mul_left_cancel₀ ((h_zero_iff x n).not.mpr hx_zero) ?_
      rw [← hy_eq, ← coeffMonoidHom_pow_p' y n, hy_eq (n + 1), mul_pow, coeffMonoidHom_pow_p' x n]
    exact ⟨⟨e, he_pow⟩, extMonoid hy_eq⟩

/-- Let R be a p-adically complete, integrally closed domain in which p is not a unit. An element
x of the tilt of R has untilt x^♯ = 0 exactly when x = 0. -/
lemma untilt_eq_zero_iff [IsDomain R] [IsIntegrallyClosed R] {x : PreTilt R p} :
    x.untilt = 0 ↔ x = 0 := by
  -- `x = 0` means `0 ∣ x`, which `untilt_dvd_iff` carries over to `R`, where `0^♯ = 0`
  rw [← zero_dvd_iff (a := x), ← untilt_dvd_iff, ← zero_dvd_iff (a := x.untilt)]
  simp [← fontaineTheta_teichmuller]

variable [IsDomain R] [ValuationRing R]

/-- The tilt of a `p`-adically complete valuation ring is an integral domain. -/
instance instIsDomainPreTilt_solutions : IsDomain (PreTilt R p) := by
  have h_nontrivial : Nontrivial (PreTilt R p) := (coeff _ p 0).domain_nontrivial
  -- the untilt is multiplicative, and it maps only `0` to `0` in the domain `R`
  have h_noZeroDivisors : NoZeroDivisors (PreTilt R p) :=
    ⟨fun h_mul ↦ by simpa only [← untilt_eq_zero_iff, map_mul, mul_eq_zero] using h_mul⟩
  exact NoZeroDivisors.to_isDomain _

/-- The tilt of a `p`-adically complete valuation ring is a valuation ring. -/
instance instValuationRingPreTilt_solutions : ValuationRing (PreTilt R p) := by
  -- divisibility in the tilt is divisibility of the untilts in the valuation ring `R`
  refine iff_dvd_total.mpr ⟨fun a b ↦ ?_⟩
  simpa only [← untilt_dvd_iff] using dvd_total a.untilt b.untilt

end New.Variety namespace New

/-! ### The Galois group of `ℚ_p` and its action on `ℂ_p` -/

/-- The absolute Galois group G_p = Gal(Q̄_p over Q_p). -/
abbrev Gp (p : ℕ) [Fact p.Prime] : Type := Gal(PadicAlgCl p/ℚ_[p])

/-- The ring of integers `valRingCp p` of `ℂ_p` (its elements of norm at most `1`) as a type, for
the prime `p` fixed by the class `ThePrime p`. -/
abbrev OC {p : ℕ} [ThePrime p] : Type := ↥(valRingCp p)

/-- The valuation ring of ℚ̄_p. -/
abbrev intQpBar (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (PadicAlgCl.valued p).v.valuationSubring

variable {p : ℕ} [Fact p.Prime] (g : Gp p)

open _root_.UniformSpace.Completion _root_.GRHReadable.New.Variety _root_.IsLocalization

/-- The valuation of the valuation ring `intQpBar p` of `ℚ̄_p` orders elements as the norm does. -/
lemma Selmer.valuation_intQpBar_le_iff (x y : PadicAlgCl p) :
    intQpBar p x ≤ intQpBar p y ↔ ‖x‖ ≤ ‖y‖ :=
  v.isEquiv_valuation_valuationSubring.symm x y

@[simp]
lemma Selmer.valuation_intQpBar_lt_one_iff {z : PadicAlgCl p} : intQpBar p z < 1 ↔ ‖z‖ < 1 := by
  simpa using (valuation_intQpBar_le_iff 1 z).not

instance instIsIsometricSMulGpPadicAlgCl : IsIsometricSMul (Gp p) (PadicAlgCl p) where
  isometry_smul g :=
    AddMonoidHomClass.isometry_of_norm g fun x ↦ (spectralNorm_eq_of_equiv g x).symm

instance instUniformContinuousConstSMulGpPadicAlgCl : UniformContinuousConstSMul (Gp p) (PadicAlgCl p) :=
  ⟨fun g ↦ (isometry_smul _ g).uniformContinuous⟩

instance instIsIsometricSMulGpPadicComplex : IsIsometricSMul (Gp p) ℂ_[p] := ⟨fun g ↦ (isometry_smul _ g).completion_map⟩

@[simp]
lemma smul_coe_Cp (x : PadicAlgCl p) : g • x = (g x : ℂ_[p]) := mod_cast rfl

/-- The action of `Gp p` on `PadicAlgCl p` extends to an action by ring homomorphisms on its
completion `ℂ_p`. -/
instance completionAction : MulSemiringAction (Gp p) ℂ_[p] :=
  let f (g : Gp p) := mapRingHom (MulSemiringAction.toRingHom ..) (continuous_const_smul g)
  ⟨fun g ↦ (f g).map_one, fun g ↦ (f g).map_mul⟩

@[simp]
lemma norm_smul_Cp (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ := by simpa using dist_smul g x 0

variable {p : ℕ} [ThePrime p] (g : Gp p) (x : OC)

instance instMulSemiringActionGpOC : MulSemiringAction (Gp p) OC := (IsInvariantSubring.mk (by simp)).toMulSemiringAction

@[simp]
lemma OC.coe_smul : (g • x).val = g • x := rfl

/-- `p` is not a unit in `O_C`, as `‖p‖ < 1`. -/
instance instFactNotIsUnitOCCast : Fact ¬IsUnit (p : OC) :=
  ⟨by simp [isUnit_iff_dvd_one, valRingCp.dvd_iff_norm_le, norm_p_lt_one]⟩

/-- `O_C` is `p`-adically complete. -/
instance instIsAdicCompleteOCSpanSingletonSetCast : IsAdicComplete (span {(p : OC)}) OC := by
  -- The topology of `OC` is `p`-adic: the closed ball of radius `‖p‖ ^ n` is the ideal `(p ^ n)`.
  have h_ball (n : ℕ) : closedBall (0 : OC) (‖(p : ℂ_[p])‖ ^ n) =
      ((span {(p : OC)} ^ n : Ideal OC) : Set OC) := by
    ext z
    simp [span_singleton_pow, mem_span_singleton, valRingCp.dvd_iff_norm_le]
  have h_adic : IsAdic (span {(p : OC)}) := by
    refine IsTopologicalAddGroup.ext ⟨⟩ inferInstance ((nhds_basis_closedBall_pow
      (by simp [NeZero.ne]) (norm_p_lt_one (F := ℂ_[p]))).eq_of_same_basis ?_)
    simpa only [h_ball] using hasBasis_nhds_zero_adic (span {(p : OC)})
  -- `OC` is closed in the complete field `ℂ_p`.
  exact h_adic.isAdicComplete_iff.mpr ⟨valRingCp.isClosed.completeSpace_coe, inferInstance⟩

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
attribute [-instance] _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isIntegral_rat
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

/-- The complex numbers and the algebraic closure of ℚ_p have the same cardinality. -/
lemma _root_.GRHReadable.New.mk_complex_eq_mk_padicAlgCl {p : ℕ} [Fact p.Prime] : #ℂ = #(PadicAlgCl p) := by
  -- `PadicAlgCl p` is algebraic over `ℚ_[p]`, a quotient of a set of rational sequences, so it has
  -- at most continuum many elements
  have h_padic : #ℚ_[p] ≤ continuum := mk_quotient_le.trans ((mk_set_le _).trans (by simp))
  refine mk_complex.trans ((continuum_le_cardinal_of_module ℚ_[p] _).antisymm ?_)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
    (max_le h_padic aleph0_le_continuum)

variable {p : ℕ} [ThePrime p]

/-! ### The rings -/

/-- The monoid ℕ × G_p, with G_p the absolute Galois group of Q_p; on the period rings with a
Frobenius φ, the pair (n, g) acts as φ^n g. -/
abbrev FrobGal : Type := Multiplicative ℕ × Gp p

/-- The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring of integers of
C_p. -/
@[instance_reducible]
def OFlat : Type := PreTilt OC p
  deriving CommRing, CharP _ p, PerfectRing _ p, IsDomain, ValuationRing

/-- The ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring of integers of C_p. -/
abbrev Ainf : Type := WittVector p OFlat

/-- The fraction field C^♭ of the tilt O^♭ of the ring of integers of C_p. -/
@[instance_reducible]
def CFlat : Type := FractionRing OFlat
  deriving Field, Algebra OFlat, IsFractionRing OFlat, FaithfulSMul OFlat, CharP _ p

/-- The ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of O^♭. -/
@[instance_reducible]
def WittCFlat : Type := WittVector p CFlat
  deriving CommRing, IsDomain

/-- Fontaine's ring homomorphism θ from A_inf to the ring of integers of C_p, sending the
Teichmüller lift [x] to x^♯. -/
abbrev theta : Ainf →+* OC := fontaineTheta OC p

@[simp]
lemma theta_teichmuller (x : OFlat) : theta (WittVector.teichmuller p x) = x.untilt :=
  fontaineTheta_teichmuller x

/-- For a ℚ≥0-module G, the monoid Multiplicative G is perfect: its p-th power map is multiplication
by p on G, which is bijective. -/
instance instPerfectRingMultiplicativeOfModuleNNRat_solutions {G : Type*} [AddCommMonoid G] [Module ℚ≥0 G] : PerfectRing (Multiplicative G) p where
  bijective_frobenius := mod_cast MulAction.bijective₀ (G₀ := ℚ≥0) (α := G) (a := p) out

/-! ### The elements ε, τ, μ, ξ -/

/-- The untilt of the reduction modulo `p` of a sequence `y` of successive `p`-th roots in `O_C` is
the zeroth term of `y`. -/
lemma untilt_mapMonoidHom_idealQuotientMk (y : Perfection OC p) :
    PreTilt.untilt (O := OC) (p := p)
        (mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : OC)})).toMonoidHom y) =
      coeffMonoidHom OC p 0 y :=
  teichmuller₀_mapMonoidHom_idealQuotientMk

/-- Every homomorphism a from the additive group ℚ to the multiplicative monoid of C_p with a(1) = 1
lifts to the tilt: some homomorphism χ: ℚ → O^♭ has χ(s)^♯ = a(s) for all s. -/
lemma exists_tilt_lift_of_character (a : Multiplicative ℚ →* ℂ_[p])
    (ha : a (Multiplicative.ofAdd 1) = 1) :
    ∃ χ : Multiplicative ℚ →* OFlat, ∀ s : Multiplicative ℚ, (χ s).untilt = a s := by
  -- The values of `a` are roots of unity, so they lie in `OC`.
  have h_mem (s : Multiplicative ℚ) : a s ∈ valRingCp p := by
    have h_den : s ^ s.toAdd.den = .ofAdd 1 ^ s.toAdd.num := by aesop
    have h_fin : IsOfFinOrder (a s ^ s.toAdd.den) := by simp [← map_pow, h_den, ha]
    exact mem_valRingCp.mpr (h_fin.of_pow s.toAdd.den_nz).norm_eq_one.le
  -- Send `s` to the compatible sequence `a (s / p ^ n)` of `p`-power roots of `a s` in `OC`,
  -- then reduce the sequence modulo `p`.
  let roots : Multiplicative ℚ →* Perfection OC p :=
    liftMonoidHom p (Multiplicative ℚ) OC (a.codRestrict _ h_mem)
  refine ⟨(mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : OC)})).toMonoidHom).comp roots,
    fun s ↦ ?_⟩
  -- Untilting the reduction of a compatible sequence returns its zeroth term.
  show ((PreTilt.untilt (O := OC) (p := p)
    (mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : OC)})).toMonoidHom (roots s)) : OC) :
      ℂ_[p]) = a s
  rw [untilt_mapMonoidHom_idealQuotientMk]
  simp [roots]

/-- The map s ↦ ε^s: a chosen homomorphism from ℚ to the multiplicative monoid of O^♭ with
(ε^s)^♯ a primitive root of unity of order the denominator of s. -/
def epsPow : Multiplicative ℚ →* OFlat :=
  -- `ℂ` and `PadicAlgCl p` are uncountable algebraically closed fields of characteristic zero and
  -- of the same cardinality, so they are isomorphic
  (exists_tilt_lift_of_character
    { toFun s :=
        algebraMap (PadicAlgCl p) ℂ_[p] <|
          (IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ cantor ℵ₀)
              (Quotient.exact (mk_complex_eq_mk_padicAlgCl (p := p)))).some
            (exp (2 * Real.pi * I * s.toAdd))
      map_one' := by simp
      map_mul' := by simp [mul_add, exp_add] }
    (by simp)).choose

lemma isPrimitiveRoot_untilt_epsPow (s : Multiplicative ℚ) :
    IsPrimitiveRoot (epsPow s).untilt s.toAdd.den := by
  -- the untilt is the image of `exp (2 π i s)` under injective ring maps
  rw [← coe_submonoidClass_iff, epsPow, (exists_tilt_lift_of_character _ _).choose_spec s]
  · simp [map_of_injective, RingHom.injective, EquivLike.injective, isPrimitiveRoot_exp_rat]
  · simp

/-- The element ε^{1/p} of O^♭, for the compatible system ε = (1, ζ_p, ζ_{p²}, …) of
`New.Period.epsPow`. -/
def epsRoot : OFlat := epsPow (Multiplicative.ofAdd p⁻¹)

/-- The element ε = (1, ζ_p, ζ_{p²}, …) of O^♭, defined as the p-th power of the chosen element
ε^{1/p}. -/
def epsTilt : OFlat := epsRoot ^ p

@[simp]
lemma epsPow_one : epsPow (Multiplicative.ofAdd 1) = epsTilt := by
  simp [epsTilt, epsRoot, ← map_pow, ← ofAdd_nsmul]

@[simp]
lemma untilt_epsTilt : epsTilt.untilt = 1 := by simpa using isPrimitiveRoot_untilt_epsPow (.ofAdd 1)

/-- The element τ = [ε^{1/p}] − 1 of A_inf, where the brackets denote the Teichmüller lift. -/
def tau : Ainf := WittVector.teichmuller p epsRoot - 1

/-- The element μ = [ε] − 1 of A_inf, where the brackets denote the Teichmüller lift. -/
def mu : Ainf := WittVector.teichmuller p epsTilt - 1
/-- The element ξ of A_inf equal to the sum of [ε^{1/p}]^i for 0 ≤ i < p, so that ξτ = μ. -/
def xi : Ainf := ∑ i ∈ Finset.range p, WittVector.teichmuller p epsRoot ^ i

/-- In `A_inf`, ξ·τ = μ, where μ = [ε] − 1, τ = [ε^{1/p}] − 1 and ξ = Σ_{0≤i<p} [ε^{1/p}]^i, the
brackets denoting Teichmüller lifts. -/
lemma xi_mul_tau : xi * tau = mu := by rw [xi, tau, geom_sum_mul, mu, epsTilt, map_pow]

variable {A R N S : Type*} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R]
  [CharP R p] [CommRing S] {M : Type*} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

/-! ### Frobenius, the Galois action and the ℤ_p-algebra structures -/

/-- For a ring A with an action of ℕ × G_p, the ring endomorphism given by the generator of ℕ
paired with the identity of G_p, the Frobenius φ. -/
def frobEnd : A →+* A := toRingHom FrobGal A (Multiplicative.ofAdd 1, 1)

/-- Frobenius and `G_p` act on `O^♭`. -/
instance actOFlat : MulSemiringAction FrobGal OFlat := by
  -- `(n, g)` acts by the map induced by `g` on the tilt, followed by `x ↦ x ^ p ^ n`
  apply actionOfHoms _ fun m ↦ (iterateFrobenius _ p m.1.toAdd).comp (tiltMap (toRingHom _ _ m.2))
  · simp [show toRingHom (Gp p) OC 1 = RingHom.id OC by aesop, tiltMap_id, RingHom.ext_iff]
  · have hab (a b : Gp p) :
        toRingHom (Gp p) OC (a * b) = (toRingHom (Gp p) OC a).comp (toRingHom (Gp p) OC b) := by
      aesop (add simp mul_smul)
    simp [iterateFrobenius_def, hab, tiltMap_comp, pow_add, pow_mul', RingHom.ext_iff]

/-- An action of `FrobGal` on `A` induces a `MulSemiringAction` of `Gp p` on `A`. It is obtained by
composing with the right inclusion of `Gp p` into `FrobGal`. -/
instance (priority := 100) FrobGal.galAct : MulSemiringAction (Gp p) A :=
  compHom (M := FrobGal) _ (.inr ..)

/-- The pair (n, g) of `FrobGal` acts on `A` as g followed by the n-th iterate of the Frobenius
φ. -/
@[local simp]
lemma FrobGal.smul_def (x : A) : (Multiplicative.ofAdd n, g) • x = frobEnd^[n] (g • x) := by
  -- `φ` is the action of `(ofAdd 1, 1)` and `g` that of `(1, g)`; the pair `(ofAdd n, g)` is
  -- their product `(ofAdd 1, 1) ^ n * (1, g)`
  have h_frob : ⇑(frobEnd : A →+* A) = fun y : A ↦ ((Multiplicative.ofAdd 1, 1) : FrobGal) • y :=
    rfl
  have h_gal : g • x = ((1, g) : FrobGal) • x := rfl
  have h_pair : ((Multiplicative.ofAdd n, g) : FrobGal) =
      (Multiplicative.ofAdd 1, 1) ^ n * (1, g) := by simp [← ofAdd_nsmul]
  rw [h_frob, h_gal, smul_iterate_apply, smul_smul, h_pair]

/-- The action of `g` in `G_p` commutes with the Frobenius φ. -/
@[simp]
lemma smul_frobEnd (x : A) : g • frobEnd x = frobEnd (g • x) := by
  -- `g` acts as `(1, g)` and `φ` as `(ofAdd 1, 1)`, and these two elements of `FrobGal` commute
  change ((1, g) : FrobGal) • ((Multiplicative.ofAdd 1, 1) : FrobGal) • x =
    ((Multiplicative.ofAdd 1, 1) : FrobGal) • ((1, g) : FrobGal) • x
  simp only [smul_smul, Prod.mk_mul_mk, one_mul, mul_one]

open _root_.algebraMap

lemma OFlat.frobEnd_apply : frobEnd x = x ^ p := by
  -- `φ = (ofAdd 1, 1)` acts by the identity of `G_p` on the tilt followed by `x ↦ x ^ p`
  have h_frob : frobEnd x = tiltMap (toRingHom (Gp p) OC 1) x ^ p ^ 1 := rfl
  simp [h_frob, show toRingHom (Gp p) OC 1 = RingHom.id OC by aesop, tiltMap_id]

variable {G : Type*} [Group G] [MulSemiringAction G OFlat] [MulSemiringAction FrobGal S]

@[simp]
lemma frobEnd_algebraMap [Algebra S A] [SMulDistribClass FrobGal S A] (x : S) :
    frobEnd (x : A) = frobEnd x := smul_algebraMap_eq_algebraMap_smul ..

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

/-- For k perfect of characteristic p, the prime p divides a Witt vector `a` in W(k) if and only
if its zeroth coordinate vanishes. -/
lemma Witt.p_dvd_iff : ↑p ∣ a ↔ constantCoeff a = 0 := by
  simp [← Ideal.mem_span_singleton, ← ker_constantCoeff]

open _root_.Ideal _root_.GRHReadable.New.Period.Witt _root_.Function _root_.RingHom _root_.PadicComplex _root_.Pi _root_.GRHReadable.New.Period.OFlat _root_.NeZero _root_.Fact _root_.SModEq _root_.IsUltrametricDist

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

/-! ### The actions of Frobenius and Galois, units, and generators of the kernel of `θ` -/

/-- On `A_inf = W(O^♭)` the Frobenius `φ` of the action of `ℕ × G_p` is the Frobenius of Witt
vectors, since `φ` acts on `O^♭` as `x ↦ x ^ p`. -/
lemma frobEnd_eq_frobenius : frobEnd a = WittVector.frobenius a := by
  ext n
  -- `φ` acts on the Witt coordinates
  show frobEnd (a.coeff n) = (WittVector.frobenius a).coeff n
  rw [OFlat.frobEnd_apply, coeff_frobenius_charP]

lemma smul_teichmuller : m • teichmuller p t = teichmuller p (m • t) :=
  map_teichmuller p (toRingHom FrobGal OFlat m) t

@[simp]
lemma frobEnd_teichmuller : frobEnd (teichmuller p t) = teichmuller p t ^ p := by
  rw [show frobEnd (teichmuller p t) = teichmuller p (frobEnd t) from smul_teichmuller _ t,
    OFlat.frobEnd_apply, map_pow]

lemma iterate_frobEnd_teichmuller (j : ℕ) (x : OFlat) :
    frobEnd^[j] (teichmuller p x) = teichmuller p (x ^ p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => simp [iterate_succ_apply', ih, ← map_pow, ← pow_mul, ← pow_succ]

@[simp]
lemma theta_smul : theta (g • a) = g • theta a := by
  -- `g` acts on Witt coordinates by `tiltMap`, raised to the power `p ^ 0 = 1`.
  have h_act : g • a = a.map (tiltMap (toRingHom _ _ g)) := WittVector.ext fun n ↦ pow_one _
  rw [h_act, fontaineTheta_map_tiltMap, toRingHom_apply]

lemma constantCoeff_frobEnd : constantCoeff (frobEnd a) = constantCoeff a ^ p := by
  rw [frobEnd_eq_frobenius, constantCoeff_apply, constantCoeff_apply, coeff_frobenius_charP]

variable {c a δ y : Ainf}

/-! ### The elements `ξ`, `μ`, `τ` under `φ`, `θ` and reduction, and the kernel of `θ` -/

@[simp]
lemma frobEnd_tau : frobEnd tau = mu := by simp [tau, mu, epsTilt]

/-- `θ τ = ζ_p - 1` is not zero, where `ζ_p = (ε^{1/p})^♯` is a primitive `p`-th root of unity. -/
@[simp]
lemma theta_tau_ne_zero : theta tau ≠ 0 := by
  have h_prim : IsPrimitiveRoot epsRoot.untilt p := by
    simpa [epsRoot, ne] using isPrimitiveRoot_untilt_epsPow (Multiplicative.ofAdd (p : ℚ)⁻¹)
  simp [tau, sub_eq_zero, h_prim.ne_one (Fact.out : p.Prime).one_lt]

lemma iterate_frobEnd_mu (j : ℕ) : frobEnd^[j] mu = teichmuller p (epsTilt ^ p ^ j) - 1 := by
  simp [mu, ← iterate_frobEnd_teichmuller]

@[simp]
lemma theta_iterate_frobEnd_mu (j : ℕ) : theta (frobEnd^[j] mu) = 0 := by
  -- `(ε ^ p ^ j)^♯ = (ε^♯) ^ p ^ j = 1`
  simp [iterate_frobEnd_mu]

/-- `θ μ = 0`, since `μ = [ε] - 1` and `ε^♯ = 1`. -/
lemma theta_mu : theta mu = 0 := by simpa using theta_iterate_frobEnd_mu 0

/-- `θ ξ = 0`, because `θ ξ * θ τ = θ μ = 0` and `θ τ ≠ 0`. -/
@[simp]
lemma theta_xi : theta xi = 0 := by
  exact (mul_eq_zero.mp (by rw [← map_mul, xi_mul_tau, theta_mu])).resolve_right theta_tau_ne_zero

variable {t g}

/-- `p` does not divide `τ`: otherwise the reduction `ε^{1/p} - 1` of `τ` modulo `p` is zero, so
`ε^{1/p} = 1` and `θ τ = 0`. -/
lemma not_p_dvd_tau : ¬↑p ∣ tau := by
  intro h_dvd
  rw [tau, p_dvd_iff, map_sub, map_one, sub_eq_zero] at h_dvd
  have h_eps : epsRoot = 1 := by simpa using h_dvd
  exact theta_tau_ne_zero (by simp [tau, h_eps])

/-- The reduction `ε - 1` of `μ` modulo `p` is not zero. -/
lemma constantCoeff_mu_ne_zero : constantCoeff mu ≠ 0 := by
  simp [← frobEnd_tau, constantCoeff_frobEnd, ← p_dvd_iff, not_p_dvd_tau, ne p,
    -constantCoeff_apply]

/-- `p` does not divide `ξ`: otherwise it divides `ξ τ = μ`, whose reduction modulo `p` is not
zero. -/
@[simp] lemma not_p_dvd_xi : ¬↑p ∣ xi := by
  intro h
  exact constantCoeff_mu_ne_zero (p_dvd_iff.mp (by simpa [← xi_mul_tau] using h.mul_right tau))

/-! ### Adic separation of `O^♭` and divisibility by `μ` and `τ` -/

/-! ### Primes and adic completeness of `A_inf` -/

end ThetaKernel

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

/-!
## The test category and coefficient functors

The test category and the coefficient functors of the p-adic comparison theorems. Cohomology
`New.Variety.H` N F n is an Ext group of functors C → Ab, and `New.Variety.moduleCoeff` makes a
functor to modules into coefficients.
-/

section PadicTests

open _root_.CategoryTheory _root_.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.TensorProduct _root_.Ideal _root_.AdicCompletion _root_.GRHReadable.New.Period _root_.WittVector _root_.ModuleCat _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S] (p : ℕ) [ThePrime p]
  (T M : Type) [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

/-! ### Tensor products of coefficients -/

variable {Φ}

variable (S) [Algebra Ainf T]

/-! ### Cells and p-adic tests -/

/-- A cell: a p-adically complete, absolutely integrally closed valuation ring T (a domain) in which
p is not zero. By `New.Variety.not_isUnit_p`, p is then not a unit in T. -/
class IsCell extends IsDomain T, ValuationRing T, IsAdicComplete (span {(p : T)}) T,
  IsAbsIntegrallyClosed T where
  /-- `p` is not zero in `T`. -/
  p_ne_zero : (p : T) ≠ 0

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


